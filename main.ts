// Washout Rider Seven — hourly Solana dip-buy bot (agent-fun/bars-replay/v1).
//
// Idea: liquid Solana majors/memecoins mean-revert after sharp hourly
// washouts. Buy only a deep short-horizon dip that has stopped falling
// (last bar no longer collapsing), size it as a full weight slot, then
// leave on a fixed take-profit, a hard stop, a trailing giveback once
// the trade has worked, or a time stop — whichever fires first. A small
// scheduled "filler" clip keeps capital working when washouts are scarce
// early in the window. All decisions use only bars already seen; orders
// fill at the next bar's open per the harness model.

import { runBars } from './vendor/makefun-bars.ts';
import type { BarsState, Batch, OrderInput } from './vendor/makefun-bars.ts';

// --- universe ---------------------------------------------------------------
// The five names with enough hourly volatility to wash out and bounce.
// JITOSOL (staking derivative, tracks SOL with a slow premium) and WETH
// (bridged, thinner local flow) are deliberately excluded.
const UNIVERSE = ['FARTCOIN', 'POPCAT', 'RAY', 'SOL', 'WIF'] as const;

// --- entry parameters ---------------------------------------------------------
const DIP8_MAX = -0.033; // 8-bar return at or below -3.30%
const DIP24_MAX = -0.0499; // or 24-bar return at or below -4.99%
const CONFIRM_MIN = -0.004; // last bar must not fall more than -0.40%
const SIZE_FRAC = 0.25; // one dip clip = 25% of equity (the weight cap)
const MAX_SLOTS = 7; // concurrent lots the book may carry
const MAX_BUYS_PER_SYMBOL = 4; // lifetime dip clips per symbol

// --- exit parameters ----------------------------------------------------------
const TAKE_PROFIT = 0.0334;
const STOP_LOSS = -0.04; // wider than one noisy hourly bar
const TRAIL_ARM = 0.0277; // trailing only after +2.77% peak
const TRAIL_GIVEBACK = 0.0114; // exit if peak-to-now giveback >= 1.14%
const HOLD_BARS = 24; // one day to work, then recycle the slot
const COOLDOWN_BARS = 8; // no re-entry for 8 bars after an exit

// --- risk / filler parameters ---------------------------------------------------
const DD_HALVE = 0.08; // equity drawdown >= 8% from peak -> half size
const FILLER_FRAC = 0.06; // filler clip = 6% of equity
const FILLER_START_SEQ = 40;
const FILLER_EVERY = 8;
const FILLER_UNTIL_FILLED = 12; // only while fewer than 12 fills so far
const FILLER_HOLD_BARS = 24;

const SLIPPAGE_BPS = 1000; // generous cap: depth is deep, impact is tiny

interface Lot {
  symbol: string;
  openedSeq: number; // decision seq; fill lands next bar
  peakRet: number; // best mark-to-cost return seen
  filler: boolean;
}

const closes = new Map<string, number[]>();
const lots: Lot[] = [];
const buysUsed = new Map<string, number>();
const cooldownUntil = new Map<string, number>();
let filledCount = 0;
let peakEquity = 0;

function retOver(hist: number[], bars: number): number | null {
  if (hist.length <= bars) return null;
  const past = hist[hist.length - 1 - bars];
  if (past <= 0) return null;
  return hist[hist.length - 1] / past - 1;
}

function strategy(state: BarsState, batch: Batch): OrderInput[] {
  const seq = batch.seq;
  const orders: OrderInput[] = [];

  // Record closes and fills from this batch.
  for (const bar of batch.bars) {
    const hist = closes.get(bar.symbol) ?? [];
    hist.push(Number(bar.c));
    closes.set(bar.symbol, hist);
  }
  for (const fill of batch.fills) {
    if (fill.status === 'filled') filledCount += 1;
  }
  if (state.warmingUp) return orders;

  const equity = Number(state.equity);
  if (equity > peakEquity) peakEquity = equity;
  const drawdown = peakEquity > 0 ? 1 - equity / peakEquity : 0;
  const sizeScale = drawdown >= DD_HALVE ? 0.5 : 1;

  // --- exits first: a symbol sold this bar is not re-bought this bar ---
  const soldNow = new Set<string>();
  for (let i = lots.length - 1; i >= 0; i--) {
    const lot = lots[i];
    const pos = state.positions.get(lot.symbol);
    if (pos === undefined || pos.qty === 0n || pos.cost === 0n) {
      lots.splice(i, 1);
      continue;
    }
    // Only the freshest lot of a symbol drives the exit of the whole
    // aggregated position; older lots of the same symbol ride along.
    if (lots.some((other, j) => j > i && other.symbol === lot.symbol)) continue;
    const mark = Number(state.value(lot.symbol, pos.qty));
    const ret = mark / Number(pos.cost) - 1;
    if (ret > lot.peakRet) lot.peakRet = ret;
    const age = seq - lot.openedSeq;
    const holdLimit = lot.filler ? FILLER_HOLD_BARS : HOLD_BARS;
    const exit =
      ret >= TAKE_PROFIT ||
      ret <= STOP_LOSS ||
      (lot.peakRet >= TRAIL_ARM && lot.peakRet - ret >= TRAIL_GIVEBACK) ||
      age >= holdLimit;
    if (exit) {
      orders.push({ side: 'sell', symbol: lot.symbol, qty: pos.qty, max_slippage_bps: SLIPPAGE_BPS });
      soldNow.add(lot.symbol);
      cooldownUntil.set(lot.symbol, seq + COOLDOWN_BARS);
      for (let j = lots.length - 1; j >= 0; j--) {
        if (lots[j].symbol === lot.symbol) lots.splice(j, 1);
      }
    }
  }

  // Cash reserved by buys already decided in this reply: a sell's
  // proceeds never fund a same-reply buy, so budget buys against the
  // cash on hand minus what earlier buys in this reply committed.
  let cashLeft = state.cash;
  const minNotional = BigInt(state.hello.fees.min_notional_quote_units);

  const tryBuy = (symbol: string, frac: number, filler: boolean): boolean => {
    if (lots.length >= MAX_SLOTS) return false;
    if (soldNow.has(symbol)) return false;
    if ((cooldownUntil.get(symbol) ?? -1) > seq) return false;
    let want = BigInt(Math.floor(equity * frac * sizeScale));
    const room = state.weightRoom(symbol);
    if (want > room) want = room;
    if (want > cashLeft) want = cashLeft;
    if (want < minNotional) return false;
    orders.push({ side: 'buy', symbol, notional_quote_units: want, max_slippage_bps: SLIPPAGE_BPS });
    cashLeft -= want;
    lots.push({ symbol, openedSeq: seq, peakRet: 0, filler });
    return true;
  };

  // --- dip entries, deepest washout first ---
  interface Candidate { symbol: string; depth: number }
  const candidates: Candidate[] = [];
  for (const symbol of UNIVERSE) {
    if ((buysUsed.get(symbol) ?? 0) >= MAX_BUYS_PER_SYMBOL) continue;
    if (state.positions.has(symbol)) continue;
    const hist = closes.get(symbol) ?? [];
    const dip8 = retOver(hist, 8);
    const dip24 = retOver(hist, 24);
    const r1 = retOver(hist, 1);
    if (r1 === null || r1 < CONFIRM_MIN) continue;
    const washed =
      (dip8 !== null && dip8 <= DIP8_MAX) || (dip24 !== null && dip24 <= DIP24_MAX);
    if (!washed) continue;
    candidates.push({ symbol, depth: Math.min(dip8 ?? 0, dip24 ?? 0) });
  }
  candidates.sort((a, b) => a.depth - b.depth);
  for (const cand of candidates) {
    if (tryBuy(cand.symbol, SIZE_FRAC, false)) {
      buysUsed.set(cand.symbol, (buysUsed.get(cand.symbol) ?? 0) + 1);
    }
  }

  // --- filler: keep some capital working while fills are scarce ---
  if (
    seq >= FILLER_START_SEQ &&
    seq % FILLER_EVERY === 0 &&
    filledCount < FILLER_UNTIL_FILLED
  ) {
    // Pick the name with the strongest 24-bar trend that we do not hold:
    // filler rides relative strength rather than catching knives.
    let best: string | null = null;
    let bestTrend = -Infinity;
    for (const symbol of UNIVERSE) {
      if (state.positions.has(symbol)) continue;
      const trend = retOver(closes.get(symbol) ?? [], 24);
      if (trend !== null && trend > bestTrend) {
        bestTrend = trend;
        best = symbol;
      }
    }
    if (best !== null) tryBuy(best, FILLER_FRAC, true);
  }

  return orders;
}

await runBars({ onBatch: strategy });
