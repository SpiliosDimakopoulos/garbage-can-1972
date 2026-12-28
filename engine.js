// Garbage can model (Cohen, March, Olsen 1972), written from the published description and checked against its Fortran listing.
// The arithmetic is a parameter: that is the point of this file.
(function (root) {
'use strict';
const pow2 = k => 2 ** k;
const expo = x => { let e = Math.floor(Math.log2(Math.abs(x))) + 1; const a = Math.abs(x); if (pow2(e) <= a) e++; if (pow2(e - 1) > a) e--; return e; };
// Round the exact value n/d (BigInt, d > 0) to p significant bits. half: 'away' | 'even' | 'up' (toward plus infinity) | 'chop'
function roundQ(n, d, p, half) {
  if (n === 0n) return 0;
  const neg = n < 0n; if (neg) n = -n;
  const len = v => v.toString(2).length;
  let e = len(n) - len(d); // n/d in [2^(e-1), 2^(e+1))
  const up = (v, k) => k > 0 ? v << BigInt(k) : v;
  if (up(n, -e) >= up(d, e)) e++; // now n/d in [2^(e-1), 2^e)
  const s = p - e, N = up(n, s), D = up(d, -s);
  let q = N / D; const r = 2n * (N % D);
  if (half !== 'chop' && (r > D || (r === D && (half === 'away' || (half === 'up' && !neg) || (half === 'even' && (q & 1n)))))) q++;
  return (neg ? -1 : 1) * Number(q) * pow2(-s);
}
function toQ(x) { // double -> exact fraction
  if (x === 0) return [0n, 1n];
  const s = 53 - expo(x), m = BigInt(x * pow2(s)); // exact: x*2^s is an integer below 2^53
  return s > 0 ? [m, 1n << BigInt(s)] : [m << BigInt(-s), 1n];
}
const memo = f => { const c = new Map(); return (a, b) => { const k = a + '|' + b; let v = c.get(k); if (v === undefined) c.set(k, v = f(a, b)); return v; }; };
function binary(p, half) {
  const q2 = f => memo((a, b) => { const [n, d] = toQ(a), [m, e] = toQ(b); const [x, y] = f(n, d, m, e); return roundQ(x, y, p, half); });
  const ch = half === 'chop' ? 'away' : half; // constants are rounded by the compiler
  return {
    con: (n, d) => roundQ(BigInt(n), BigInt(d), p, ch),
    add: q2((n, d, m, e) => [n * e + m * d, d * e]), sub: q2((n, d, m, e) => [n * e - m * d, d * e]),
    mul: q2((n, d, m, e) => [n * m, d * e]), div: q2((n, d, m, e) => m < 0n ? [-n * e, -d * m] : [n * e, d * m]) };
}
const ARITH = {
  double: () => ({ con: (n, d) => n / d, add: (a, b) => a + b, sub: (a, b) => a - b, mul: (a, b) => a * b, div: (a, b) => a / b }),
  single: () => { const f = Math.fround; return { con: (n, d) => f(n / d), add: (a, b) => f(a + b), sub: (a, b) => f(a - b), mul: (a, b) => f(a * b), div: (a, b) => f(a / b) }; },
  pdp10: () => binary(27, 'away'),
  // every quantity is a whole number of hundredths, so integers are exact
  exact: () => ({ con: (n, d) => n * 100 / d, add: (a, b) => a + b, sub: (a, b) => a - b, mul: (a, b) => a * b / 100, div: (a, b) => a * 100 / b }),
};
const CHOICES = [[8, 5, 6, 7, 4, 9, 2, 10, 3, 1], [9, 3, 10, 8, 2, 1, 7, 5, 6, 4]];
const PROBLEMS = [[9, 5, 8, 7, 10, 3, 3, 1, 7, 9, 6, 8, 5, 2, 4, 2, 4, 10, 6, 1], [5, 4, 3, 1, 3, 5, 7, 6, 10, 9, 2, 4, 10, 1, 7, 8, 8, 9, 6, 2]];
const problemMay = (a, j, i) => a === 0 || (a === 1 ? j - i <= (j >> 1) : i === (j + 1) >> 1);
const personMay = (d, k, i) => d === 0 || (d === 1 ? i >= k : i === k);

// One organisation: load, access, decision, energy (each 0..2); cs, ps = which entry order. Indices from 1, as in the paper.
function run(A, load, acc, dec, en, cs, ps, coef) {
  const N = A.con(1, 1), xerp = A.mul(A.con(load + 1, 1), A.con(11, 10)), start = A.con(11, 10), ten = A.con(10, 1);
  const cf = t => coef ? A.con(coef[t - 1], 10) : A.con(6, 10), energy = [0];
  for (let k = 1; k <= 10; k++) energy.push(en === 1 ? A.con(55, 100) : A.div(A.con(en === 0 ? k : 11 - k, 1), ten));
  const need = Array(11).fill(start), spent = Array(11).fill(0), ch = Array(11).fill(0), pr = Array(21).fill(0), at = Array(21).fill(0), kd = Array(11).fill(0);
  const S = { probActive: 0, probLatent: 0, probMoves: 0, probLeft: 20, dmMoves: 0, dmIdle: 0, choiceTime: 0, choiceLeft: 10, byResolution: 0, byOversight: 0, byFlight: 0 };
  const visited = Array.from({ length: 11 }, () => false), how = Array(11).fill(0), hist = []; let ties = 0;
  let prevAt = null, prevKd = null;
  for (let t = 1; t <= 20; t++) {
    for (let i = 1; i <= 10; i++) if (CHOICES[cs][i - 1] === t) ch[i] = 1;
    for (let j = 1; j <= 20; j++) if (PROBLEMS[ps][j - 1] === t) pr[j] = 1;
    const na = Array(21).fill(0), nk = Array(11).fill(0);
    for (let j = 1; j <= 20; j++) { if (pr[j] !== 1) continue; let s = Infinity;
      for (let i = 1; i <= 10; i++) { if (ch[i] !== 1 || !problemMay(acc, j, i)) continue;
        const v = at[j] === 0 || at[j] === i ? A.sub(need[i], spent[i]) : A.sub(A.add(xerp, need[i]), spent[i]);
        if (v >= s) continue; s = v; na[j] = i; } }
    const c = cf(t === 1 ? 1 : t - 1), now = cf(t);
    for (let k = 1; k <= 10; k++) { let s = Infinity;
      for (let i = 1; i <= 10; i++) { if (ch[i] !== 1 || !personMay(dec, k, i)) continue;
        let v = A.sub(need[i], spent[i]); if (kd[k] !== 0 && kd[k] !== i) v = A.sub(v, A.mul(energy[k], c));
        if (v >= s) continue; s = v; nk[k] = i; } }
    for (let j = 1; j <= 20; j++) at[j] = na[j];
    for (let k = 1; k <= 10; k++) { kd[k] = nk[k]; if (!kd[k]) S.dmIdle++; }
    for (let i = 1; i <= 10; i++) { if (!ch[i]) continue; need[i] = 0;
      for (let j = 1; j <= 20; j++) if (pr[j] === 1 && at[j] === i) { need[i] = A.add(need[i], xerp); visited[i] = true; }
      for (let k = 1; k <= 10; k++) if (personMay(dec, k, i) && kd[k] === i) spent[i] = A.add(spent[i], A.mul(now, energy[k])); }
    for (let i = 1; i <= 10; i++) { if (ch[i] !== 1 || need[i] > spent[i]) continue; ch[i] = 2; S.choiceLeft--;
      let m = 0; for (let j = 1; j <= 20; j++) if (at[j] === i) { if (pr[j] === 1) m++; pr[j] = 2; }
      if (m) { S.byResolution++; how[i] = 1; S.probLeft -= m; } else if (visited[i]) { S.byFlight++; how[i] = 2; } else { S.byOversight++; how[i] = 3; } }
    for (let i = 1; i <= 10; i++) if (ch[i] === 1) S.choiceTime++;
    const a = at.map((v, j) => pr[j] === 0 ? -1 : pr[j] === 2 ? 1000 : v);
    for (let j = 1; j <= 20; j++) { if (a[j] === 0) S.probLatent++; else if (a[j] > 0 && a[j] < 1000) S.probActive++; if (prevAt && a[j] !== prevAt[j]) S.probMoves++; }
    if (prevKd) for (let k = 1; k <= 10; k++) if (kd[k] !== prevKd[k]) S.dmMoves++;
    prevAt = a; prevKd = kd.slice();
    hist.push({ choices: ch.slice(1), problems: a.slice(1), people: kd.slice(1), how: how.slice(1), need: need.slice(1), spent: spent.slice(1) });
  }
  return { S, hist, how, pr };
}
// All 324 situations.
function runAll(A, coef) { const R = []; for (let l = 0; l < 3; l++) for (let a = 0; a < 3; a++) for (let d = 0; d < 3; d++) for (let e = 0; e < 3; e++) for (let c = 0; c < 2; c++) for (let p = 0; p < 2; p++) R.push(Object.assign(run(A, l, a, d, e, c, p, coef), { l, a, d, e, c, p })); return R; }
const PRINTED = { // published figures: resolution share, problem activity, problem latency, decision maker activity, decision time
  t5: { '0200': [.68, 0, 154, 100, 0], '1110': [.21, 210, 23, 58, 34], '0111': [.65, 57, 60, 66, 14], '1112': [.38, 210, 25, 66, 31], '2112': [.24, 248, 32, 55, 38], '1111': [.31, 200, 30, 58, 28], '0002': [1, 0, 0, 100, 0], '1002': [0, 310, 0, 90, 20], '0001': [1, 0, 0, 100, 0], '1221': [.54, 158, 127, 15, 83], '2211': [.61, 101, 148, 73, 52], '1211': [.62, 78, 151, 76, 39] },
  t1: [[.55, .38, .61, .65], [.30, .04, .27, .60], [.36, .35, .23, .50], [.40, .26, .37, .58]],
  t2: [[114.9, 60.9, 19.5], [204.3, 63.8, 32.9], [211.1, 76.6, 46.1]], t3: [.46, .44, .48, .25], t4: [.86, .65, .54, .60] };
const sum = (R, k) => R.reduce((s, r) => s + r.S[k], 0);
const share = R => { const m = R.length * 10 - sum(R, 'choiceLeft'); return m ? sum(R, 'byResolution') / m : 0; };
function tables(R) {
  const t5 = {}; for (const key in PRINTED.t5) { const g = R.filter(r => '' + r.l + r.a + r.d + r.e === key); t5[key] = [share(g), ...['probActive', 'probLatent', 'dmMoves', 'choiceTime'].map(k => sum(g, k) / 4)]; }
  // Table 1 averages each organisation type's own share; its margins are the means of the nine body cells.
  const type = {}; for (const r of R) (type['' + r.l + r.a + r.d + r.e] ||= []).push(r);
  const mean = (l, a) => { const v = Object.keys(type).filter(k => (l === 3 || +k[0] === l) && (a === 3 || +k[1] === a)).map(k => share(type[k])); return v.reduce((x, y) => x + y) / v.length; };
  const t1 = [0, 1, 2, 3].map(l => [3, 0, 1, 2].map(a => mean(l, a)));
  const t2 = [0, 1, 2].map(l => { const g = R.filter(r => r.l === l); return ['probActive', 'dmMoves', 'choiceTime'].map(k => sum(g, k) / g.length); });
  const cell = (rows, n, order, hit) => { const o = [[0, 0], [0, 0], [0, 0], [0, 0]]; for (const r of rows) for (let j = 1; j <= n * 2; j++) { const x = hit(r, j); if (x < 0) continue; const c = (j > n ? 2 : 0) + (order(r)[j - 1] > 5 ? 1 : 0); o[c][0] += x; o[c][1]++; } return o.map(v => v[0] / v[1]); };
  const t3 = cell(R.filter(r => r.a === 1), 10, r => PROBLEMS[r.p], (r, j) => +(r.pr[j] === 2));
  const t4 = cell(R.filter(r => r.a === 1 || r.d === 1), 5, r => CHOICES[r.c], (r, i) => r.how[i] ? +(r.how[i] > 1) : -1);
  return { t1, t2, t3, t4, t5 };
}
const api = { ARITH, binary, run, runAll, tables, PRINTED, CHOICES, PROBLEMS };
if (typeof module !== 'undefined') module.exports = api; else root.GC = api;
})(this);
