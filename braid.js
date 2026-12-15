// Open Book Lab — braids, Dehornoy ordering via Dynnikov coordinates, FDTC, right-veering
// Planar page = disk with n holes; holes ↔ punctures 1..n on a line; outer boundary ↔ boundary of the disk.
(function (root) {
  'use strict';
  const B = v => BigInt(v);
  const pos = x => (x > 0n ? x : 0n), neg = x => (x < 0n ? x : 0n);

  // Right action of σ_i^e on (a_1,b_1,…,a_n,b_n) ∈ Z^{2n} (Dynnikov; formulas as in arXiv:1103.4441, (2.1)–(2.3))
  function act(x, i, e) {
    const k = 2 * (i - 1), a = x[k], b = x[k + 1], c = x[k + 2], d = x[k + 3];
    if (e > 0) {
      const t = a - neg(b) - c + pos(d);
      x[k] = a + pos(b) + pos(pos(d) - t); x[k + 1] = d - pos(t); x[k + 2] = c + neg(d) + neg(neg(b) + t); x[k + 3] = b + pos(t);
    } else {
      const f = a + neg(b) - c - pos(d);
      x[k] = a - pos(b) - pos(pos(d) + f); x[k + 1] = d + neg(f); x[k + 2] = c - neg(d) - neg(neg(b) - f); x[k + 3] = b - neg(f);
    }
  }
  const start = n => { const x = []; for (let i = 0; i < n; i++) x.push(0n, 1n); return x; };
  function apply(x, letters) { for (const [i, e] of letters) act(x, i, e); return x; }
  // Dehornoy sign of the braid whose Dynnikov vector is x: first non-zero of (a_1, b_1−1, a_2, b_2−1, …)
  function signOf(x) { for (let k = 0; k < x.length; k++) { const v = k % 2 ? x[k] - 1n : x[k]; if (v !== 0n) return v > 0n ? 1 : -1; } return 0; }
  const eq = (x, y) => x.length === y.length && x.every((v, i) => v === y[i]);

  const deltaSq = n => { const w = []; for (let r = 0; r < n; r++) for (let i = 1; i < n; i++) w.push([i, 1]); return w; };
  const inv = w => w.slice().reverse().map(([i, e]) => [i, -e]);
  const twist = (i, j) => { const w = []; for (let r = 0; r <= j - i; r++) for (let s = i; s < j; s++) w.push([s, 1]); return w; }; // full twist of strands i..j
  function permutation(n, letters) { const p = Array.from({ length: n }, (_, i) => i); for (const [i] of letters) { const t = p[i - 1]; p[i - 1] = p[i]; p[i] = t; } return p; }

  // ---------- parser: s3, s3^-1, s3', S3, T1-3, T2, D, (…)^k ----------
  function garside(n) { const w = []; for (let k = n - 1; k >= 1; k--) for (let i = 1; i <= k; i++) w.push([i, 1]); return w; } // Δ, the half twist
  // Every group (…)^k multiplies the letters AND the twist bookkeeping, and swaps the signs when k < 0.
  function parse(str, n) {
    const toks = String(str).replace(/σ/g, 's').replace(/τ/g, 'T').replace(/Δ²|Δ\^2/g, 'D').replace(/Δ/g, 'H').replace(/⁻¹/g, '^-1').replace(/[{}]/g, '')
      .match(/\(|\)(\^-?\d+)?|[sS]\d+'?(\^-?\d+)?|T\d+(-\d+)?(\^-?\d+)?|[DH](\^-?\d+)?|[^\s,]+/g) || [];
    let pos = 0;
    const expo = t => { const m = t.match(/\^(-?\d+)$/); return m ? parseInt(m[1], 10) : 1; };
    const pow = (w, k) => { let out = []; const base = k < 0 ? inv(w) : w; for (let r = 0; r < Math.abs(k); r++) out = out.concat(base); return out; };
    const empty = () => ({ w: [], hole: new Array(n).fill(0), outer: 0, sigma: false, half: false, pos: false, neg: false });
    const merge = (a, b) => { a.w = a.w.concat(b.w); b.hole.forEach((v, i) => a.hole[i] += v); a.outer += b.outer; a.sigma = a.sigma || b.sigma; a.half = a.half || b.half; a.pos = a.pos || b.pos; a.neg = a.neg || b.neg; };
    const raise = (g, k) => { const r = empty(); if (k === 0) return r; r.w = pow(g.w, k); r.hole = g.hole.map(v => v * k); r.outer = g.outer * k; r.sigma = g.sigma; r.half = g.half; r.pos = k > 0 ? g.pos : g.neg; r.neg = k > 0 ? g.neg : g.pos; return r; };
    const twistTok = (e, letters, holeIdx, isOuter) => { const r = empty(); if (!e) return r; r.w = letters ? pow(letters, e) : []; if (holeIdx >= 0) r.hole[holeIdx] = e; if (isOuter) r.outer = e; r.pos = e > 0; r.neg = e < 0; return r; };
    function seq(depth) {
      const acc = empty();
      while (pos < toks.length) {
        const t = toks[pos++];
        if (t === '(') { const inner = seq(depth + 1); merge(acc, raise(inner, expo(toks[pos - 1]))); continue; }
        if (t[0] === ')') { if (!depth) throw new Error('paren'); return acc; }
        let m;
        if ((m = t.match(/^([sS])(\d+)('?)(\^(-?\d+))?$/))) {
          const i = +m[2]; if (i < 1 || i >= n) throw new Error('index:' + t);
          const e = (m[1] === 'S' ? -1 : 1) * (m[3] ? -1 : 1) * (m[5] ? +m[5] : 1), r = empty(); r.w = pow([[i, 1]], e); r.sigma = e !== 0; merge(acc, r); continue;
        }
        if ((m = t.match(/^T(\d+)(-(\d+))?(\^(-?\d+))?$/))) {
          const i = +m[1], j = m[3] ? +m[3] : i, e = m[5] ? +m[5] : 1; if (i < 1 || j > n || j < i) throw new Error('hole:' + t);
          merge(acc, i === j ? twistTok(e, null, i - 1, n === 1) : twistTok(e, twist(i, j), -1, i === 1 && j === n)); continue;
        }
        if ((m = t.match(/^D(\^(-?\d+))?$/))) { const e = m[2] ? +m[2] : 1; merge(acc, twistTok(e, n >= 2 ? deltaSq(n) : null, n === 1 ? 0 : -1, true)); continue; }
        if ((m = t.match(/^H(\^(-?\d+))?$/))) { const e = m[2] ? +m[2] : 1, r = empty(); r.w = n >= 2 ? pow(garside(n), e) : []; r.sigma = n >= 2 && e !== 0; r.half = e !== 0; merge(acc, r); continue; }
        throw new Error('token:' + t);
      }
      if (depth) throw new Error('paren'); return acc;
    }
    const g = seq(0);
    // n = 1 (annulus): every twist is a power of the core twist; T1 and D are the same curve, count it once
    const total = n === 1 ? g.hole[0] : null;
    return { letters: g.w, holeTw: g.hole, sigma: g.sigma, half: g.half, negTw: g.neg, posTw: g.pos, outer1: g.outer, total };
  }

  // ---------- floor, FDTC, periodicity, growth ----------
  function floorOf(xb, n, guess) { // xb = Dynnikov vector of β; largest m with Δ^{-2m}β ≥ 1 (Δ² is central)
    const D2 = deltaSq(n), Di = inv(D2), memo = new Map();
    const test = m => { if (memo.has(m)) return memo.get(m); const y = xb.slice(); for (let r = 0; r < Math.abs(m); r++) apply(y, m >= 0 ? Di : D2); const v = signOf(y) >= 0; memo.set(m, v); return v; };
    let lo = guess, hi = guess + 1, step = 1;
    while (!test(lo)) { hi = lo; lo -= step; step *= 2; }
    step = 1; while (test(hi)) { lo = hi; hi += step; step *= 2; }
    while (hi - lo > 1) { const mid = Math.floor((lo + hi) / 2); if (test(mid)) lo = mid; else hi = mid; }
    return lo;
  }
  function candidates(lo, hi, n) { const out = []; for (let q = 1; q <= n; q++) { const p0 = Math.ceil(lo * q - 1e-12), p1 = Math.floor(hi * q + 1e-12); for (let p = p0; p <= p1; p++) if (gcd(p, q) === 1 || (p === 0 && q === 1)) out.push({ p: p || 0, q }); } return out; }
  function gcd(a, b) { a = Math.abs(a); b = Math.abs(b); while (b) [a, b] = [b, a % b]; return a; }
  function analyse(n, str, opts) {
    opts = opts || {};
    const P = parse(str, n), w = P.letters;
    const perm = permutation(n, w), pure = perm.every((v, i) => v === i);
    const x1 = apply(start(n), w);
    const res = { n, letters: w.length, pure, perm, sign: signOf(x1), holeTw: P.holeTw, sigma: P.sigma, half: P.half, positiveFactorization: !P.sigma && !P.half && !P.negTw };
    // floors of powers: c ∈ [⌊β^k⌋/k, (⌊β^k⌋+1)/k] for every k; stop once one rational with denominator ≤ n remains
    if (n === 1) { const c = P.total; Object.assign(res, { floor: c, floors: [c], lo: c, hi: c, fdtc: { p: c, q: 1 }, exact: true, period: null, lambda: 1, intervals: [[c, c]] }); return res; }
    const K = Math.min(opts.K || (n * n + 1), 40), floors = [], intervals = []; let xk = start(n), lo = -Infinity, hi = Infinity, f1 = 0;
    for (let k = 1; k <= K; k++) {
      apply(xk, w); const f = floorOf(xk, n, k === 1 ? 0 : Math.floor(k * f1));
      if (k === 1) f1 = f; floors.push(f); intervals.push([f / k, (f + 1) / k]); lo = Math.max(lo, f / k); hi = Math.min(hi, (f + 1) / k);
      const cand = candidates(lo, hi, n); if (cand.length === 1 && k >= 2) break;
    }
    res.floor = floors[0]; res.floors = floors; res.intervals = intervals; res.lo = lo; res.hi = hi;
    const cand = candidates(lo, hi, n);
    res.fdtc = cand.length ? cand.reduce((x, y) => (y.q < x.q ? y : x)) : null; res.exact = cand.length === 1;
    // periodic: β^k = Δ^{2m} for some k ≤ n(n−1)
    res.period = null;
    const best = res.fdtc; if (best) { xk = start(n); for (let k = 1; k <= Math.min(n * (n - 1), 40); k++) { apply(xk, w); const num = k * best.p; if (num % best.q) continue; const m = num / best.q; const y = apply(start(n), [].concat(...Array(Math.abs(m)).fill(m >= 0 ? deltaSq(n) : inv(deltaSq(n))))); if (eq(xk, y)) { res.period = { k, m }; break; } } }
    // exponential growth (dilatation estimate) of the curve diagram under β
    let xg = start(n), prev = 0, lam = 1; const steps = 36;
    for (let k = 1; k <= steps; k++) { apply(xg, w); const mx = xg.reduce((s, v) => s + (v < 0n ? -v : v), 0n); const lg = mx > 0n ? Math.log(Number(mx.toString().slice(0, 15))) + Math.max(0, mx.toString().length - 15) * Math.LN10 : 0; if (k > steps - 8) lam = Math.exp((lg - prev)); prev = lg; }
    res.lambda = lam;
    return res;
  }
  // Gay–Mark page (from engine.planarOpenBook) as a twist word; holes are in DFS order so every curve is an interval
  function wordFromPage(pob) {
    const H = pob.holes.length, toks = [];
    for (const c of pob.curves) { const a = Math.min(...c.set) + 1, b = Math.max(...c.set) + 1; toks.push(a === b ? `T${a}` : `T${a}-${b}`); }
    return { n: H, word: toks.join(' ') };
  }


  // ---------- open book → contact surgery diagram (planar page, twists along interval curves) ----------
  // S³ = (D_n, ∏ τ_{h_j}); every further twist τ_γ^{±1} is contact ∓1 surgery on the Legendrian unknot K_γ on a page
  // (Etnyre, Lectures, Thm 5.7). For a curve enclosing the holes A: tb = −|A| (page framing), rot = 1 − |A| (counterclockwise,
  // rotation of a planar curve is 1 minus the holes it encloses, Etnyre–Ozbagci), lk(K_A, K_B) = −|A ∩ B| for curves on different pages.
  function fracSolve(L, r) { // exact L x = r with BigInt fractions; returns [num[], den] or null
    const n = L.length, A = L.map((row, i) => row.map(v => BigInt(v)).concat([BigInt(r[i])]));
    let prev = 1n; const perm = [];
    for (let k = 0; k < n; k++) {
      let p = k; while (p < n && A[p][k] === 0n) p++; if (p === n) return null; if (p !== k) [A[p], A[k]] = [A[k], A[p]];
      for (let i = k + 1; i < n; i++) { for (let j = k + 1; j <= n; j++) A[i][j] = (A[i][j] * A[k][k] - A[i][k] * A[k][j]) / prev; A[i][k] = 0n; }
      prev = A[k][k];
    }
    const det = A[n - 1][n - 1]; // Bareiss: last pivot = det (up to row-swap sign)
    // back substitution in fractions with common denominator det
    const x = new Array(n).fill(null);
    for (let i = n - 1; i >= 0; i--) { // x_i = (b_i - Σ a_ij x_j) / a_ii with rational x_j = num_j / det
      let num = A[i][n] * det; for (let j = i + 1; j < n; j++) num -= A[i][j] * x[j];
      x[i] = num / A[i][i];
    }
    return [x, det]; // x_i / det
  }
  function eigenSigns(M) { // Jacobi eigenvalues of a symmetric matrix
    const n = M.length, a = M.map(r => r.map(Number));
    for (let sweep = 0; sweep < 100; sweep++) {
      let off = 0; for (let i = 0; i < n; i++) for (let j = i + 1; j < n; j++) off += a[i][j] * a[i][j]; if (off < 1e-18) break;
      for (let p = 0; p < n; p++) for (let q = p + 1; q < n; q++) {
        if (Math.abs(a[p][q]) < 1e-15) continue;
        const th = (a[q][q] - a[p][p]) / (2 * a[p][q]), t = Math.sign(th || 1) / (Math.abs(th) + Math.sqrt(th * th + 1)), c = 1 / Math.sqrt(t * t + 1), s = t * c;
        for (let k = 0; k < n; k++) { const akp = a[k][p], akq = a[k][q]; a[k][p] = c * akp - s * akq; a[k][q] = s * akp + c * akq; }
        for (let k = 0; k < n; k++) { const apk = a[p][k], aqk = a[q][k]; a[p][k] = c * apk - s * aqk; a[q][k] = s * apk + c * aqk; }
      }
    }
    const ev = a.map((r, i) => r[i]); return { pos: ev.filter(v => v > 1e-9).length, neg: ev.filter(v => v < -1e-9).length, zero: ev.filter(v => Math.abs(v) <= 1e-9).length };
  }
  function surgeryFromWord(n, str, O) {
    const toks = String(str).replace(/τ/g, 'T').replace(/Δ²|Δ\^2/g, 'D').replace(/⁻¹/g, '^-1').trim().split(/[\s,]+/).filter(Boolean);
    const twists = [];
    for (const t of toks) {
      let m;
      if ((m = t.match(/^T(\d+)(-(\d+))?(\^(-?\d+))?$/))) { const i = +m[1], j = m[3] ? +m[3] : i, e = m[5] ? +m[5] : 1; if (i < 1 || j > n || j < i) throw new Error('hole:' + t); for (let r = 0; r < Math.abs(e); r++) twists.push({ a: i, b: j, s: Math.sign(e) }); continue; }
      if ((m = t.match(/^D(\^(-?\d+))?$/))) { const e = m[2] ? +m[2] : 1; for (let r = 0; r < Math.abs(e); r++) twists.push({ a: 1, b: n, s: Math.sign(e) }); continue; }
      throw new Error('surgery:' + t);
    }
    const comps = [];
    for (let h = 1; h <= n; h++) { const m = twists.filter(x => x.a === h && x.b === h).reduce((u, x) => u + x.s, 0) - 1; for (let r = 0; r < Math.abs(m); r++) comps.push({ a: h, b: h, eps: m > 0 ? -1 : 1, base: true }); }
    twists.filter(x => !(x.a === x.b) || n === 0).forEach(x => comps.push({ a: x.a, b: x.b, eps: -x.s }));
    comps.forEach(c => { c.k = c.b - c.a + 1; c.tb = -c.k; c.rot = 1 - c.k; c.f = c.tb + c.eps; });
    const N = comps.length, ov = (x, y) => Math.max(0, Math.min(x.b, y.b) - Math.max(x.a, y.a) + 1);
    const L = comps.map((x, i) => comps.map((y, j) => i === j ? x.f : -ov(x, y)));
    const res = { n, comps, L, q: comps.filter(c => c.eps > 0).length, stein: comps.every(c => c.eps < 0) };
    if (!N) { Object.assign(res, { s3: true, h1: [], det: 1, sigma: 0, chi: 1, d3: { n: -1, d: 2 }, c2: { n: 0, d: 1 } }); return res; }
    const S = O.smith(L); res.h1 = S.d.map(Math.abs).filter(v => v !== 1); res.det = O.detBareiss(L);
    const sg = eigenSigns(L); res.inertia = sg; res.sigma = sg.pos - sg.neg; res.chi = 1 + N;
    if (res.det !== 0) {
      const sol = fracSolve(L, comps.map(c => c.rot)); const [x, det] = sol; // L^{-1} r = x/det
      let num = 0n; comps.forEach((c, i) => { num += BigInt(c.rot) * x[i]; }); // c² = r·x/det
      const c2 = O.frac(Number(num), Number(det)); res.c2 = c2;
      // d3 = (c² − 3σ − 2χ)/4 + q
      res.d3 = O.frac(c2.n - (3 * res.sigma + 2 * res.chi - 4 * res.q) * c2.d, 4 * c2.d);
    }
    return res;
  }

  const api = { garside, surgeryFromWord, act, start, apply, signOf, deltaSq, inv, twist, permutation, parse, floorOf, analyse, wordFromPage };
  if (typeof module !== 'undefined' && module.exports) module.exports = api; else root.OBLB = api;
})(typeof window !== 'undefined' ? window : globalThis);
