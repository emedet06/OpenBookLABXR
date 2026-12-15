// Open Book Lab — computation core (v0)
// Seifert M(e0; r1..rk) over S^2  ->  star plumbing  ->  H1, d-invariants,
// Stein structures (Legendrian realizations), d3, planarity obstructions
// (Ozsvath–Stipsicz–Szabo tower test, Etnyre lattice test), Gay–Mark-type
// planar open book with FDTC of the resulting multitwist.
(function (root) {
  'use strict';

  // ---------- small number helpers ----------
  function gcd(a, b) { a = Math.abs(a); b = Math.abs(b); while (b) { const t = a % b; a = b; b = t; } return a; }
  const BIG = x => typeof x === 'bigint' ? x : BigInt(x), MAXS = BigInt(Number.MAX_SAFE_INTEGER);
  function fracB(n, d) { // exact; returns Numbers when they are safe, BigInts otherwise
    n = BIG(n); d = BIG(d); if (d < 0n) { n = -n; d = -d; } let a = n < 0n ? -n : n, b = d; while (b) { const t = a % b; a = b; b = t; } const g = a || 1n; n /= g; d /= g;
    return (n <= MAXS && n >= -MAXS && d <= MAXS) ? { n: Number(n), d: Number(d) } : { n, d };
  }
  function frac(n, d) {
    if (typeof n === 'bigint' || typeof d === 'bigint' || !Number.isSafeInteger(n) || !Number.isSafeInteger(d)) return fracB(n, d);
    if (d < 0) { n = -n; d = -d; } const g = gcd(n, d) || 1; return { n: n / g, d: d / g };
  }
  function fstr(f) { return String(f.d) === '1' ? String(f.n) : f.n + '/' + f.d; }
  function fval(f) { return Number(f.n) / Number(f.d); }
  function fsub(a, b) { return fracB(BIG(a.n) * BIG(b.d) - BIG(b.n) * BIG(a.d), BIG(a.d) * BIG(b.d)); }
  function fpos(f) { return BIG(f.n) > 0n; }
  function feq(a, b) { return String(a.n) === String(b.n) && String(a.d) === String(b.d); }
  // fraction-free Gauss–Jordan: returns [s, Adj] with A·Adj = s·I exactly (s = ±det A)
  function adjugate(A) {
    const n = A.length, M = A.map((r, i) => r.map(v => BIG(v)).concat(Array.from({ length: n }, (_, j) => (i === j ? 1n : 0n)))); let prev = 1n;
    for (let k = 0; k < n; k++) {
      if (M[k][k] === 0n) { let p = -1; for (let i = k + 1; i < n; i++) if (M[i][k] !== 0n) { p = i; break; } if (p < 0) return null; [M[k], M[p]] = [M[p], M[k]]; }
      for (let i = 0; i < n; i++) { if (i === k) continue; for (let j = 0; j < 2 * n; j++) { if (j === k) continue; M[i][j] = (M[k][k] * M[i][j] - M[i][k] * M[k][j]) / prev; } M[i][k] = 0n; }
      if (k < n - 1) for (let j = 0; j < 2 * n; j++) if (j !== k) { /* row k keeps its entries; later steps divide consistently */ }
      prev = M[k][k];
    }
    // now M = [diag(d_i) | B] with every d_i = prev = ±det(A) after the final step; rescale rows to a common s
    const sDet = prev, Adj = M.map((r, i) => r.slice(n).map(v => v * sDet / M[i][i]));
    return [sDet, Adj];
  }

  // Hirzebruch–Jung continued fraction p/q = [b1,...,bm]^-, bi >= 2
  function hj(p, q) { const out = []; while (q !== 0) { const b = Math.ceil(p / q); out.push(b); const t = b * q - p; p = q; q = t; } return out; }

  function parseFrac(s) {
    s = String(s).trim(); if (!s) return null;
    const m = s.match(/^(-?\d+)\s*\/\s*(\d+)$/);
    if (m) { const f = frac(parseInt(m[1], 10), parseInt(m[2], 10)); return { q: f.n, p: f.d }; }
    if (/^-?\d+$/.test(s)) return { q: parseInt(s, 10), p: 1 };
    return null;
  }

  // ---------- linear algebra ----------
  function zeros(n, m) { return Array.from({ length: n }, () => new Array(m).fill(0)); }
  function ident(n) { const A = zeros(n, n); for (let i = 0; i < n; i++) A[i][i] = 1; return A; }
  function matvec(A, x) { return A.map(r => r.reduce((s, a, j) => s + a * x[j], 0)); }
  function dot(a, b) { let s = 0; for (let i = 0; i < a.length; i++) s += a[i] * b[i]; return s; }

  function detBareiss(A) {
    const n = A.length; if (n === 0) return 1;
    const M = A.map(r => r.map(v => BigInt(v))); let sign = 1n, prev = 1n;
    for (let k = 0; k < n - 1; k++) {
      if (M[k][k] === 0n) {
        let p = -1; for (let i = k + 1; i < n; i++) if (M[i][k] !== 0n) { p = i; break; }
        if (p < 0) return 0; [M[k], M[p]] = [M[p], M[k]]; sign = -sign;
      }
      for (let i = k + 1; i < n; i++) for (let j = k + 1; j < n; j++) M[i][j] = (M[i][j] * M[k][k] - M[i][k] * M[k][j]) / prev;
      prev = M[k][k];
    }
    return Number(sign * M[n - 1][n - 1]);
  }
  function detBig(A) {
    const n = A.length; if (n === 0) return 1n;
    const M = A.map(r => r.map(v => BigInt(v))); let sign = 1n, prev = 1n;
    for (let k = 0; k < n - 1; k++) {
      if (M[k][k] === 0n) { let p = -1; for (let i = k + 1; i < n; i++) if (M[i][k] !== 0n) { p = i; break; } if (p < 0) return 0n; [M[k], M[p]] = [M[p], M[k]]; sign = -sign; }
      for (let i = k + 1; i < n; i++) for (let j = k + 1; j < n; j++) M[i][j] = (M[i][j] * M[k][k] - M[i][k] * M[k][j]) / prev;
      prev = M[k][k];
    }
    return sign * M[n - 1][n - 1];
  }

  function cholesky(G) { // G = R^T R, R upper triangular; null if not pos. def.
    const n = G.length, R = zeros(n, n);
    for (let i = 0; i < n; i++) {
      let s = G[i][i]; for (let k = 0; k < i; k++) s -= R[k][i] * R[k][i];
      if (s <= 1e-9) return null; R[i][i] = Math.sqrt(s);
      for (let j = i + 1; j < n; j++) { let t = G[i][j]; for (let k = 0; k < i; k++) t -= R[k][i] * R[k][j]; R[i][j] = t / R[i][i]; }
    }
    return R;
  }

  function solveSPD(R, b) { // solve R^T R x = b
    const n = R.length, y = new Array(n), x = new Array(n);
    for (let i = 0; i < n; i++) { let s = b[i]; for (let k = 0; k < i; k++) s -= R[k][i] * y[k]; y[i] = s / R[i][i]; }
    for (let i = n - 1; i >= 0; i--) { let s = y[i]; for (let k = i + 1; k < n; k++) s -= R[i][k] * x[k]; x[i] = s / R[i][i]; }
    return x;
  }

  // Smith normal form: U A V = D (diagonal, d1 | d2 | ...), with U^{-1}, V tracked.
  function smith(Ain) {
    const n = Ain.length, m = Ain[0].length;
    const A = Ain.map(r => r.slice()); const U = ident(n), Ui = ident(n), V = ident(m);
    const rowSwap = (i, j) => { [A[i], A[j]] = [A[j], A[i]]; [U[i], U[j]] = [U[j], U[i]]; for (const r of Ui) { const t = r[i]; r[i] = r[j]; r[j] = t; } };
    const rowAdd = (i, t, q) => { // row_i += q*row_t
      if (!q) return; for (let k = 0; k < m; k++) A[i][k] += q * A[t][k];
      for (let k = 0; k < n; k++) U[i][k] += q * U[t][k];
      for (const r of Ui) r[t] -= q * r[i];
    };
    const rowNeg = (i) => { A[i] = A[i].map(v => -v); U[i] = U[i].map(v => -v); for (const r of Ui) r[i] = -r[i]; };
    const colSwap = (i, j) => { for (const r of A) { const t = r[i]; r[i] = r[j]; r[j] = t; } for (const r of V) { const t = r[i]; r[i] = r[j]; r[j] = t; } };
    const colAdd = (j, t, q) => { if (!q) return; for (const r of A) r[j] += q * r[t]; for (const r of V) r[j] += q * r[t]; };
    const lim = Math.min(n, m);
    for (let t = 0; t < lim; t++) {
      for (let guard = 0; guard < 10000; guard++) {
        let bi = -1, bj = -1, bv = Infinity;
        for (let i = t; i < n; i++) for (let j = t; j < m; j++) { const v = Math.abs(A[i][j]); if (v && v < bv) { bv = v; bi = i; bj = j; } }
        if (bi < 0) break;
        if (bi !== t) rowSwap(t, bi); if (bj !== t) colSwap(t, bj);
        let clean = true; const p = A[t][t];
        for (let i = t + 1; i < n; i++) { const q = Math.floor(A[i][t] / p); rowAdd(i, t, -q); if (A[i][t]) clean = false; }
        for (let j = t + 1; j < m; j++) { const q = Math.floor(A[t][j] / p); colAdd(j, t, -q); if (A[t][j]) clean = false; }
        if (!clean) continue;
        let fixed = false;
        for (let i = t + 1; i < n && !fixed; i++) for (let j = t + 1; j < m; j++) if (A[i][j] % A[t][t] !== 0) { rowAdd(t, i, 1); fixed = true; break; }
        if (!fixed) break;
      }
      if (A[t][t] < 0) rowNeg(t);
    }
    const d = []; for (let i = 0; i < lim; i++) d.push(A[i][i]);
    return { d, U, Ui, V };
  }

  // ---------- plumbing ----------
  function buildPlumbing(e0, rs) {
    const w = [e0], edges = [], legs = [];
    rs.forEach((r, li) => {
      const cf = hj(r.p, r.q); const ids = [];
      cf.forEach((b, k) => { const id = w.length; w.push(-b); ids.push(id); edges.push([k === 0 ? 0 : ids[k - 1], id]); });
      legs.push({ r, cf, ids });
    });
    const n = w.length, Q = zeros(n, n), adj = Array.from({ length: n }, () => []);
    w.forEach((x, i) => Q[i][i] = x);
    edges.forEach(([a, b]) => { Q[a][b] = Q[b][a] = 1; adj[a].push(b); adj[b].push(a); });
    return { w, edges, legs, n, Q, adj };
  }

  // d-invariants via d(Y,t) = max (K^2 + n)/4 (negative-definite star plumbings are
  // almost rational, so this max formula holds: Ozsvath–Szabo, Nemethi).
  function dInvariants(P, opts) {
    const n = P.n, Q = P.Q, G = Q.map(r => r.map(v => -v));
    const R = cholesky(G); if (!R) return null;
    const D = Math.abs(detBareiss(Q));
    const S = smith(Q);
    const K0 = P.w.map(x => ((x % 2) + 2) % 2);
    const classOf = (K) => { // K characteristic -> class coordinates (exact)
      const y = K.map((k, i) => BIG((k - K0[i]) / 2));
      return S.U.map((row, i) => { const di = BIG(Math.abs(S.d[i] || 0)); if (di === 1n) return '0'; let v = 0n; row.forEach((u, j) => { v += BIG(u) * y[j]; }); return String(((v % di) + di) % di); }).join(',');
    };
    const AD = adjugate(Q), sgn = AD ? (AD[0] < 0n ? -1n : 1n) : 1n;
    const Kq = (K) => { // K^T Q^{-1} K · D, exact: Q^{-1} = Adj/s and D = |s|
      if (!AD) { const x = solveSPD(R, K); return Math.round(-dot(K, x) * D); }
      const Kb = K.map(BIG); let v = 0n; for (let i = 0; i < n; i++) { if (!Kb[i]) continue; let r = 0n; for (let j = 0; j < n; j++) r += AD[1][i][j] * Kb[j]; v += Kb[i] * r; }
      const out = sgn * v; return (out <= MAXS && out >= -MAXS) ? Number(out) : out;
    };
    // Fincke–Pohst CVP: minimise (x-c)^T G (x-c)
    function cvp(c) {
      let best = null, bestv = Infinity;
      const x0 = c.map(Math.round); { const dv = x0.map((v, i) => v - c[i]); const t = matvec(G, dv); bestv = dot(dv, t) * (1 + 1e-9) + 1e-7; best = x0.slice(); }
      const x = new Array(n).fill(0);
      (function rec(i, partial) {
        if (i < 0) { if (partial < bestv - 1e-9) { bestv = partial + 1e-9; best = x.slice(); } return; }
        let s = 0; for (let j = i + 1; j < n; j++) s += R[i][j] * (x[j] - c[j]);
        const center = c[i] - s / R[i][i]; const rad = Math.sqrt(Math.max(0, bestv - partial)) / R[i][i];
        const lo = Math.ceil(center - rad - 1e-9), hi = Math.floor(center + rad + 1e-9);
        for (let v = lo; v <= hi; v++) { x[i] = v; const t = R[i][i] * (v - center); const np = partial + t * t; if (np <= bestv + 1e-12) rec(i - 1, np); }
      })(n - 1, 0);
      return best;
    }
    // best representative of the class of a characteristic K, and its d
    function dOfK(K) {
      const c = solveSPD(R, K).map(v => v / 2); // c = G^{-1}K/2
      const xb = cvp(c); const Gx = matvec(G, xb); const Kp = K.map((k, i) => k - 2 * Gx[i]);
      const num = Kq(Kp); return { K: Kp, d: fracB(BIG(num) + BIG(n) * BIG(D), 4n * BIG(D)) };
    }
    const classes = [];
    const ranges = S.d.map(v => Math.max(1, v)); const total = ranges.reduce((a, b) => a * b, 1);
    if (total > ((opts && opts.maxClasses) || 6000)) return { D, S, total, tooMany: true, classOf, Kq, dOfK };
    const z = new Array(n).fill(0);
    for (let idx = 0; idx < total; idx++) {
      let r = idx; for (let i = 0; i < n; i++) { z[i] = r % ranges[i]; r = Math.floor(r / ranges[i]); }
      const y = matvec(S.Ui, z); const K = K0.map((k, i) => k + 2 * y[i]);
      const b = dOfK(K);
      classes.push({ id: classOf(b.K), K: b.K, d: b.d, self: false });
    }
    // self-conjugate (spin) classes: K ~ -K
    const byId = new Map(classes.map(c => [c.id, c]));
    classes.forEach(c => { c.conj = classOf(c.K.map(v => -v)); c.self = c.conj === c.id; });
    return { D, S, total, classes, byId, classOf, Kq, dOfK };
  }

  // ---------- Stein structures from Legendrian realisations ----------
  function steinStructures(P, dinv, cap) {
    if (P.w.some(x => x > -2)) return { ok: false, reason: 'weight' };
    const choices = P.w.map(x => { const a = []; for (let r = x + 2; r <= -x - 2; r += 2) a.push(r); return a; });
    const count = choices.reduce((a, c) => a * c.length, 1);
    const out = []; const lim = Math.min(count, cap || 3000); const n = P.n;
    for (let idx = 0; idx < lim; idx++) {
      let rr = idx; const c = choices.map(ch => { const v = ch[rr % ch.length]; rr = Math.floor(rr / ch.length); return v; });
      const num = BIG(dinv.Kq(c)), D = BIG(dinv.D);
      const c2 = fracB(num, D);
      const d3 = fracB(num + BIG(n - 2) * D, 4n * D);      // d3 = (c^2 - 3sigma - 2chi)/4, sigma=-n, chi=n+1
      const lhs = fracB(num + BIG(n) * D, 4n * D);         // d3 + 1/2 = (c^2+n)/4
      const cls = dinv.classOf(c); const dc = dinv.dOfK(c);
      const gap = fsub(dc.d, lhs);                          // >= 0 ; >0  => not planar (OSS)
      const can = c.every((r, i) => r === P.w[i] + 2) || c.every((r, i) => r === -P.w[i] - 2);
      out.push({ rot: c, c2, d3, cls, dY: dc.d, gap, can });
    }
    return { ok: true, count, list: out, truncated: count > lim };
  }

  // ---------- Etnyre obstruction: does -Q embed in the standard lattice Z^N ? ----------
  function latticeEmbedding(P, budget) {
    const n = P.n, G = P.Q.map(r => r.map(v => -v));
    // BFS order from centre
    const order = [0], seen = new Array(n).fill(false); seen[0] = true;
    for (let k = 0; k < order.length; k++) for (const u of P.adj[order[k]]) if (!seen[u]) { seen[u] = true; order.push(u); }
    const vecs = new Array(n).fill(null); let nodes = 0; budget = budget || 4e6; let aborted = false;
    // sparse vectors: Map coord -> value ; coords are 0..m-1
    function squaresPartitions(R, maxPart) { // nonincreasing positive parts a_i, sum a_i^2 = R
      const res = []; (function rec(rem, mx, acc) { if (rem === 0) { res.push(acc.slice()); return; } for (let a = Math.min(mx, Math.floor(Math.sqrt(rem))); a >= 1; a--) { acc.push(a); rec(rem - a * a, a, acc); acc.pop(); } })(R, maxPart, []);
      return res;
    }
    function place(k, m) {
      if (aborted) return false;
      if (k === order.length) return true;
      const v = order[k], norm = G[v][v];
      const placed = order.slice(0, k);
      // for pruning: per placed vector, its entries by coordinate and suffix norms
      const pv = placed.map(u => { const arr = new Array(m).fill(0); for (const [c, a] of vecs[u]) arr[c] = a; const suf = new Array(m + 1).fill(0); for (let j = m - 1; j >= 0; j--) suf[j] = suf[j + 1] + arr[j] * arr[j]; return { u, arr, suf, target: G[u][v] }; });
      const cur = new Array(m).fill(0);
      function rec(j, rem, partial) {
        if (aborted) return false;
        if (++nodes > budget) { aborted = true; return false; }
        // Cauchy–Schwarz pruning
        for (let t = 0; t < pv.length; t++) { const need = pv[t].target - partial[t]; if (need * need > rem * pv[t].suf[j] + 1e-9) return false; }
        if (j === m) {
          for (const parts of squaresPartitions(rem, 99)) {
            const vec = []; for (let c = 0; c < m; c++) if (cur[c]) vec.push([c, cur[c]]);
            parts.forEach((a, i) => vec.push([m + i, a]));
            vecs[v] = vec; if (place(k + 1, m + parts.length)) return true; vecs[v] = null; if (aborted) return false;
          }
          return false;
        }
        const amax = Math.floor(Math.sqrt(rem));
        for (const a of [0].concat(...Array.from({ length: amax }, (_, i) => [i + 1, -(i + 1)]))) {
          cur[j] = a; const np = partial.map((s, t) => s + a * pv[t].arr[j]);
          if (rec(j + 1, rem - a * a, np)) return true; if (aborted) { cur[j] = 0; return false; }
        }
        cur[j] = 0; return false;
      }
      return rec(0, norm, pv.map(() => 0));
    }
    const ok = place(0, 0);
    if (aborted) return { status: 'unknown', nodes };
    if (!ok) return { status: 'none', nodes };
    let N = 0; vecs.forEach(vv => vv.forEach(([c]) => { N = Math.max(N, c + 1); }));
    const sp = (a, b) => { let t = 0; for (const [i, x] of a) for (const [j, y] of b) if (i === j) t += x * y; return t; };
    const gramOk = vecs.every((a, i) => vecs.every((b, j) => sp(a, b) === -P.Q[i][j]));
    return { status: gramOk ? 'embeds' : 'error', vecs, N, nodes, gramOk };
  }

  // ---------- Gay–Mark-type planar open book (needs e_v + deg_v <= 0 for all v) ----------
  function planarOpenBook(P) {
    const n = P.n, deg = P.adj.map(a => a.length), s = P.w.map((x, i) => -x - deg[i]);
    if (s.some(v => v < 0)) return { ok: false, s, bad: s.map((v, i) => v < 0 ? i : -1).filter(i => i >= 0) };
    // root: a leaf if possible (s>=1), else any vertex with s>=1
    let root = -1; for (let i = n - 1; i >= 0; i--) if (s[i] >= 1 && deg[i] <= 1) { root = i; break; }
    if (root < 0) root = s.findIndex(v => v >= 1); if (root < 0) return { ok: false, s, reason: 'no free boundary' };
    const parent = new Array(n).fill(-1), kids = Array.from({ length: n }, () => []), pre = [];
    (function dfs(v, p) { parent[v] = p; pre.push(v); for (const u of P.adj[v]) if (u !== p) { kids[v].push(u); dfs(u, v); } })(root, -1);
    // holes in DFS order; root keeps one free boundary as the outer boundary
    const holes = []; const holesOf = Array.from({ length: n }, () => []);
    (function assign(v) { const k = v === root ? s[v] - 1 : s[v]; for (let i = 0; i < k; i++) { holesOf[v].push(holes.length); holes.push({ vertex: v }); } for (const u of kids[v]) assign(u); })(root);
    const sub = new Array(n);
    (function collect(v) { let a = holesOf[v].slice(); for (const u of kids[v]) a = a.concat(collect(u)); sub[v] = a; return a; })(root);
    const H = holes.length, all = holes.map((_, i) => i);
    const curves = [];
    curves.push({ set: all, kind: 'outer', v: root });
    for (let v = 0; v < n; v++) holesOf[v].forEach(h => curves.push({ set: [h], kind: 'free', v }));
    for (let v = 0; v < n; v++) if (parent[v] >= 0) curves.push({ set: sub[v].slice(), kind: 'tube', v, p: parent[v] });
    // homological check: planar LF lattice = -I restricted to ker(boundary map)
    const m = curves.length; const Bd = zeros(H, m); curves.forEach((c, j) => c.set.forEach(h => Bd[h][j] = 1));
    let check = null;
    if (H > 0) {
      const S = smith(Bd); const rank = S.d.filter(x => x !== 0).length;
      const ker = []; for (let j = rank; j < m; j++) ker.push(S.V.map(r => r[j]));
      const Gram = ker.map(a => ker.map(b => dot(a, b)));
      const sf = smith(Gram).d.map(Math.abs).filter(x => x !== 1);
      const sq = smith(P.Q).d.map(Math.abs).filter(x => x !== 1);
      // explicit embedding: vertex v -> +[curve entering v] - [necks to the children] - [free curves of v]
      const Rm = Array.from({ length: n }, () => new Array(m).fill(0));
      curves.forEach((c, j) => { if (c.kind === 'outer') Rm[root][j] += 1; else if (c.kind === 'free') Rm[c.v][j] -= 1; else { Rm[c.v][j] += 1; Rm[c.p][j] -= 1; } });
      const DRt = Rm.every(r => Bd.every(row => dot(row, r) === 0));
      const RRt = Rm.every((r, i) => Rm.every((q, j) => dot(r, q) === -P.Q[i][j]));
      check = { b2: ker.length, invLF: sf, invPl: sq, DRt, RRt, same: ker.length === n && JSON.stringify(sf) === JSON.stringify(sq) && DRt && RRt };
    } else check = { b2: m, same: m === n };
    // FDTC of the multitwist at each boundary component = # twists along curves parallel to it
    if (H === 0) return { ok: true, s, root, holes, curves: [], check: { b2: 0, same: n === 1 && P.Q[0][0] === -1, DRt: true, RRt: n === 1 && P.Q[0][0] === -1, disk: true }, fdtc: [{ comp: 'outer', c: 0 }], genus: 0, boundary: 1 };
    const fdtc = [{ comp: 'outer', c: curves.filter(c => c.set.length === H).length }];
    holes.forEach((_, h) => fdtc.push({ comp: 'h' + h, c: curves.filter(c => c.set.length === 1 && c.set[0] === h).length }));
    if (H === 1) fdtc[1].c = fdtc[0].c; // annulus: every curve is parallel to both boundaries
    return { ok: true, s, root, holes, curves, check, fdtc, genus: 0, boundary: H + 1 };
  }

  // ---------- page geometry for drawing and for the monodromy map ----------
  // Page = unit disk with holes on the x-axis. Each twist curve is a rounded box
  // around an interval of holes; nested curves get larger boxes. A positive Dehn
  // twist acts in a thin collar (offset rho±dl) of each box.
  function pageGeometry(pob) {
    const H = pob.holes.length, Wd = 1.4, sp = H > 0 ? Wd / H : 1;
    const hx = j => -Wd / 2 + (j + 0.5) * sp, rh = Math.min(0.07, 0.12 * sp);
    const C = pob.curves.map((c, i) => ({ set: c.set, kind: c.kind, v: c.v, p: c.p, sign: c.sign || 1, knot: !!c.knot, i, a: Math.min(...c.set), b: Math.max(...c.set) }));
    const ord = C.slice().sort((p, q) => p.set.length - q.set.length || p.i - q.i);
    const inside = (o, c) => c !== o && c.set.every(h => o.set.includes(h)) && (c.set.length < o.set.length || c.i < o.i);
    ord.forEach(c => { let m = 0; for (const d of ord) { if (d === c) break; if (inside(c, d)) m = Math.max(m, d.lev); } c.lev = m + 1; });
    const Lmax = Math.max(1, ...C.map(c => c.lev));
    const gx = 0.38 * sp / (Lmax + 0.8), gy = 0.4 / (Lmax + 0.5), dl = 0.35 * Math.min(gx, gy), rho = rh + 1.2 * dl;
    C.forEach(c => { c.cx = (hx(c.a) + hx(c.b)) / 2; c.ex = (hx(c.b) - hx(c.a)) / 2 + (c.lev - 0.5) * gx; c.ey = (c.lev - 0.5) * gy; });
    return { H, sp, hx, rh, C, rho, dl };
  }
  function toParam(c, x, y) {
    const qx = x - c.cx, qy = y, hx = c.ex, hy = c.ey;
    const px = Math.max(-hx, Math.min(hx, qx)), py = Math.max(-hy, Math.min(hy, qy));
    const dx = qx - px, dy = qy - py, s = Math.hypot(dx, dy); if (s === 0) return null;
    const A = Math.PI / 2 * s; let u;
    if (dy === 0) u = dx > 0 ? (qy >= 0 ? qy : 3 * hy + 4 * A + 4 * hx + (qy + hy)) : hy + 2 * A + 2 * hx + (hy - qy);
    else if (dx === 0) u = dy > 0 ? hy + A + (hx - qx) : 3 * hy + 3 * A + 2 * hx + (qx + hx);
    else { let al = Math.atan2(dy, dx); if (al < 0) al += 2 * Math.PI;
      if (dx > 0 && dy > 0) u = hy + s * al; else if (dx < 0 && dy > 0) u = hy + A + 2 * hx + s * (al - Math.PI / 2);
      else if (dx < 0) u = 3 * hy + 2 * A + 2 * hx + s * (al - Math.PI); else u = 3 * hy + 3 * A + 4 * hx + s * (al - 1.5 * Math.PI); }
    return { s, u, P: 4 * hy + 4 * A + 4 * hx };
  }
  function fromParam(c, s, u) {
    const hx = c.ex, hy = c.ey, A = Math.PI / 2 * s; let p;
    if (u < hy) p = [hx + s, u];
    else if ((u -= hy) < A) { const a = u / s; p = [hx + s * Math.cos(a), hy + s * Math.sin(a)]; }
    else if ((u -= A) < 2 * hx) p = [hx - u, hy + s];
    else if ((u -= 2 * hx) < A) { const a = Math.PI / 2 + u / s; p = [-hx + s * Math.cos(a), hy + s * Math.sin(a)]; }
    else if ((u -= A) < 2 * hy) p = [-hx - s, hy - u];
    else if ((u -= 2 * hy) < A) { const a = Math.PI + u / s; p = [-hx + s * Math.cos(a), -hy + s * Math.sin(a)]; }
    else if ((u -= A) < 2 * hx) p = [-hx + u, -hy - s];
    else if ((u -= 2 * hx) < A) { const a = 1.5 * Math.PI + u / s; p = [hx + s * Math.cos(a), -hy + s * Math.sin(a)]; }
    else { u -= A; p = [hx + s, -hy + u]; }
    return [p[0] + c.cx, p[1]];
  }
  function curvePoints(G, c, m) { m = m || 160; const t = toParam(c, c.cx + c.ex + G.rho, 0); const out = []; for (let i = 0; i <= m; i++) out.push(fromParam(c, G.rho, t.P * i / m)); return out; }
  // phi^k on a point; k may be fractional for partial twists (used only for display)
  function mapPoint(G, z, k) {
    for (const c of G.C) {
      if (c.knot) continue;
      const t = toParam(c, z[0], z[1]); if (!t) continue;
      const lo = G.rho - G.dl, hi = G.rho + G.dl; if (t.s <= lo || t.s >= hi) continue;
      const x = (t.s - lo) / (hi - lo), b = x * x * (3 - 2 * x);
      let tau = t.u / t.P - k * c.sign * b; tau -= Math.floor(tau);
      return fromParam(c, t.s, tau * t.P);
    }
    return z;
  }
  function imageArc(G, pts, k, tol) {
    if (!pts || pts.length < 2) return [];
    tol = tol || 0.01; const out = [], f = z => mapPoint(G, z, k), lo = G.rho - G.dl, hi = G.rho + G.dl, fine = G.dl / 3;
    // a segment whose ends lie on opposite sides of a collar (or inside it) must be refined, or a full turn could be lost
    const crosses = (a, b) => { for (const c of G.C) { if (c.knot) continue; const ta = toParam(c, a[0], a[1]), tb = toParam(c, b[0], b[1]); if (!ta || !tb) return true; if (Math.min(ta.s, tb.s) < hi && Math.max(ta.s, tb.s) > lo) return true; } return false; };
    const seg = (a, b, fa, fb, d) => { const L = Math.hypot(a[0] - b[0], a[1] - b[1]); if (d > 18 || (Math.hypot(fa[0] - fb[0], fa[1] - fb[1]) < tol && !(L > fine && crosses(a, b)))) { out.push(fa); return; } const m = [(a[0] + b[0]) / 2, (a[1] + b[1]) / 2], fm = f(m); seg(a, m, fa, fm, d + 1); seg(m, b, fm, fb, d + 1); };
    for (let i = 0; i < pts.length - 1; i++) seg(pts[i], pts[i + 1], f(pts[i]), f(pts[i + 1]), 0);
    out.push(f(pts[pts.length - 1])); return out;
  }
  function presetArc(G, which) {
    const H = G.H;
    if (which === 'B' && H >= 2) { const a = G.hx(0), b = G.hx(H - 1), r = G.rh; return [[a, -r], [a, -0.62], [b, -0.62], [b, -r]]; }
    const a = H ? G.hx(0) : 0; return [[a, -Math.sqrt(1 - a * a)], [a, H ? -G.rh : 0.9]];
  }

  // ---------- arcs on the page: an arc must start and end on the boundary and avoid the holes ----------
  // boundary components: 'o' = outer circle |z| = 1, 'h<j>' = hole j (centre (hx(j),0), radius rh)
  function circles(G) { const C = [{ id: 'o', c: [0, 0], r: 1, inside: false }]; for (let j = 0; j < G.H; j++) C.push({ id: 'h' + j, c: [G.hx(j), 0], r: G.rh, inside: true }); return C; }
  function inSurface(G, z) { if (Math.hypot(z[0], z[1]) >= 1) return false; for (let j = 0; j < G.H; j++) if (Math.hypot(z[0] - G.hx(j), z[1]) <= G.rh) return false; return true; }
  function snapBoundary(G, z, tol) {
    let best = null;
    for (const C of circles(G)) { const dx = z[0] - C.c[0], dy = z[1] - C.c[1], d = Math.hypot(dx, dy), gap = Math.abs(d - C.r); if (gap <= tol && (!best || gap < best.gap)) best = { gap, comp: C.id, z: d ? [C.c[0] + dx / d * C.r, C.c[1] + dy / d * C.r] : [C.c[0] + C.r, C.c[1]] }; }
    return best;
  }
  // first point (t > t0) where the segment a->b meets a boundary circle
  function boundaryHit(G, a, b, t0) {
    t0 = t0 || 1e-9; let best = null; const dx = b[0] - a[0], dy = b[1] - a[1], A = dx * dx + dy * dy; if (!A) return null;
    for (const C of circles(G)) {
      const fx = a[0] - C.c[0], fy = a[1] - C.c[1], B = 2 * (fx * dx + fy * dy), Cc = fx * fx + fy * fy - C.r * C.r, D = B * B - 4 * A * Cc; if (D < 0) continue;
      for (const s of [-1, 1]) { const t = (-B + s * Math.sqrt(D)) / (2 * A); if (t > t0 && t <= 1 && (!best || t < best.t)) best = { t, comp: C.id, z: [a[0] + t * dx, a[1] + t * dy] }; }
    }
    return best;
  }
  function segX(p, q, r, s) { const d = (q[0] - p[0]) * (s[1] - r[1]) - (q[1] - p[1]) * (s[0] - r[0]); if (Math.abs(d) < 1e-14) return false; const u = ((r[0] - p[0]) * (s[1] - r[1]) - (r[1] - p[1]) * (s[0] - r[0])) / d, v = ((r[0] - p[0]) * (q[1] - p[1]) - (r[1] - p[1]) * (q[0] - p[0])) / d; return u > 1e-9 && u < 1 - 1e-9 && v > 1e-9 && v < 1 - 1e-9; }
  // returns [] if pts is a properly embedded arc, else a list of problems
  function arcProblems(G, pts) {
    const out = []; if (!pts || pts.length < 2) return ['short'];
    const tol = 1e-6, onB = z => { const s = snapBoundary(G, z, tol); return s ? s.comp : null; };
    if (!onB(pts[0])) out.push('start'); if (!onB(pts[pts.length - 1])) out.push('end');
    for (let i = 1; i < pts.length - 1; i++) if (!inSurface(G, pts[i])) { out.push('hole'); break; }
    if (!out.includes('hole')) for (let i = 0; i < pts.length - 1; i++) { const h = boundaryHit(G, pts[i], pts[i + 1], i === 0 ? 1e-7 : 1e-9); if (h && h.t < 1 - 1e-7) { out.push('hole'); break; } }
    const back = (a, b, c) => { const ux = b[0] - a[0], uy = b[1] - a[1], vx = c[0] - b[0], vy = c[1] - b[1], L = Math.hypot(ux, uy) * Math.hypot(vx, vy); return L > 0 && (ux * vx + uy * vy) / L < -0.985; };
    const overlap = (p, q, r, t) => { const ux = q[0] - p[0], uy = q[1] - p[1], L = Math.hypot(ux, uy); if (!L) return false; const cr = z => Math.abs(ux * (z[1] - p[1]) - uy * (z[0] - p[0])) / L, pr = z => ((z[0] - p[0]) * ux + (z[1] - p[1]) * uy) / L;
      if (cr(r) > 1e-6 || cr(t) > 1e-6) return false; const a = Math.min(pr(r), pr(t)), b = Math.max(pr(r), pr(t)); return Math.min(b, L) - Math.max(a, 0) > 1e-6; };
    let bad = false;
    for (let i = 1; i < pts.length - 1 && !bad; i++) if (back(pts[i - 1], pts[i], pts[i + 1])) bad = true;
    outer: for (let i = 0; i < pts.length - 1 && !bad; i++) for (let j = i + 2; j < pts.length - 1; j++) if (segX(pts[i], pts[i + 1], pts[j], pts[j + 1]) || overlap(pts[i], pts[i + 1], pts[j], pts[j + 1])) { bad = true; break outer; }
    if (bad) out.push('self');
    return out;
  }

  // ---------- support genus: which statement applies to which contact structure ----------
  // GGP = Ghiggini–Golla–Plamenevskaya, Ann. Inst. Fourier 70 (2020), numbering of the published version.
  // Thm 1.5 configuration in the plumbing: X = a vertex, B_i = neighbours of weight -2 or -3, X·X > -k.
  function ggpConfig(P) {
    for (let v = 0; v < P.n; v++) { const B = P.adj[v].filter(j => P.w[j] === -2 || P.w[j] === -3); if (B.length && P.w[v] > -B.length) return { X: v, B, k: B.length, x2: P.w[v] }; }
    return null;
  }
  // Etnyre–Ozbagci g(Γ): minimum number of maximal linear subtrees containing a bad vertex (star graph: 1 if the centre is bad)
  function eoGenus(P, bad) { if (!bad.length) return 0; if (bad.length === 1 && bad[0] === 0) return 1; return null; }
  function sgReport(R) {
    const P = R.P, k = P.legs.length, allLe2 = P.w.every(x => x <= -2), bad = R.bad, lens = k <= 2;
    if (!R.negdef) {
      // the plumbing is still a Stein filling of every Legendrian realization, but not a negative definite one: Etnyre rules out planarity
      if (!allLe2 || !bad.length) return { can: null, J: null, k, allLe2, lens };
      const g0 = eoGenus(P, bad);
      return { can: null, J: { lo: 1, hi: g0, why: ['indef'].concat(g0 !== null ? ['eo41'] : []) }, g: g0, k, allLe2, lens, indef: true };
    }
    const ggp = ggpConfig(P), etn = R.lattice && R.lattice.status === 'none', g = eoGenus(P, bad);
    const can = { lo: 0, hi: null, why: [] }, J = allLe2 ? { lo: 0, hi: null, why: [] } : null;
    if (lens) { can.hi = 0; can.why.push('lens'); if (J) { J.hi = 0; J.why.push('lens'); } }
    else if (!bad.length) { can.hi = 0; can.why.push('gm'); if (J) { J.hi = 0; J.why.push('sch'); } }
    else {
      can.lo = 1; can.why.push('ggp12');
      if (allLe2 && g !== null) { can.hi = g; can.why.push('eo41', 'bo11'); if (J) { J.hi = g; J.why.push('eo41'); } }
    }
    if (etn) { can.lo = Math.max(can.lo, 1); if (!can.why.includes('etnyre')) can.why.push('etnyre'); if (J) { J.lo = 1; J.why.push('etnyre'); } }
    if (ggp && J) { J.lo = 1; J.why.push('ggp15'); }
    // OSS tower test, structure by structure: a positive gap rules out planarity for that row
    if (J && R.stein && R.stein.ok) { const L = R.stein.list; J.oss = { bad: L.filter(x => x.gap && fpos(x.gap)).length, tested: L.length, total: R.stein.count, canBad: L.some(x => x.can && x.gap && fpos(x.gap)) }; if (J.oss.canBad && can.lo < 1) { can.lo = 1; can.why.push('oss'); } }
    // Σ(2,3,n): the Milnor open book of z on x²+y³+zⁿ = 0 has page {x²+y³ = −εⁿ}, genus 1 with one boundary, and supports ξ_can
    const ps = P.legs.map(l => l.r.p).sort((a, b) => a - b);
    if (k === 3 && R.absdet === 1 && ps[0] === 2 && ps[1] === 3 && can.hi === null) { can.hi = 1; can.why.push('milnor23'); }
    return { can, J, ggp, etn, g, lens, allLe2, k };
  }

  // ---------- independently checkable certificates ----------
  // leading principal minors (exact): Sylvester's criterion, Q < 0  <=>  (-1)^k det Q_k > 0 for all k
  function leadingMinors(A) {
    const n = A.length, M = A.map(r => r.map(v => BIG(v))), out = []; let prev = 1n;
    for (let k = 0; k < n; k++) {
      out.push(M[k][k]); if (M[k][k] === 0n) { for (let r = k + 1; r < n; r++) out.push(null); return out; }
      for (let i = k + 1; i < n; i++) for (let j = k + 1; j < n; j++) M[i][j] = (M[i][j] * M[k][k] - M[i][k] * M[k][j]) / prev;
      prev = M[k][k];
    }
    return out;
  }
  // characteristic polynomial det(xI - A), Faddeev–LeVerrier with exact integers; coefficients c[0..n], c[n] = 1
  function charPoly(A) {
    const n = A.length, Ab = A.map(r => r.map(v => BIG(v))), c = new Array(n + 1).fill(0n); c[n] = 1n;
    let M = Ab.map(r => r.map(() => 0n));
    for (let k = 1; k <= n; k++) {
      const Mk = Ab.map((r, i) => r.map((_, j) => { let v = 0n; for (let l = 0; l < n; l++) v += Ab[i][l] * M[l][j]; return v + (i === j ? c[n - k + 1] : 0n); }));
      let tr = 0n; for (let i = 0; i < n; i++) for (let l = 0; l < n; l++) tr += Ab[i][l] * Mk[l][i];
      c[n - k] = -tr / BigInt(k); M = Mk;
    }
    return c;
  }
  // inertia (b+, b-, b0) of a symmetric integer matrix, exactly: all roots are real, so Descartes' rule counts them
  function inertiaExact(A) {
    const c = charPoly(A), n = A.length; let z = 0; while (z <= n && c[z] === 0n) z++;
    const vars = arr => { let v = 0, last = 0n; for (const x of arr) { if (x === 0n) continue; if (last !== 0n && (x > 0n) !== (last > 0n)) v++; last = x; } return v; };
    const pos = vars(c.slice(z)), neg = vars(c.slice(z).map((x, i) => ((i + z) % 2 ? -x : x)));
    return { pos, neg, zero: z, poly: c.map(String) };
  }
  // Laufer's algorithm for the fundamental cycle; Artin: rational <=> p_a(Z) = 0
  function fundamentalCycle(P) {
    const n = P.n, Q = P.Q, z = new Array(n).fill(1), dotE = v => { let t = 0; for (let u = 0; u < n; u++) t += z[u] * Q[u][v]; return t; };
    let steps = 0; for (;;) { let v = -1; for (let i = 0; i < n; i++) if (dotE(i) > 0) { v = i; break; } if (v < 0 || steps > 100000) break; z[v]++; steps++; }
    const ZE = Array.from({ length: n }, (_, v) => dotE(v)), Z2 = z.reduce((a, zi, v) => a + zi * ZE[v], 0), KZ = z.reduce((a, zi, v) => a + zi * (-2 - P.w[v]), 0);
    const pa = 1 + (Z2 + KZ) / 2;
    return { Z: z.slice(), ZE, Z2, KZ, pa, rational: pa === 0, reduced: z.every(x => x === 1), antinef: ZE.every(x => x <= 0) };
  }
  // proof steps behind every support genus statement: theorem, hypotheses with the data that checks them, conclusion, and what has to be trusted
  function proofSteps(R) {
    const P = R.P, S = R.sg; if (!S) return [];
    const steps = [], n = P.n, minors = leadingMinors(P.Q), negCert = minors.every((m, k) => m !== null && (k % 2 ? m > 0n : m < 0n));
    const minimal = P.w.every((w, v) => !(w === -1 && P.adj[v].length <= 2)), allLe2 = P.w.every(w => w <= -2);
    const H = (key, value, ok, info) => ({ key, value: String(value), ok: !!ok, info: !!info });
    if (S.lens) steps.push({ id: 'lens', ref: 'Schönenberger 2005; GGP Intro', trust: 'theorem', hyps: [H('fibres', S.k, S.k <= 2)], concl: 'allPlanar' });
    if (R.negdef && !S.lens) {
      const F = fundamentalCycle(P);
      steps.push({ id: 'ggp12', ref: 'Ghiggini–Golla–Plamenevskaya, Thm 1.2; Laufer; Artin', trust: 'data', hyps: [H('negdef', minors.map(String).join(', '), negCert), H('minimalGood', P.w.join(', '), minimal), H('Z', F.Z.join(', '), F.antinef), H('ZE', F.ZE.join(', '), F.antinef), H('pa', F.pa, true, true), H('reduced', F.reduced, true, true)],
        concl: F.rational && F.reduced ? 'canPlanar' : 'canNotPlanar', data: F });
    }
    if (R.pob && R.pob.ok && !(R.pob.check && R.pob.check.disk)) steps.push({ id: 'gm', ref: 'Gay–Mark, Thm 1.1; Schönenberger', trust: 'data', hyps: [H('sv', R.pob.s.join(', '), R.pob.s.every(x => x >= 0)), H('DRt', R.pob.check.DRt, R.pob.check.DRt), H('RRt', R.pob.check.RRt, R.pob.check.RRt)], concl: 'planarPage' });
    if (S.J && S.J.why.includes('eo41')) steps.push({ id: 'eo41', ref: 'Etnyre–Ozbagci, Prop 3.1, Thm 4.1', trust: 'theorem', hyps: [H('tree', 'star, ' + n + ' vertices', true), H('weights', 'max ' + Math.max(...P.w), allLe2), H('bad', R.bad.map(v => 'v' + v).join(', ') || '—', true), H('g', S.g, S.g !== null)], concl: 'eoUpper' });
    if (S.can && S.can.why.includes('bo11')) steps.push({ id: 'bo11', ref: 'Bhupal–Ozbagci, arXiv 2605.21152, Thm 1.1', trust: 'theorem', hyps: [H('minimal', 'max ' + Math.max(...P.w), allLe2), H('connected', true, true), H('negdef', minors.map(String).join(', '), negCert), H('genus0', true, true)], concl: 'canInFamily' });
    if (S.ggp && S.J) { const c = S.ggp; steps.push({ id: 'ggp15', ref: 'Ghiggini–Golla–Plamenevskaya, Thm 1.5', trust: 'data', hyps: [H('stein', 'max ' + Math.max(...P.w), allLe2), H('X', 'v' + c.X + ', X² = ' + P.Q[c.X][c.X], true), H('B', c.B.map(b => 'v' + b + ': B² = ' + P.Q[b][b] + ', B·X = ' + P.Q[b][c.X]).join('; '), c.B.every(b => P.Q[b][c.X] === 1 && (P.Q[b][b] === -2 || P.Q[b][b] === -3))), H('orth', 'Bᵢ·Bⱼ = 0', c.B.every(a => c.B.every(b => a === b || P.Q[a][b] === 0))), H('ineq', P.Q[c.X][c.X] + ' > −' + c.k, P.Q[c.X][c.X] > -c.k)], concl: 'jNotPlanar' }); }
    if (R.lattice && R.lattice.status === 'none') steps.push({ id: 'etnyre', ref: 'Etnyre 2004, Thm 4.1', trust: 'search', hyps: [H('search', R.lattice.nodes + ' nodes, exhausted', true)], concl: 'filledNotPlanar' });
    if (R.lattice && R.lattice.status === 'embeds') steps.push({ id: 'embed', ref: 'Etnyre 2004, Thm 4.1', trust: 'data', hyps: [H('gram', R.lattice.gramOk, R.lattice.gramOk)], concl: 'noObstruction' });
    if (S.J && S.J.oss && S.J.oss.bad) steps.push({ id: 'oss', ref: 'Ozsváth–Stipsicz–Szabó, Thm 1.2; Ozsváth–Szabó (plumbed)', trust: 'data+search', hyps: [H('rows', S.J.oss.bad + '/' + S.J.oss.tested, true)], concl: 'rowsNotPlanar' });
    if (S.can && S.can.why.includes('milnor23')) steps.push({ id: 'milnor23', ref: 'Caubel–Némethi–Popescu-Pampu 2006', trust: 'theorem', hyps: [H('mult', P.legs.map(l => l.r.p).join(', '), true), H('h1', R.absdet, R.absdet === 1)], concl: 'canGenus1' });
    if (S.indef) { const I = inertiaExact(P.Q); steps.push({ id: 'indef', ref: 'Etnyre 2004, Thm 4.1', trust: 'data', hyps: [H('inertia', `(${I.pos}, ${I.neg}, ${I.zero})`, I.pos > 0 || I.zero > 0), H('weights', 'max ' + Math.max(...P.w), allLe2)], concl: 'jNotPlanar' }); }
    return steps;
  }
  // everything another mathematician needs to recheck the result without trusting this program
  function certificate(R, input) {
    const P = R.P, S = smith(P.Q), I = inertiaExact(P.Q), ser = x => JSON.parse(JSON.stringify(x, (k, v) => typeof v === 'bigint' ? v.toString() : v));
    const fr = f => f ? String(f.n) + '/' + String(f.d) : null;
    return ser({
      format: 'open-book-lab-certificate/1', input, orientation: 'Y = boundary of the plumbing X; adjacent vertices intersect +1',
      plumbing: { weights: P.w, edges: P.edges, legs: P.legs.map(l => ({ r: l.r.q + '/' + l.r.p, cf: l.cf })), Q: P.Q },
      det: detBig(P.Q), leadingMinors: leadingMinors(P.Q), inertia: I, smith: { d: S.d, U: S.U, V: S.V, claim: 'U·Q·V = diag(d)' }, H1: R.h1,
      fundamentalCycle: R.negdef ? fundamentalCycle(P) : null,
      dInvariants: R.dinv && R.dinv.classes ? R.dinv.classes.map(c => ({ class: c.id, K: c.K, d: fr(c.d) })) : null,
      stein: R.stein && R.stein.ok ? { count: R.stein.count, rows: R.stein.list.map(x => ({ rot: x.rot, c2: fr(x.c2), d3: fr(x.d3), d: fr(x.dY), gap: fr(x.gap), canonical: !!x.can })) } : null,
      lattice: R.lattice ? { status: R.lattice.status, nodes: R.lattice.nodes, vectors: R.lattice.vecs || null, gramOk: R.lattice.gramOk } : null,
      page: R.pob && R.pob.ok ? { holes: R.pob.holes.length, curves: R.pob.curves.map(c => ({ holes: c.set, kind: c.kind, vertex: c.v, parent: c.p })), fdtc: R.pob.fdtc, check: R.pob.check } : null,
      supportGenus: R.sg, proof: proofSteps(R)
    });
  }

  // ---------- full analysis ----------
  function analyse(e0, rs, opts) {
    opts = opts || {};
    const P = buildPlumbing(e0, rs);
    const D = detBareiss(P.Q);
    const eorb = rs.reduce((acc, r) => frac(acc.n * r.p + r.q * acc.d, acc.d * r.p), frac(e0, 1));
    const negdef = !!cholesky(P.Q.map(r => r.map(v => -v)));
    const S = smith(P.Q); const h1 = S.d.map(Math.abs).filter(x => x !== 1);
    const deg = P.adj.map(a => a.length); const bad = P.w.map((x, i) => (deg[i] > -x ? i : -1)).filter(i => i >= 0);
    const res = { P, det: D, absdet: Math.abs(D), eorb, negdef, h1, bad, deg };
    // exactness: the Smith diagonal must multiply to the exact (BigInt) determinant, and every number must stay a safe integer
    const DB = detBig(P.Q), prod = S.d.reduce((a, x) => a * BigInt(Math.round(Math.abs(x))), 1n), absDB = DB < 0n ? -DB : DB;
    if (!Number.isSafeInteger(D) || S.d.some(x => !Number.isSafeInteger(x)) || (absDB !== 0n && prod !== absDB)) { res.inexact = true; res.detExact = DB.toString(); return res; }
    if (!negdef) { res.sg = sgReport(res); return res; }
    res.dinv = dInvariants(P, opts);
    if (res.dinv) res.stein = steinStructures(P, res.dinv, opts.steinCap || 3000);
    res.lattice = latticeEmbedding(P, opts.budget || 3e6);
    res.pob = planarOpenBook(P);
    res.sg = sgReport(res);
    return res;
  }

  const api = { leadingMinors, charPoly, inertiaExact, fundamentalCycle, proofSteps, certificate, detBig, fracB, fsub, fpos, adjugate, inSurface, snapBoundary, boundaryHit, arcProblems, ggpConfig, sgReport, pageGeometry, toParam, fromParam, curvePoints, mapPoint, imageArc, presetArc, gcd, frac, fstr, fval, feq, hj, parseFrac, detBareiss, smith, buildPlumbing, dInvariants, steinStructures, latticeEmbedding, planarOpenBook, analyse };
  if (typeof module !== 'undefined' && module.exports) module.exports = api; else root.OBL = api;
})(typeof window !== 'undefined' ? window : globalThis);
