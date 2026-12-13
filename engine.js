// Open Book Lab — computation core (v0)
// Seifert M(e0; r1..rk) over S^2  ->  star plumbing  ->  H1, d-invariants,
// Stein structures (Legendrian realizations), d3, planarity obstructions
// (Ozsvath–Stipsicz–Szabo tower test, Etnyre lattice test), Gay–Mark-type
// planar open book with FDTC of the resulting multitwist.
(function (root) {
  'use strict';

  // ---------- small number helpers ----------
  function gcd(a, b) { a = Math.abs(a); b = Math.abs(b); while (b) { const t = a % b; a = b; b = t; } return a; }
  function frac(n, d) { if (d < 0) { n = -n; d = -d; } const g = gcd(n, d) || 1; return { n: n / g, d: d / g }; }
  function fstr(f) { return f.d === 1 ? String(f.n) : f.n + '/' + f.d; }
  function fval(f) { return f.n / f.d; }
  function fsub(a, b) { return frac(a.n * b.d - b.n * a.d, a.d * b.d); }
  function feq(a, b) { return a.n === b.n && a.d === b.d; }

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
    const classOf = (K) => { // K characteristic -> class coordinates
      const y = K.map((k, i) => (k - K0[i]) / 2); const z = matvec(S.U, y);
      return z.map((v, i) => S.d[i] === 1 ? 0 : (((v % S.d[i]) + S.d[i]) % S.d[i])).join(',');
    };
    const Kq = (K) => { const x = solveSPD(R, K); return Math.round(-dot(K, x) * D); }; // K^T Q^{-1} K * D (exact int)
    // Fincke–Pohst CVP: minimise (x-c)^T G (x-c)
    function cvp(c) {
      let best = null, bestv = Infinity;
      const x0 = c.map(Math.round); { const dv = x0.map((v, i) => v - c[i]); const t = matvec(G, dv); bestv = dot(dv, t) + 1e-7; best = x0.slice(); }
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
      const num = Kq(Kp); return { K: Kp, d: frac(num + n * D, 4 * D) };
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
      const num = dinv.Kq(c); const D = dinv.D;
      const c2 = frac(num, D);
      const d3 = frac(num + (n - 2) * D, 4 * D);           // d3 = (c^2 - 3sigma - 2chi)/4, sigma=-n, chi=n+1
      const lhs = frac(num + n * D, 4 * D);                // d3 + 1/2 = (c^2+n)/4
      const cls = dinv.classOf(c); const dc = dinv.dOfK(c);
      const gap = fsub(dc.d, lhs);                          // >= 0 ; >0  => not planar (OSS)
      out.push({ rot: c, c2, d3, cls, dY: dc.d, gap });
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
    return { status: 'embeds', vecs, N, nodes };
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
      check = { b2: ker.length, invLF: sf, invPl: sq, same: ker.length === n && JSON.stringify(sf) === JSON.stringify(sq) };
    } else check = { b2: m, same: m === n };
    // FDTC of the multitwist at each boundary component = # twists along curves parallel to it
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
    tol = tol || 0.01; const out = [], f = z => mapPoint(G, z, k);
    const seg = (a, b, fa, fb, d) => { if (d > 13 || Math.hypot(fa[0] - fb[0], fa[1] - fb[1]) < tol) { out.push(fa); return; } const m = [(a[0] + b[0]) / 2, (a[1] + b[1]) / 2], fm = f(m); seg(a, m, fa, fm, d + 1); seg(m, b, fm, fb, d + 1); };
    for (let i = 0; i < pts.length - 1; i++) seg(pts[i], pts[i + 1], f(pts[i]), f(pts[i + 1]), 0);
    out.push(f(pts[pts.length - 1])); return out;
  }
  function presetArc(G, which) {
    const H = G.H;
    if (which === 'B' && H >= 2) { const a = G.hx(0), b = G.hx(H - 1), r = G.rh; return [[a, -r], [a, -0.62], [b, -0.62], [b, -r]]; }
    const a = H ? G.hx(0) : 0; return [[a, -Math.sqrt(1 - a * a)], [a, H ? -G.rh : 0.9]];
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
    if (!negdef) return res;
    res.dinv = dInvariants(P, opts);
    if (res.dinv) res.stein = steinStructures(P, res.dinv, opts.steinCap || 3000);
    res.lattice = latticeEmbedding(P, opts.budget || 3e6);
    res.pob = planarOpenBook(P);
    return res;
  }

  const api = { pageGeometry, toParam, fromParam, curvePoints, mapPoint, imageArc, presetArc, gcd, frac, fstr, fval, feq, hj, parseFrac, detBareiss, smith, buildPlumbing, dInvariants, steinStructures, latticeEmbedding, planarOpenBook, analyse };
  if (typeof module !== 'undefined' && module.exports) module.exports = api; else root.OBL = api;
})(typeof window !== 'undefined' ? window : globalThis);
