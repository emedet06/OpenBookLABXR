#!/usr/bin/env python3
"""Independent check of an Open Book Lab certificate (lab.html -> 'Sertifika' -> JSON).

Written separately from engine.js: it rebuilds the plumbing from the Seifert input and
rechecks every claim that is a finite computation. Theorems from the literature are not
re-proved; the script prints which hypotheses of each cited theorem hold in the data.

    pip install sympy
    python3 check_certificate.py certificate.json
"""
import json, sys, itertools
from fractions import Fraction as F
from sympy import Matrix, Rational

def hj(p, q):                        # p/q = [b1, b2, ...]^-, b_i >= 2
    out = []
    while q:
        b = -(-p // q); out.append(b); p, q = q, b * q - p
    return out

def plumbing(e0, rs):
    w, edges = [e0], []
    for r in rs:
        q, p = map(int, r.split('/'))
        prev = 0
        for b in hj(p, q):
            w.append(-b); edges.append((prev, len(w) - 1)); prev = len(w) - 1
    n = len(w); Q = [[0] * n for _ in range(n)]
    for i in range(n): Q[i][i] = w[i]
    for a, b in edges: Q[a][b] = Q[b][a] = 1
    return w, edges, Q

def frac(s):
    if s is None: return None
    a, b = s.split('/'); return F(int(a), int(b))

class Report:
    def __init__(self): self.rows = []
    def check(self, name, ok, detail=''):
        self.rows.append(ok); print(('PASS ' if ok else 'FAIL ') + name + (('  [' + detail + ']') if detail else ''))
    def note(self, text): print('     ' + text)

def descartes(c):                    # c[0..n] coefficients of a real-rooted polynomial, low degree first
    z = 0
    while z < len(c) and c[z] == 0: z += 1
    def var(a):
        v, last = 0, 0
        for x in a:
            if x == 0: continue
            if last and (x > 0) != (last > 0): v += 1
            last = x
        return v
    tail = c[z:]
    return var(tail), var([x if (i + z) % 2 == 0 else -x for i, x in enumerate(tail)]), z

def main(path):
    C = json.load(open(path)); R = Report()
    e0, rs = C['input']['e0'], C['input']['rs']
    w, edges, Q = plumbing(e0, rs); n = len(w); M = Matrix(Q)
    R.check('plumbing matrix rebuilt from the Seifert invariants', Q == C['plumbing']['Q'])
    det = M.det(); R.check('determinant', str(det) == str(C['det']), str(det))
    minors = [Matrix(Q)[:k, :k].det() for k in range(1, n + 1)]
    R.check('leading principal minors', [str(m) for m in minors] == [str(m) for m in C['leadingMinors']])
    negdef = all((m < 0) if k % 2 == 0 else (m > 0) for k, m in enumerate(minors))
    x = __import__('sympy').symbols('x'); cp = (x * __import__('sympy').eye(n) - M).det().as_poly(x).all_coeffs()[::-1]
    pos, neg, zero = descartes([int(c) for c in cp])
    I = C['inertia']; R.check('inertia from the characteristic polynomial (Descartes)', (pos, neg, zero) == (I['pos'], I['neg'], I['zero']), f'({pos}, {neg}, {zero})')
    R.check('negative definite <=> Sylvester signs', negdef == (pos == 0 and zero == 0))
    # Smith form: U Q V = diag(d) with unimodular U, V gives H1 = coker Q
    S = C['smith']; U, V = Matrix(S['U']), Matrix(S['V']); D = U * M * V
    diag_ok = all(D[i, j] == (S['d'][i] if i == j else 0) for i in range(n) for j in range(n))
    R.check('Smith certificate U·Q·V = diag(d), |det U| = |det V| = 1', diag_ok and abs(U.det()) == 1 and abs(V.det()) == 1)
    h1 = sorted(abs(d) for d in S['d'] if abs(d) != 1); R.check('H1 invariant factors', h1 == sorted(abs(x) for x in C['H1']), str(h1))
    if negdef:
        # Laufer's algorithm, rewritten here
        z = [1] * n
        while True:
            v = next((i for i in range(n) if sum(z[u] * Q[u][i] for u in range(n)) > 0), None)
            if v is None: break
            z[v] += 1
        ZE = [sum(z[u] * Q[u][v] for u in range(n)) for v in range(n)]; Z2 = sum(z[v] * ZE[v] for v in range(n)); KZ = sum(z[v] * (-2 - w[v]) for v in range(n))
        pa = 1 + F(Z2 + KZ, 2); FC = C['fundamentalCycle']
        R.check('fundamental cycle (Laufer) and p_a(Z)', z == FC['Z'] and pa == FC['pa'], f'Z = {z}, p_a = {pa}')
        Qi = M.inv()
        def key(K):                       # spin^c class: Q^{-1} K / 2 mod Z^n
            v = Qi * Matrix(K) / 2; return tuple(Rational(x) % 1 for x in v)
        # d(Y,t) = max (K^T Q^{-1} K + n)/4 over characteristic K in the class; a maximiser has |K_i| <= -Q_ii
        ranges = [range(Q[i][i], -Q[i][i] + 1, 2) for i in range(n)]
        size = 1
        for r in ranges: size *= len(r)
        best = {}
        if size <= 3_000_000:
            for K in itertools.product(*ranges):
                kv = Matrix(K); val = ((kv.T * Qi * kv)[0] + n) / 4; k = key(K)
                if k not in best or val > best[k]: best[k] = val
            if C.get('dInvariants'):
                ok = all(best[key(c['K'])] == Rational(frac(c['d']).numerator, frac(c['d']).denominator) for c in C['dInvariants']) and len(best) == len(C['dInvariants'])
                R.check('d-invariants: independent maximum over the bounded box of characteristic vectors', ok, f'{len(best)} classes')
        else:
            R.note(f'd-invariant box has {size} points; skipped (too large for this script)')
        if C.get('stein'):
            bad = 0
            for row in C['stein']['rows']:
                K = row['rot']; kv = Matrix(K); c2 = (kv.T * Qi * kv)[0]; d3 = (c2 + n - 2) / 4
                ranges_ok = all(abs(K[i]) <= -w[i] - 2 and (K[i] - w[i]) % 2 == 0 for i in range(n))
                good = ranges_ok and str(c2) == row['c2'].replace('/1', '') or (ranges_ok and Rational(frac(row['c2']).numerator, frac(row['c2']).denominator) == c2)
                good = good and Rational(frac(row['d3']).numerator, frac(row['d3']).denominator) == d3
                if best:
                    dval = best[key(K)]; gap = dval - d3 - Rational(1, 2)
                    good = good and Rational(frac(row['d']).numerator, frac(row['d']).denominator) == dval and Rational(frac(row['gap']).numerator, frac(row['gap']).denominator) == gap
                bad += not good
            R.check('Stein rows: rotation ranges, c², d₃, d(Y,t_ξ), OSS gap', bad == 0, f"{len(C['stein']['rows'])} rows checked")
    L = C.get('lattice')
    if L and L.get('vectors'):
        vecs = L['vectors']; sp = lambda a, b: sum(x * y for i, x in a for j, y in b if i == j)
        R.check('lattice embedding: Gram matrix of the vectors equals -Q', all(sp(vecs[i], vecs[j]) == -Q[i][j] for i in range(n) for j in range(n)))
    elif L and L['status'] == 'none':
        R.note('no embedding: this is the result of an exhaustive search (not a short certificate); rerun engine_cli.js to reproduce it')
    Pg = C.get('page')
    if Pg and Pg['curves']:
        H = Pg['holes']; cur = Pg['curves']; m = len(cur)
        Dm = [[1 if h in c['holes'] else 0 for c in cur] for h in range(H)]
        Rm = [[0] * m for _ in range(n)]
        for j, c in enumerate(cur):
            if c['kind'] == 'outer': Rm[c['vertex']][j] += 1
            elif c['kind'] == 'free': Rm[c['vertex']][j] -= 1
            else: Rm[c['vertex']][j] += 1; Rm[c['parent']][j] -= 1
        DRt = all(sum(Dm[h][j] * Rm[v][j] for j in range(m)) == 0 for h in range(H) for v in range(n))
        RRt = all(sum(Rm[a][j] * Rm[b][j] for j in range(m)) == -Q[a][b] for a in range(n) for b in range(n))
        R.check('planar page: D·Rᵀ = 0 and R·Rᵀ = -Q (explicit lattice isometry)', DRt and RRt)
    print('\nProof steps (theorems are cited, their hypotheses are checked against the data above):')
    for st in C.get('proof', []):
        print(f"  [{st['id']}] {st['ref']}  -> {st['concl']}  (trust: {st['trust']})")
        for h in st['hyps']: print(f"       {'.  ' if h.get('info') else ('ok ' if h['ok'] else 'NO ')} {h['key']}: {h['value']}")
    print(f"\n{sum(R.rows)}/{len(R.rows)} checks passed")
    return 0 if all(R.rows) else 1

if __name__ == '__main__':
    sys.exit(main(sys.argv[1] if len(sys.argv) > 1 else 'certificate.json'))
