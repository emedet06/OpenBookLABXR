#!/usr/bin/env python3
"""Independent verification of a genus-one open book result from Open Book Lab.

    pip install snappy regina sympy
    python3 verify_example.py                      # the M(-2;(2/3)^4) example of example.html
    python3 verify_example.py --word "a0 b1 a0 b1 a0 b1 a0 b1 a0 b1" --k 1 --target="-2;1/2,2/3,4/5"

Steps (each prints PASS/FAIL):
  1. binding slopes: the chain/star relation word must give the circle bundle it should
  2. manifold: Twister builds the open book manifold; Regina finds a common isomorphism
     signature with Regina's own construction of the target Seifert space (unoriented)
  3. Lefschetz lattice from the word: integer kernel, Gram matrix, Smith form, exact inertia
  4. orientation: linking form of the lattice vs + and - the target plumbing's
  5. d3 with c1 = 0 (straight curves on a flat torus have rotation number 0)
Only standard tools are used; nothing from Open Book Lab is imported.
"""
import argparse, itertools, sys
from fractions import Fraction as Fr
import regina, snappy
from snappy import twister
from sympy import Matrix, symbols, eye
from sympy.matrices.normalforms import smith_normal_form

SLOPES = {1: [(1, 0)], 2: [(1, 0), (1, 2)], 3: [(1, 0), (1, 2), (1, 0)]}
RELATION = {1: ('a0 b1 ' * 6, 1), 2: ('a0 b1 a1 ' * 4, 2), 3: ('a0 a1 a2 b1 ' * 3, 3)}   # = product of boundary twists -> Euler -k bundle

def filled(word, k):
    M = twister.Surface((1, k)).bundle('*'.join(word.split()), warnings=False)
    for i, s in enumerate(SLOPES[k]): M.dehn_fill(s, i)
    T = regina.Triangulation3(M.filled_triangulation()._to_string()); T.simplify(); return T, M

def same(T1, T2, height=3):
    A = set([T1.isoSig()])
    T1.retriangulate(height, 2, lambda sig, tri: (A.add(sig), len(A) > 300000)[1])
    if T2.isoSig() in A: return T2.isoSig()
    hit = [None]
    T2.retriangulate(height, 2, lambda sig, tri: (hit.__setitem__(0, sig) or True) if sig in A else False)
    return hit[0]

def hj(p, q):
    out = []
    while q: b = -(-p // q); out.append(b); p, q = q, b * q - p
    return out

def plumbing(e0, rs):
    w, ed = [e0], []
    for (q, p) in rs:
        prev = 0
        for b in hj(p, q): w.append(-b); ed.append((prev, len(w) - 1)); prev = len(w) - 1
    Q = [[0] * len(w) for _ in w]
    for i, x in enumerate(w): Q[i][i] = x
    for a, b in ed: Q[a][b] = Q[b][a] = 1
    return Q

def target_tri(e0, rs):
    s = regina.SFSpace()
    for (q, p) in rs: s.insertFibre(p, q)
    s.insertFibre(1, e0); T = s.construct(); T.simplify(); return T, s.name()

def kernel_basis(B):
    n, m = len(B), len(B[0]); A = [r[:] for r in B]; U = [[int(i == j) for j in range(m)] for i in range(m)]; r = 0
    for i in range(n):
        while True:
            nz = [j for j in range(r, m) if A[i][j]]
            if not nz: break
            j0 = min(nz, key=lambda j: abs(A[i][j]))
            for row in A: row[r], row[j0] = row[j0], row[r]
            for row in U: row[r], row[j0] = row[j0], row[r]
            done = True
            for j in range(r + 1, m):
                q = A[i][j] // A[i][r]
                if q:
                    for row in A: row[j] -= q * row[r]
                    for row in U: row[j] -= q * row[r]
                if A[i][j]: done = False
            if done: r += 1; break
    return [[U[i][j] for i in range(m)] for j in range(r, m)]

def classes(k):                       # H1(S_{1,k}) basis a0, b1, d1..d_{k-1}; a_i = a0 + d1 + ... + d_i
    C = {'a0': [1, 0] + [0] * (k - 1), 'b1': [0, 1] + [0] * (k - 1)}
    for i in range(1, k): C['a%d' % i] = [1, 0] + [1] * i + [0] * (k - 1 - i)
    return C

def lattice(word, k):
    C = classes(k); cyc = [C[x] for x in word.split()]; m = len(cyc)
    B = [[c[i] for c in cyc] for i in range(len(cyc[0]))]; K = kernel_basis(B)
    ip = lambda u, v: u[0] * v[1] - u[1] * v[0]
    form = lambda x, y: -sum(a * b for a, b in zip(x, y)) + sum(x[i] * y[j] * ip(cyc[i], cyc[j]) for i in range(m) for j in range(i + 1, m))
    return [[form(x, y) for y in K] for x in K], K

def inertia(G):
    x = symbols('x'); c = [int(v) for v in (x * eye(len(G)) - Matrix(G)).det().as_poly(x).all_coeffs()[::-1]]
    z = 0
    while c[z] == 0: z += 1
    var = lambda a: sum(1 for i in range(1, len(a)) if a[i] and a[i - 1] and (a[i] > 0) != (a[i - 1] > 0))
    nz = [v for v in c[z:] if v]; alt = [v * (-1) ** i for i, v in enumerate(c[z:])]; nz2 = [v for v in alt if v]
    return var(nz), var(nz2), z

def disc(G):                          # discriminant group A = Z^n / G Z^n with b(u, v) = u^T G v mod 1 on the dual lattice
    n = len(G); Gi = Matrix(G).inv(); can = lambda v: tuple(Fr(int(t.p), int(t.q)) % 1 for t in v)
    gens = [can(Gi[:, i]) for i in range(n)]; A = {tuple([Fr(0)] * n)}; fr = list(A)
    while fr:
        nxt = []
        for a in fr:
            for g in gens:
                c = tuple((p + q) % 1 for p, q in zip(a, g))
                if c not in A: A.add(c); nxt.append(c)
        fr = nxt
    b = lambda u, v: sum(u[i] * G[i][j] * v[j] for i in range(n) for j in range(n) if G[i][j]) % 1
    return sorted(A), b

def order(a):
    k, c = 1, a
    while any(c): c = tuple((p + q) % 1 for p, q in zip(c, a)); k += 1
    return k

def span(H, a):
    S, c = set(H), a
    while True:
        new = {tuple((p + q) % 1 for p, q in zip(h, c)) for h in H}
        if new <= S: return S
        S |= new; c = tuple((p + q) % 1 for p, q in zip(c, a))

def iso(G1, G2, sign):
    A1, b1 = disc(G1); A2, b2 = disc(G2)
    if len(A1) != len(A2): return False
    zero = tuple(Fr(0) for _ in A1[0]); H, B = {zero}, []
    while len(H) < len(A1):
        a = max((x for x in A1 if x not in H and len(span(H, x)) == len(H) * order(x)), key=order); B.append(a); H = span(H, a)
    cands = [[y for y in A2 if order(y) == order(x)] for x in B]; z2 = tuple(Fr(0) for _ in A2[0])
    for im in itertools.product(*cands):
        if all((b1(B[i], B[j]) - sign * b2(im[i], im[j])) % 1 == 0 for i in range(len(B)) for j in range(i, len(B))):
            H2 = {z2}
            for y in im: H2 = span(H2, y)
            if len(H2) == len(A2): return True
    return False

def main():
    ap = argparse.ArgumentParser(); ap.add_argument('--word', default='a0 a0 a1 a1 b1 b1 b1 a0 a1 b1 b1 b1'); ap.add_argument('--k', type=int, default=2)
    ap.add_argument('--target', default='-2;1/3,1/3,1/3,1/3', help='Seifert invariants of the target (unoriented check); orientation is decided in step 4')
    a = ap.parse_args(); ok = []
    def check(name, cond, detail=''): ok.append(bool(cond)); print(('PASS ' if cond else 'FAIL ') + name + ('  [' + str(detail) + ']' if detail else ''))
    print(f'SnapPy {snappy.__version__}, Regina {regina.versionString()}\n')
    e0s, rss = a.target.split(';'); e0 = int(e0s); rs = [tuple(map(int, r.split('/'))) for r in rss.split(',') if r]
    # 1. slopes
    rel, d = RELATION[a.k]; T, _ = filled(rel, a.k)
    B = snappy.Manifold('L6a4'); B.dehn_fill([(0, 1), (0, 1), (-d, 1)]); TB = regina.Triangulation3(B.filled_triangulation()._to_string()); TB.simplify()
    check(f'binding slopes {SLOPES[a.k]}: relation word gives the Euler -{d} circle bundle over T^2 (Borromean surgery)', same(TB, T, 2))
    # 2. manifold
    T, M = filled(a.word, a.k); Tt, name = target_tri(e0, rs); sig = same(Tt, T, 3)
    check(f'|open book manifold| = |{name}|  (common isomorphism signature)', sig, sig)
    print(f'     H1 = {T.homology()}; Twister triangulation isoSig {T.isoSig()}; target isoSig {Tt.isoSig()}')
    # 3. lattice
    G, K = lattice(a.word, a.k); I = inertia(G); snf = smith_normal_form(Matrix(G)); fac = sorted(abs(snf[i, i]) for i in range(len(G)) if abs(snf[i, i]) != 1)
    check('Lefschetz lattice is symmetric', all(G[i][j] == G[j][i] for i in range(len(G)) for j in range(len(G))))
    print(f'     rank {len(G)}, inertia (b+, b-, b0) = {I}, Smith factors {fac}')
    Hm = T.homology(); facs = sorted(int(str(Hm.invariantFactor(i))) for i in range(Hm.countInvariantFactors()))
    check('H1 of the lattice boundary = H1 of the manifold (Regina)', Hm.rank() == 0 and facs == [int(f) for f in fac], f'{fac} vs {facs}')
    # 4. orientation
    Q = plumbing(e0, rs); plus, minus = iso(G, Q, +1), iso(G, Q, -1)
    ori = 'same' if plus and not minus else 'reversed' if minus and not plus else 'undecided'
    check('orientation decided by the linking form', ori != 'undecided', f'{ori} relative to M({a.target})')
    # 5. d3 and planarity
    sigma, chi = I[0] - I[1], 1 + len(G); d3 = Fr(-3 * sigma - 2 * chi, 4)
    print(f'     d3(xi_w) = (c1^2 - 3 sigma - 2 chi)/4 with c1 = 0: (0 - 3*({sigma}) - 2*{chi})/4 = {d3}')
    print(f"     planarity: {'b2+ > 0, so xi_w is not planar (Etnyre)' if I[0] > 0 else 'filling negative definite: no Etnyre obstruction from this filling'}")
    print(f'\n{sum(ok)}/{len(ok)} checks passed')
    return 0 if all(ok) else 1

if __name__ == '__main__':
    sys.exit(main())
