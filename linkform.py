# Linking-form orientation test: is (A_G, b_G) isomorphic to (A_Q, b_Q) or to (A_Q, -b_Q)?
from fractions import Fraction as Fr
import itertools, json, sys
from sympy import Matrix
def disc(G):
    n = len(G); Gi = Matrix(G).inv(); M = Matrix(G)
    canon = lambda v: tuple(Fr(int(x.p), int(x.q)) % 1 for x in v)
    gens = [canon(Gi[:, i]) for i in range(n)]
    A = {tuple([Fr(0)] * n)}; frontier = list(A)
    while frontier:
        nxt = []
        for a in frontier:
            for g in gens:
                c = tuple((x + y) % 1 for x, y in zip(a, g))
                if c not in A: A.add(c); nxt.append(c)
        frontier = nxt
    A = sorted(A)
    Gr = [[Fr(int(x)) for x in row] for row in G]
    def b(u, v): return sum(u[i] * Gr[i][j] * v[j] for i in range(n) for j in range(n) if Gr[i][j]) % 1
    return A, b
def order(a):
    k, c = 1, a
    while any(c): c = tuple((x + y) % 1 for x, y in zip(c, a)); k += 1
    return k
def add(a, c): return tuple((x + y) % 1 for x, y in zip(a, c))
def mul(a, m):
    r = tuple(Fr(0) for _ in a)
    for _ in range(m): r = add(r, a)
    return r
def basis(A):
    # greedy: pick elements so that generated subgroup grows to |A|
    zero = A[0] if not any(A[0]) else tuple(Fr(0) for _ in A[0])
    bas, H = [], {zero}
    while len(H) < len(A):
        best = max((a for a in A if a not in H), key=lambda a: len(span(H, a)))
        # prefer an element whose cyclic group meets H trivially
        cand = [a for a in A if a not in H and len(span(H, a)) == len(H) * order(a)]
        a = max(cand, key=order) if cand else best
        bas.append(a); H = span(H, a)
    return bas
def span(H, a):
    S = set(H); c = a
    while True:
        new = {add(h, c) for h in H}
        if new <= S: break
        S |= new; c = add(c, a)
    return S
def iso(G, Q, sign):
    A1, b1 = disc(G); A2, b2 = disc(Q)
    if len(A1) != len(A2): return False
    B = basis(A1); ords = [order(x) for x in B]
    cands = [[y for y in A2 if order(y) == o] for o in ords]
    N = len(A1)
    for imgs in itertools.product(*cands):
        ok = all((b1(B[i], B[j]) - sign * b2(imgs[i], imgs[j])) % 1 == 0 for i in range(len(B)) for j in range(i, len(B)))
        if not ok: continue
        # bijectivity: images generate A2
        H = {tuple(Fr(0) for _ in A2[0])}
        for y in imgs: H = span(H, y)
        if len(H) == N: return True
    return False
def orientation(G, Q):
    s, r = iso(G, Q, +1), iso(G, Q, -1)
    return 'same' if s and not r else 'reversed' if r and not s else 'both' if s else 'neither'
if __name__ == '__main__':
    from search import plumbing
    from lattice import lf_lattice
    Q = plumbing(-3, [(1, 2)] * 4)
    print('self test', orientation(Q, Q), orientation([[-x for x in r] for r in Q], Q))
    r = json.load(open('res_C.json')); out = []
    for f in r['found']:
        G, _, _ = lf_lattice(f['word'].split(), f['k']); f['orient'] = orientation(G, Q); out.append(f)
    from collections import Counter
    print(Counter((f['orient'], f['etnyre'], tuple(f['inertia'])) for f in out))
    r['found'] = out; json.dump(r, open('res_C.json', 'w'), indent=1)
