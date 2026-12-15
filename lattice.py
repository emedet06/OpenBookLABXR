# Lefschetz fibration lattice for genus-one pages S_{1,k} with Twister's Labruere-Paris curves a0..a_{k-1}, b1
from fractions import Fraction
import itertools

def classes(k):
    # H1(S_{1,k}) basis: a0, b1, d1..d_{k-1}; a_i = a0 + d1 + ... + d_i
    dim = 2 + (k - 1)
    C = {}
    v = [0] * dim; v[0] = 1; C['a0'] = v
    for i in range(1, k):
        v = [0] * dim; v[0] = 1
        for j in range(1, i + 1): v[1 + j] = 1
        C['a%d' % i] = v
    v = [0] * dim; v[1] = 1; C['b1'] = v
    return C, dim

def inter(u, v):  # algebraic intersection: only a0 . b1 = 1 contributes
    return u[0] * v[1] - u[1] * v[0]

def smith(A):
    import copy
    A = [row[:] for row in A]; n = len(A); m = len(A[0]) if n else 0
    d = []
    for t in range(min(n, m)):
        while True:
            piv = None
            for i in range(t, n):
                for j in range(t, m):
                    if A[i][j] != 0 and (piv is None or abs(A[i][j]) < abs(A[piv[0]][piv[1]])): piv = (i, j)
            if piv is None: return d + [0] * (min(n, m) - t)
            i, j = piv; A[t], A[i] = A[i], A[t]
            for r in A: r[t], r[j] = r[j], r[t]
            p = A[t][t]; clean = True
            for i in range(t + 1, n):
                q = A[i][t] // p
                if q: A[i] = [a - q * b for a, b in zip(A[i], A[t])]
                if A[i][t]: clean = False
            for j in range(t + 1, m):
                q = A[t][j] // p
                if q:
                    for r in A: r[j] -= q * r[t]
                if A[t][j]: clean = False
            if not clean: continue
            bad = None
            for i in range(t + 1, n):
                for j in range(t + 1, m):
                    if A[i][j] % p: bad = i; break
                if bad: break
            if bad is None: break
            A[t] = [a + b for a, b in zip(A[t], A[bad])]
        d.append(abs(A[t][t]))
    return d

def kernel_basis(B):
    # integer kernel of B (rows = homology coords, cols = cycles) via column Hermite elimination
    n, m = len(B), len(B[0])
    A = [row[:] for row in B]; U = [[int(i == j) for j in range(m)] for i in range(m)]  # A*U column ops
    r = 0
    for i in range(n):
        while True:
            nz = [j for j in range(r, m) if A[i][j] != 0]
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

def lf_lattice(word, k, sign=+1):
    C, dim = classes(k)
    cyc = [C[w] for w in word]
    m = len(cyc)
    B = [[cyc[j][i] for j in range(m)] for i in range(dim)]
    K = kernel_basis(B)
    def Q(x, y):
        s = -sum(a * b for a, b in zip(x, y))
        for i in range(m):
            for j in range(i + 1, m):
                if x[i] and y[j]: s += sign * x[i] * y[j] * inter(cyc[i], cyc[j])
        return s
    G = [[Q(x, y) for y in K] for x in K]
    rk_im = dim - sum(1 for _ in [])  # placeholder
    return G, K, B

def inertia(G):
    import numpy as np
    if not G: return (0, 0, 0)
    ev = np.linalg.eigvalsh(np.array(G, dtype=float))
    return (int((ev > 1e-9).sum()), int((ev < -1e-9).sum()), int((abs(ev) <= 1e-9).sum()))

if __name__ == '__main__':
    import numpy as np
    for sign in (+1, -1):
        for kk in (4, 5, 6):
            w = ['a0', 'b1'] * kk
            G, K, B = lf_lattice(w, 1, sign)
            det = round(np.linalg.det(np.array(G, float))) if G else 1
            print('sign', sign, '(ab)^%d' % kk, 'rank', len(G), 'inertia(+,-,0)', inertia(G), 'det', det, 'SNF', [d for d in smith(G) if d != 1])
