# Genus-one open book search for Seifert targets M(e0; r1..r4) over S^2
# Pipeline: enumerate positive words on S_{1,k} (Twister's Labruere-Paris curves) -> homology filter (variation map)
#   -> Twister bundle + binding filling -> Regina Seifert recognition (unoriented)
#   -> orientation from odd Kawauchi-Kojima invariants of the Lefschetz lattice vs the plumbing lattice
#   -> Etnyre planarity test on the Lefschetz filling.
import warnings; warnings.filterwarnings('ignore')
import itertools, sys, time, json
from fractions import Fraction
import regina
from snappy import twister
from lattice import lf_lattice, smith, inertia

SLOPES = {1: [(1, 0)], 2: [(1, 0), (1, 2)], 3: [(1, 0), (1, 2), (1, 0)]}  # binding fillings, certified by (ab)^6=d, chain (a0 b1 a1)^4=d1d2, star (a0a1a2b1)^3=d1d2d3

# ---------- homology of the open book via the variation map ----------
def cls(k):
    C = {'a0': (1, 0) + (0,) * (k - 1), 'b1': (0, 1) + (0,) * (k - 1)}
    for i in range(1, k):
        v = [1, 0] + [0] * (k - 1)
        for j in range(1, i + 1): v[1 + j] = 1
        C['a%d' % i] = tuple(v)
    return C
def h1_factors(word, k, C=None):
    C = C or cls(k); dim = k + 1; rows = []
    for t in range(dim):
        v = [0] * dim
        for name in reversed(word):
            c = C[name]; coef = c[t] + (c[0] * v[1] - c[1] * v[0])
            if coef: v = [x + coef * y for x, y in zip(v, c)]
        rows.append(v)
    d = smith([r[:] for r in rows]); d = d + [0] * (dim - len(d))
    return tuple(sorted(x for x in d if x != 1))

# ---------- plumbing of the target ----------
def hj(p, q):
    out = []
    while q:
        b = -(-p // q); out.append(b); p, q = q, b * q - p
    return out
def plumbing(e0, rs):
    w = [e0]; edges = []
    for (q, p) in rs:
        prev = 0
        for b in hj(p, q):
            w.append(-b); edges.append((prev, len(w) - 1)); prev = len(w) - 1
    n = len(w); Q = [[0] * n for _ in range(n)]
    for i in range(n): Q[i][i] = w[i]
    for a, b in edges: Q[a][b] = Q[b][a] = 1
    return Q

# ---------- odd p-adic Jordan invariants (discriminant form) ----------
def val(x, p):
    if x == 0: return 10 ** 9
    x = Fraction(x); v = 0; n, d = x.numerator, x.denominator
    while n % p == 0: n //= p; v += 1
    while d % p == 0: d //= p; v -= 1
    return v
def legendre(a, p):
    a %= p
    if a == 0: return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1
def jordan_odd(G, p):
    A = [[Fraction(x) for x in r] for r in G]; out = {}
    while A:
        n = len(A); best = None
        for i in range(n):
            for j in range(i, n):
                v = val(A[i][j], p)
                if best is None or v < best[0] or (v == best[0] and i == j and best[1] != best[2]): best = (v, i, j)
        v, i, j = best
        if v >= 10 ** 9: break
        if i != j:  # make a diagonal entry of minimal valuation: x_i <- x_i + x_j
            for r in range(n): A[r][i] += A[r][j]
            for c in range(n): A[i][c] += A[j][c]
            continue
        d = A[i][i]; rest = [r for r in range(n) if r != i]
        A = [[A[r][c] - A[r][i] * A[i][c] / d for c in rest] for r in rest]
        e = val(d, p); u = d / Fraction(p) ** e
        if e >= 1:
            rk, eps = out.get(e, (0, 1))
            out[e] = (rk + 1, eps * legendre(u.numerator, p) * legendre(u.denominator, p))
    return out
def primes_of(n):
    n = abs(n); ps = []; q = 2
    while q * q <= n:
        if n % q == 0:
            ps.append(q)
            while n % q == 0: n //= q
        q += 1
    if n > 1: ps.append(n)
    return ps

# ---------- Etnyre test: does -G embed in a standard Z^N ? ----------
def embeds(G, budget=2_000_000):
    n = len(G); Gp = [[-x for x in r] for r in G]
    order = [0]; seen = {0}
    while len(order) < n:
        nxt = [j for j in range(n) if j not in seen and any(Gp[i][j] for i in order)]
        j = nxt[0] if nxt else min(set(range(n)) - seen)
        order.append(j); seen.add(j)
    vecs = {}; nodes = [0]
    def parts(R, mx):
        if R == 0: yield []; return
        for a in range(min(mx, int(R ** 0.5)), 0, -1):
            for rest in parts(R - a * a, a): yield [a] + rest
    def place(k, m):
        if nodes[0] > budget: return None
        if k == n: return True
        v = order[k]; norm = Gp[v][v]; placed = order[:k]
        pv = []
        for u in placed:
            arr = [0] * m
            for c, a in vecs[u]: arr[c] = a
            suf = [0] * (m + 1)
            for j in range(m - 1, -1, -1): suf[j] = suf[j + 1] + arr[j] * arr[j]
            pv.append((arr, suf, Gp[u][v]))
        cur = [0] * m
        def rec(j, rem, partial):
            nodes[0] += 1
            if nodes[0] > budget: return None
            for t, (arr, suf, tgt) in enumerate(pv):
                need = tgt - partial[t]
                if need * need > rem * suf[j]: return False
            if j == m:
                for pp in parts(rem, 99):
                    vec = [(c, cur[c]) for c in range(m) if cur[c]] + [(m + i, a) for i, a in enumerate(pp)]
                    vecs[v] = vec
                    r = place(k + 1, m + len(pp))
                    if r: return True
                    if r is None: return None
                return False
            amax = int(rem ** 0.5)
            for a in [0] + [s * b for b in range(1, amax + 1) for s in (1, -1)]:
                cur[j] = a
                r = rec(j + 1, rem - a * a, [partial[t] + a * pv[t][0][j] for t in range(len(pv))])
                if r: return True
                if r is None: cur[j] = 0; return None
            cur[j] = 0; return False
        return rec(0, norm, [0] * len(pv))
    r = place(0, 0)
    return 'unknown' if r is None else ('embeds' if r else 'none')

# ---------- recognition ----------
def recognise(word, k):
    S = twister.Surface((1, k)); M = S.bundle('*'.join(word), warnings=False)
    for i, s in enumerate(SLOPES[k]): M.dehn_fill(s, i)
    h = str(M.homology())
    T = regina.Triangulation3(M.filled_triangulation()._to_string()); T.simplify()
    b = regina.BlockedSFS.recognise(T)
    if b is None:
        st = regina.StandardTriangulation.recognise(T)
        return h, (st.manifold() if st is not None else None)
    return h, b.manifold()
def sfs_data(m):
    if m is None or not isinstance(m, regina.SFSpace): return None
    if m.baseGenus() != 0 or not m.baseOrientable(): return ('other', m.name())
    fib = [(m.fibre(i).alpha, m.fibre(i).beta) for i in range(m.fibreCount())]
    eR = Fraction(m.obstruction()) + sum(Fraction(b, a) for a, b in fib)
    fr = tuple(sorted(Fraction(b, a) % 1 for a, b in fib))
    return ('S2', eR, fr, m.name())
def unoriented_match(data, e, fibres):
    if not data or data[0] != 'S2': return False
    _, eR, fr, _ = data
    F = tuple(sorted(Fraction(x) % 1 for x in fibres)); Fm = tuple(sorted((-Fraction(x)) % 1 for x in fibres))
    return (eR == e and fr == F) or (eR == -e and fr == Fm)

def run(target, ks=(1, 2, 3), maxlen={1: 14, 2: 11, 3: 9}, limit_recog=400, log=print):
    name, e0, rs = target
    Q = plumbing(e0, rs); Qd = smith(Q); fac = tuple(sorted(x for x in Qd if x != 1))
    e = Fraction(e0) + sum(Fraction(q, p) for q, p in rs); fibres = [Fraction(q, p) for q, p in rs]
    ps = [p for p in primes_of(abs(int(round(float(__import__('numpy').linalg.det(__import__('numpy').array(Q, float))))))) if p != 2]
    JT = {p: jordan_odd(Q, p) for p in ps}; JTm = {p: jordan_odd([[-x for x in r] for r in Q], p) for p in ps}
    log(f'== target {name}: H1 factors {fac}, e = {e}, odd primes {ps}')
    found = []; nrec = 0; t0 = time.time()
    for k in ks:
        C = cls(k); letters = ['a%d' % i for i in range(k)] + ['b1']
        for L in range(k + 2, maxlen[k] + 1):
            for w in itertools.product(range(len(letters)), repeat=L):
                if 'b1' not in [letters[i] for i in w] or min(w) != 0: continue
                if w != min(w[i:] + w[:i] for i in range(L)): continue  # necklace representative
                word = [letters[i] for i in w]
                if h1_factors(word, k, C) != fac: continue
                G, Kb, B = lf_lattice(word, k)
                spans = all(x == 1 for x in smith([r[:] for r in B])) and len(smith([r[:] for r in B])) == len(B)
                if not spans or not G: continue
                nrec += 1
                if nrec > limit_recog: break
                h, m = recognise(word, k); data = sfs_data(m)
                if not unoriented_match(data, e, fibres): continue
                # orientation via odd Jordan invariants of the Lefschetz lattice
                JG = {p: jordan_odd(G, p) for p in ps}
                same, rev = all(JG[p] == JT[p] for p in ps), all(JG[p] == JTm[p] for p in ps)
                orient = 'same' if same and not rev else 'reversed' if rev and not same else 'undetermined'
                ine = inertia(G)
                et = 'indefinite_or_degenerate' if (ine[0] or ine[2]) else embeds(G)
                rec = dict(target=name, k=k, word=' '.join(word), regina=data[3], h1=h, orient=orient, inertia=ine, etnyre=et, b2=len(G))
                found.append(rec); log('  FOUND', json.dumps(rec))
            log(f'  k={k} L={L} done, recognitions so far {nrec}, {time.time() - t0:.0f}s')
    return found

if __name__ == '__main__':
    targets = {
        'M(-3;2/3^4)': (-3, [(2, 3)] * 4),
        'M(-3;1/2,2/3^3)': (-3, [(1, 2)] + [(2, 3)] * 3),
        'M(-2;1/3^4)': (-2, [(1, 3)] * 4),
        'M(-2;1/2,1/3^3)': (-2, [(1, 2)] + [(1, 3)] * 3),
        'M(-3;1/2^4)': (-3, [(1, 2)] * 4),
    }
    sel = sys.argv[1:] or list(targets)
    allf = []
    for nm in sel:
        e0, rs = targets[nm]
        allf += run((nm, e0, rs))
    json.dump(allf, open('found.json', 'w'), indent=1, default=str)
