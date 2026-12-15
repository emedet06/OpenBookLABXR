import warnings; warnings.filterwarnings('ignore')
import itertools, sys, time, json
from fractions import Fraction
import regina
from snappy import twister
from search import cls, h1_factors, plumbing, jordan_odd, primes_of, embeds, sfs_data, unoriented_match, SLOPES
from lattice import lf_lattice, smith, inertia
from target_tri import sfs_target
from homeo import homeomorphic
from linkform import orientation
import itertools as _it
from fractions import Fraction as _F
DT = json.load(open('dtargets.json'))
def dmax_bound(G):
    from sympy import Matrix
    n = len(G); Gi = Matrix(G).inv(); best = None
    par = [G[i][i] % 2 for i in range(n)]
    rng = [(-1, 1) if p else (0,) for p in par] if n > 8 else [(-1, 1, -3, 3) if p else (0, -2, 2) for p in par]
    for c in _it.product(*rng):
        v = Matrix(c); q = (v.T * Gi * v)[0]; val = (q + n) / 4
        if best is None or val > best: best = val
    return _F(int(best.p), int(best.q))
TV_R = [5, 7]
def tvv(T): return tuple(round(T.turaevViroApprox(r, 1), 5) for r in TV_R)
def tri_of(word, k):
    S = twister.Surface((1, k)); M = S.bundle('*'.join(word), warnings=False)
    for i, s in enumerate(SLOPES[k]): M.dehn_fill(s, i)
    T = regina.Triangulation3(M.filled_triangulation()._to_string()); T.simplify(); return T
def run(name, e0, rs, maxlen, out, key=None):
    Q = plumbing(e0, rs); fac = tuple(sorted(x for x in smith(Q) if x != 1))
    import numpy as np
    det = int(round(abs(np.linalg.det(np.array(Q, float)))))
    ps = [p for p in primes_of(det) if p != 2]
    JT = {p: jordan_odd(Q, p) for p in ps}; JTm = {p: jordan_odd([[-x for x in r] for r in Q], p) for p in ps}
    Tt = sfs_target(e0, [(q, p) for (q, p) in rs]).construct(); Tt.simplify(); tvT = tvv(Tt)
    rec = dict(target=name, e0=e0, fibres=['%d/%d' % (q, p) for q, p in rs], h1=list(fac), tv=list(tvT), bounds={}, words=0, h1match=0, tvmatch=0, found=[])
    t0 = time.time()
    for k, Lmax in maxlen.items():
        C = cls(k); letters = ['a%d' % i for i in range(k)] + ['b1']; rec['bounds'][k] = Lmax
        for L in range(k + 2, Lmax + 1):
            for w in itertools.product(range(len(letters)), repeat=L):
                if len(letters) - 1 not in w or min(w) != 0: continue
                if w != min(w[i:] + w[:i] for i in range(L)): continue
                rec['words'] += 1
                word = [letters[i] for i in w]
                if h1_factors(word, k, C) != fac: continue
                rec['h1match'] += 1
                T = tri_of(word, k)
                if tvv(T) != tvT: continue
                rec['tvmatch'] += 1
                G, _, B = lf_lattice(word, k)
                JG = {p: jordan_odd(G, p) for p in ps} if G else {}
                same = G and all(JG[p] == JT[p] for p in ps); rev = G and all(JG[p] == JTm[p] for p in ps)
                ine = inertia(G) if G else (0, 0, 0)
                et = 'indefinite_or_degenerate' if (ine[0] or ine[2]) else embeds(G)
                ori = orientation(G, Q) if G else 'undetermined'
                dcons = None
                if G and key in DT and not ine[0] and not ine[2] and ori in ('same', 'reversed'):
                    ds = [_F(a, b) for a, b in DT[key]]; ds = ds if ori == 'same' else [-x for x in ds]
                    dcons = bool(dmax_bound(G) <= max(ds))
                # certify only if neither the linking form nor the d-invariant inequality rules out ±target
                sig = homeomorphic(Tt, T, 3)[0] if ori in ('same', 'reversed') and dcons is not False else None
                f = dict(k=k, word=' '.join(word), certified=bool(sig), orient=ori, inertia=list(ine), etnyre=et, d_consistent=dcons)
                rec['found'].append(f); print('   TV MATCH', name, json.dumps(f), flush=True)
            print(f'  {name} k={k} L={L} words={rec["words"]} h1={rec["h1match"]} tv={rec["tvmatch"]} {time.time()-t0:.0f}s', flush=True)
    out.append(rec); pass
if __name__ == '__main__':
    T = [('M(-2;1/2,2/3,2/3) [E6, kontrol]', -2, [(1, 2), (2, 3), (2, 3)], {1: 10}),
         ('M(-3;2/3,2/3,2/3,2/3)', -3, [(2, 3)] * 4, {2: 13, 3: 11}),
         ('M(-3;1/2,2/3,2/3,2/3)', -3, [(1, 2)] + [(2, 3)] * 3, {2: 13, 3: 11}),
         ('M(-3;1/2,1/2,1/2,1/2)', -3, [(1, 2)] * 4, {2: 13, 3: 11}),
         ('M(-2;1/3,1/3,1/3,1/3)', -2, [(1, 3)] * 4, {2: 13, 3: 11}),
         ('M(-2;1/2,1/3,1/3,1/3)', -2, [(1, 2)] + [(1, 3)] * 3, {2: 13, 3: 11})]
    out = []
    for name, e0, rs, ml in T: run(name, e0, rs, ml, out)
    print('DONE', flush=True)
