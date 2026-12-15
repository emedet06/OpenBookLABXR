import warnings; warnings.filterwarnings('ignore')
import regina, snappy
from snappy import twister
from homeo import homeomorphic
def tvv(T): return tuple(round(T.turaevViroApprox(r, 1), 5) for r in (3, 4, 5, 6))
def reg(M):
    T = regina.Triangulation3(M.filled_triangulation()._to_string()); T.simplify(); return T
cands = {}
for n in (-3, -2, -1, 0, 1, 2, 3):
    B = snappy.Manifold('L6a4'); B.dehn_fill([(0, 1), (0, 1), (n, 1)]); cands['bundle e=%d' % n] = reg(B)
tests = [(1, '*'.join(['a0', 'b1'] * 6), [((1, 0),)], 'k=1: (ab)^6 = d  -> Euler -1 bundle'),
         (3, '*'.join(['a0', 'a1', 'a2', 'b1'] * 3), [((1, 0), (1, 2), (1, 0))], 'k=3 star: (a0 a1 a2 b)^3 = d1 d2 d3 -> Euler -3 bundle')]
for k, w, sl, name in tests:
    S = twister.Surface((1, k))
    for slopes in sl:
        M = S.bundle(w, warnings=False)
        for i, s in enumerate(slopes): M.dehn_fill(s, i)
        T = reg(M)
        hits = [c for c, C in cands.items() if str(C.homology()) == str(T.homology()) and tvv(C) == tvv(T)]
        cert = [c for c in hits if homeomorphic(cands[c], T, 2)[0]]
        print(name, slopes, T.homology(), 'certified', cert, flush=True)
