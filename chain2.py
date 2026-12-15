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
S = twister.Surface((1, 2)); w = '*'.join(['a0', 'b1', 'a1'] * 4)
for slopes in [((1, 1), (1, 1)), ((1, 2), (1, 0)), ((1, 0), (1, 2)), ((1, 3), (1, -1)), ((1, 0), (1, 0)), ((1, 2), (1, 2))]:
    M = S.bundle(w, warnings=False)
    for i, s in enumerate(slopes): M.dehn_fill(s, i)
    T = reg(M)
    hits = [k for k, C in cands.items() if str(C.homology()) == str(T.homology()) and tvv(C) == tvv(T)]
    cert = [k for k in hits if homeomorphic(cands[k], T, 2)[0]]
    print(slopes, T.homology(), 'TV-hits', hits, 'certified', cert, flush=True)
