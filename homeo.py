import warnings; warnings.filterwarnings('ignore')
import regina, time, sys
from snappy import twister
from search import SLOPES
from target_tri import sfs_target
def cand_tri(word, k):
    S = twister.Surface((1, k)); M = S.bundle('*'.join(word), warnings=False)
    for i, s in enumerate(SLOPES[k]): M.dehn_fill(s, i)
    T = regina.Triangulation3(M.filled_triangulation()._to_string()); T.simplify(); return T
def sig_cloud(T, height, cap=400000):
    sigs = set([T.isoSig()])
    def act(sig, tri):
        sigs.add(sig); return len(sigs) >= cap
    T.retriangulate(height, 2, act)
    return sigs
def homeomorphic(T1, T2, height=2):
    A = sig_cloud(T1, height); 
    hit = [None]
    def act(sig, tri):
        if sig in A: hit[0] = sig; return True
        return False
    if T2.isoSig() in A: return T2.isoSig(), len(A)
    T2.retriangulate(height, 2, act)
    return hit[0], len(A)
if __name__ == '__main__':
    t0 = time.time()
    Tt = sfs_target(-3, [(2, 3)] * 4).construct(); Tt.simplify(); print('target size', Tt.size())
    for word in [['a0'] * 3 + ['a1'] * 3 + ['b1'] * 3, 'a0 a0 a0 a1 a1 b1 b1 b1 a1'.split()]:
        Tc = cand_tri(word, 2)
        for h in (1, 2, 3):
            sig, n = homeomorphic(Tt, Tc, h)
            print(' '.join(word), 'height', h, 'cloud', n, '->', 'HOMEOMORPHIC ' + sig if sig else 'no common signature', f'{time.time()-t0:.0f}s')
            if sig: break
