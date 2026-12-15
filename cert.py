import warnings; warnings.filterwarnings('ignore')
import json, regina, snappy
from snappy import twister
from search import SLOPES, plumbing, h1_factors, cls
from target_tri import sfs_target
from homeo import homeomorphic
from lattice import lf_lattice, inertia, smith
from linkform import orientation
def tri(word, k):
    S = twister.Surface((1, k)); M = S.bundle('*'.join(word), warnings=False)
    for i, s in enumerate(SLOPES[k]): M.dehn_fill(s, i)
    T = regina.Triangulation3(M.filled_triangulation()._to_string()); T.simplify(); return T
out = {'software': {'snappy': snappy.__version__, 'regina': regina.versionString(), 'python': __import__('sys').version.split()[0]},
       'slopes': {str(k): v for k, v in SLOPES.items()},
       'slope_certificates': ['k=1: (a0 b1)^6 = boundary twist -> Euler -1 circle bundle over T^2 (Borromean (0,0,±1))',
                              'k=2: chain (a0 b1 a1)^4 = d1 d2 -> Euler -2 bundle (Borromean (0,0,±2))',
                              'k=3: star (a0 a1 a2 b1)^3 = d1 d2 d3 -> Euler -3 bundle (Borromean (0,0,±3))'],
       'examples': []}
cases = [('M(-2;2/3,2/3,2/3,2/3) = -M(-2;1/3^4)', 'D', -2, [(1, 3)] * 4, 2, 'a0 a0 a1 a1 b1 b1 b1 a0 a1 b1 b1 b1'),
         ('M(-2;1/2,2/3,2/3,2/3) = -M(-2;1/2,1/3^3)', 'E', -2, [(1, 2)] + [(1, 3)] * 3, 2, 'a0 a0 a1 a1 b1 b1 a0 a1 b1 b1 b1'),
         ('Poincare sphere Sigma(2,3,5) = M(-2;1/2,2/3,4/5)', None, -2, [(1, 2), (2, 3), (4, 5)], 1, 'a0 b1 a0 b1 a0 b1 a0 b1 a0 b1'),
         ('E6 link M(-2;1/2,2/3,2/3)', None, -2, [(1, 2), (2, 3), (2, 3)], 1, 'a0 b1 a0 b1 a0 b1 a0 b1')]
for name, key, e0, fib, k, word in cases:
    w = word.split(); T = tri(w, k)
    Tt = sfs_target(e0, fib).construct(); Tt.simplify()
    sig, _ = homeomorphic(Tt, T, 3)
    G, _, _ = lf_lattice(w, k); Q = plumbing(e0, fib)
    rec = dict(name=name, k=k, word=word, slopes=SLOPES[k], H1=str(T.homology()), twister_isosig=T.isoSig(), target=sfs_target(e0, fib).name(), target_isosig=Tt.isoSig(),
               common_isosig=sig, lattice_rank=len(G), gram=G, inertia=list(inertia(G)), smith=[abs(x) for x in smith([r[:] for r in G]) if abs(x) != 1],
               orientation_vs_target=orientation(G, Q), plumbing_of_target=Q)
    out['examples'].append(rec); print(name, '| common sig', bool(sig), '| orient', rec['orientation_vs_target'], '| inertia', rec['inertia'], '| smith', rec['smith'], flush=True)
for key in 'ABCDE':
    r = json.load(open(f'res_{key}.json'))
    out.setdefault('searches', []).append({'target': r['target'], 'family': 'positive words in a0..a_{k-1}, b1 on S_{1,k} (Labruere-Paris curves), necklaces (up to cyclic rotation)', 'bounds': r['bounds'], 'words_enumerated': r['words'], 'H1_matches': r['h1match'], 'TV_matches': r['tvmatch'],
        'found': r['found']})
json.dump(out, open('certificates.json', 'w'), indent=1, default=str)
print('saved')
