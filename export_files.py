import warnings; warnings.filterwarnings('ignore')
import json, regina
from snappy import twister
from verify_example import SLOPES, target_tri, same
cases = {'D': ('M(-2;2/3,2/3,2/3,2/3) = -M(-2;1/3^4)', 2, 'a0 a0 a1 a1 b1 b1 b1 a0 a1 b1 b1 b1', -2, [(1, 3)] * 4),
         'E': ('M(-2;1/2,2/3,2/3,2/3) = -M(-2;1/2,1/3^3)', 2, 'a0 a0 a1 a1 b1 b1 a0 a1 b1 b1 b1', -2, [(1, 2)] + [(1, 3)] * 3),
         'E8': ('Poincare sphere M(-2;1/2,2/3,4/5)', 1, 'a0 b1 a0 b1 a0 b1 a0 b1 a0 b1', -2, [(1, 2), (2, 3), (4, 5)]),
         'E6': ('E6 link M(-2;1/2,2/3,2/3)', 1, 'a0 b1 a0 b1 a0 b1 a0 b1', -2, [(1, 2), (2, 3), (2, 3)])}
for key, (name, k, word, e0, rs) in cases.items():
    M = twister.Surface((1, k)).bundle('*'.join(word.split()), warnings=False)
    for i, s in enumerate(SLOPES[k]): M.dehn_fill(s, i)
    txt = M.filled_triangulation()._to_string(); open(f'{key}.tri', 'w').write(txt)
    T = regina.Triangulation3.fromSnapPea(txt); T.simplify(); Tt, tname = target_tri(e0, rs); sig = same(Tt, T, 3)
    open(f'{key}_regina.txt', 'w').write(f"# {name}\n# open book: page S_1,{k}, word: {word}, binding slopes {SLOPES[k]}\n# Regina {regina.versionString()}: T = Triangulation3.fromSnapPea(open('{key}.tri').read()); T.simplify()\nopen_book_isosig {T.isoSig()}\ntarget {tname}\ntarget_isosig {Tt.isoSig()}\ncommon_isosig {sig}\n")
    print(key, bool(sig))
words = {}
for key in 'DE':
    r = json.load(open(f'/home/claude/g1/res_{key}.json')); words[key] = [f['word'] for f in r['found'] if f['certified']]
r = json.load(open('/home/claude/g1/res_C.json')) if False else None
for key, lst in words.items():
    open(f'words_{key}.txt', 'w').write(f"# {cases[key][0]}\n# page S_1,2; positive Dehn twists along Labruere-Paris curves a0, a1, b1; applied left to right; up to cyclic rotation\n# all {len(lst)} words of length {len(lst[0].split())} certified by Regina (common isomorphism signature), orientation from the linking form\n" + '\n'.join(lst) + '\n')
print({k: len(v) for k, v in words.items()})
