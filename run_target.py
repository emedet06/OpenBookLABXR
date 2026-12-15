import warnings; warnings.filterwarnings('ignore')
import sys, json
from search2 import run
T = {'E6': ('M(-2;1/2,2/3,2/3) [E6]', -2, [(1, 2), (2, 3), (2, 3)]), 'A': ('M(-3;2/3,2/3,2/3,2/3)', -3, [(2, 3)] * 4),
     'B': ('M(-3;1/2,2/3,2/3,2/3)', -3, [(1, 2)] + [(2, 3)] * 3),
     'C': ('M(-3;1/2,1/2,1/2,1/2)', -3, [(1, 2)] * 4),
     'D': ('M(-2;1/3,1/3,1/3,1/3)', -2, [(1, 3)] * 4),
     'E': ('M(-2;1/2,1/3,1/3,1/3)', -2, [(1, 2)] + [(1, 3)] * 3)}
key = sys.argv[1]; name, e0, rs = T[key]
import search2
if key == 'D': search2.TV_R[:] = [4, 6]   # TV at r = 5, 7 vanishes for this target
out = []; run(name, e0, rs, {2: 12, 3: 10}, out, key=key)
json.dump(out[0], open(f'res_{key}.json', 'w'), indent=1)
print('SAVED', key, flush=True)
