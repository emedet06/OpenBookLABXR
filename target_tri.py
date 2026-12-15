import warnings; warnings.filterwarnings('ignore')
import regina
def sfs_target(e0, fibres):
    # M(e0; q/p ...) : unnormalised Seifert invariants (1, e0) and (p_i, q_i)
    s = regina.SFSpace()
    for (q, p) in fibres: s.insertFibre(p, q)
    s.insertFibre(1, e0)
    return s
s = sfs_target(-3, [(2, 3)] * 4)
print('target', s.name(), 'H1', s.homology())
try:
    T = s.construct(); print('constructed size', T.size(), 'H1', T.homology())
except Exception as ex:
    print('construct failed:', ex)
s2 = sfs_target(-2, [(1, 2), (2, 3), (2, 3)]); print('E6 check', s2.name(), s2.homology())
