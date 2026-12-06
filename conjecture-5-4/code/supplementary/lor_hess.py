"""Hessian-only Lorentzian test with up to m = d variables (minimality check)."""
import sys, time
from lor import *
def hess_fail(f, m):
    fm = mb(f); C = {tuple(k): int(v) for k, v in fm.monomial_coefficients().items()}
    d = sum(next(iter(C)))
    def c(al):
        return C.get(tuple(sorted([x for x in al if x > 0], reverse=True)), 0)
    for I in Partitions(d - 2, max_length=m):
        I = list(I) + [0] * (m - len(I))
        H = matrix(QQ, m, m, [[c([I[t] + (t == i) + (t == j) for t in range(m)]) for j in range(m)] for i in range(m)])
        if H.is_zero(): continue
        if descartes_pos(H.charpoly()) > 1: return tuple(I)
    return None
k, D1, D2 = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
for d in range(D1, D2 + 1):
    nb = 0; n = 0
    for lam in Partitions(d):
        if len(frob(lam)[0]) != k: continue
        for nu in Partitions(k):
            f = imm_giambelli(list(lam), list(nu))
            for m in range(2, d + 1):
                n += 1; r = hess_fail(f, m)
                if r: nb += 1; print('FAIL', tuple(lam), tuple(nu), 'm', m, r, flush=True); break
    print('done d', d, 'k', k, 'checks', n, 'fails', nb, flush=True)
