"""Zhang 2604.06615 Conj 5.4: for lambda of rank k and nu |- k, N(Imm_nu G_lambda) is Lorentzian, G_lambda = (s_{(a_i|b_j)}) Giambelli.
Lorentzian test in m variables (exact): support M-convex, and for every multiset I of size d-2 the Hessian H_ij = c(I+e_i+e_j)
has at most one positive eigenvalue (count via Descartes on the charpoly; exact since symmetric => real-rooted).
Symmetry of f lets us take sorted I and sorted alpha representatives."""
import sys, itertools, time
from sage.all__sagemath_combinat import *
Sym = SymmetricFunctions(QQ); s = Sym.s(); mb = Sym.m(); p = Sym.p()
_ct = {}
def chi(nu, ct):
    key = (tuple(nu), tuple(ct))
    if key not in _ct: _ct[key] = s(Partition(nu)).scalar(p(Partition(ct)))
    return _ct[key]
def frob(lam):
    lam = Partition(lam); k = 0
    while k < len(lam) and lam[k] > k: k += 1
    c = lam.conjugate()
    return [lam[i] - i - 1 for i in range(k)], [c[i] - i - 1 for i in range(k)]
def imm_giambelli(lam, nu):
    a, b = frob(lam); k = len(a)
    tot = s.zero()
    for w in Permutations(k):
        term = s.one()
        for i in range(k): term = term * s(Partition([a[i] + 1] + [1] * b[w[i] - 1]))
        tot += chi(nu, w.cycle_type()) * term
    return tot
def compositions(d, m):
    if m == 1: yield (d,); return
    for x in range(d, -1, -1):
        for r in compositions(d - x, m - 1): yield (x,) + r
def descartes_pos(cp):
    co = [c for c in cp.list() if c != 0]
    return sum(1 for x, y in zip(co, co[1:]) if (x > 0) != (y > 0))
def lorentzian(f, m):
    fm = mb(f); d = f.degree() if hasattr(f, 'degree') else None
    C = {tuple(k): int(v) for k, v in fm.monomial_coefficients().items()}
    d = sum(next(iter(C)))
    def c(alpha):
        key = tuple(sorted([x for x in alpha if x > 0], reverse=True))
        return C.get(key, 0)
    supp = [al for al in compositions(d, m) if c(al) != 0]
    if any(c(al) < 0 for al in supp): return 'NEGCOEF'
    sset = set(supp)
    reps = [al for al in supp if list(al) == sorted(al, reverse=True)]
    for al in reps:
        for be in supp:
            for i in range(m):
                if al[i] > be[i]:
                    ok = False
                    for j in range(m):
                        if al[j] < be[j]:
                            g = list(al); g[i] -= 1; g[j] += 1
                            if tuple(g) in sset: ok = True; break
                    if not ok: return ('NOT_MCONVEX', al, be, i)
    for I in Partitions(d - 2, max_length=m):
        I = list(I) + [0] * (m - len(I))
        H = matrix(QQ, m, m)
        for i in range(m):
            for j in range(m):
                g = list(I); g[i] += 1; g[j] += 1; H[i, j] = c(g)
        if H.is_zero(): continue
        npos = descartes_pos(H.charpoly())
        if npos > 1: return ('HESSIAN', tuple(I), npos)
    return True
if __name__ == '__main__':
    k, D1, D2, mmax = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    t0 = time.time(); n = 0; bad = 0
    for d in range(D1, D2 + 1):
        for lam in Partitions(d):
            if len(frob(lam)[0]) != k: continue
            for nu in Partitions(k):
                f = imm_giambelli(list(lam), list(nu))
                if f == 0: continue
                for m in range(2, min(mmax, d) + 1):
                    r = lorentzian(f, m); n += 1
                    if r is not True:
                        bad += 1; print('FAIL', tuple(lam), tuple(nu), 'm', m, r, flush=True); break
        print('done d', d, 'cases', n, 'bad', bad, 't', round(time.time() - t0, 1), flush=True)
