"""From-scratch check. Coefficient of x^g in a hook Schur s_(a+1,1^b) is C(len(g_nonzero)-1, b)."""
import sys, itertools
from functools import lru_cache
from math import comb
from fractions import Fraction

def partitions(n, mx=None):
    mx = n if mx is None else mx
    if n == 0: yield (); return
    for p in range(min(n, mx), 0, -1):
        for r in partitions(n - p, p): yield (p,) + r
def conj(l): return tuple(sum(1 for p in l if p > i) for i in range(l[0])) if l else ()
def rank(l): return sum(1 for i, p in enumerate(l) if p > i)

@lru_cache(None)
def chi(nu, mu):               # Murnaghan-Nakayama via beta-numbers
    if not mu: return 1
    r, rest = mu[0], mu[1:]
    L = len(nu); beta = [nu[i] + L - 1 - i for i in range(L)]; S = set(beta); tot = 0
    for b in beta:
        if b - r >= 0 and b - r not in S:
            sign = (-1) ** sum(1 for c in S if b - r < c < b)
            nb = sorted((S - {b}) | {b - r}, reverse=True)
            nl = tuple(x for x in (nb[i] - (L - 1 - i) for i in range(L)) if x)
            tot += sign * chi(nl, rest)
    return tot
def ctype(w):
    seen, out = set(), []
    for i in range(len(w)):
        n = 0
        while i not in seen: seen.add(i); i = w[i]; n += 1
        if n: out.append(n)
    return tuple(sorted(out, reverse=True))

@lru_cache(None)
def below(g, s):               # vectors v <= g with |v| = s
    if not g: return ((),) if s == 0 else ()
    rest = sum(g[1:])
    return tuple((x,) + t for x in range(max(0, s - rest), min(g[0], s) + 1) for t in below(g[1:], s - x))

@lru_cache(None)
def prodcoeff(hooks, g):       # hooks: sorted tuple of (a,b); g: sorted exponent, zeros dropped
    a, b = hooks[0]
    if len(hooks) == 1:
        return comb(len(g) - 1, b) if sum(g) == a + b + 1 else 0
    tot = 0
    for v in below(g, a + b + 1):
        c = comb(sum(1 for x in v if x) - 1, b)
        if c:
            rem = tuple(sorted((x - y for x, y in zip(g, v) if x > y), reverse=True))
            tot += c * prodcoeff(hooks[1:], rem)
    return tot

def coeffs(lam, nus):
    k = rank(lam); lc = conj(lam)
    al = [lam[i] - i - 1 for i in range(k)]; be = [lc[i] - i - 1 for i in range(k)]
    terms = [(ctype(w), tuple(sorted((al[i], be[w[i]]) for i in range(k)))) for w in itertools.permutations(range(k))]
    mus = list(partitions(sum(lam)))
    vals = [(ct, {mu: prodcoeff(h, mu) for mu in mus}) for ct, h in terms]
    return {nu: {mu: sum(chi(nu, ct) * v[mu] for ct, v in vals) for mu in mus} for nu in nus}

def npos(H):                   # exact inertia by symmetric elimination (Sylvester)
    A = [[Fraction(x) for x in r] for r in H]; idx = list(range(len(A))); pos = 0
    while idx:
        p = next((i for i in idx if A[i][i]), None)
        if p is None:
            pair = next(((i, j) for i in idx for j in idx if A[i][j]), None)
            if pair is None: break
            i, j = pair
            for t in idx: A[i][t] += A[j][t]
            for t in idx: A[t][i] += A[t][j]
            continue
        pos += A[p][p] > 0
        idx.remove(p)
        for i in idx:
            if A[i][p]:
                f = A[i][p] / A[p][p]
                for j in idx: A[i][j] -= f * A[p][j]
    return pos

def hess_fail(c, d, m):        # first I (up to symmetry) whose m x m Hessian has >= 2 positive eigenvalues
    seen = {}
    for I in partitions(d - 2):
        if len(I) > m: continue
        I2 = I + (0,) * (m - len(I))
        def ent(i, j):
            g = list(I2); g[i] += 1; g[j] += 1
            return c[tuple(sorted((x for x in g if x), reverse=True))]
        H = tuple(tuple(ent(i, j) for j in range(m)) for i in range(m))
        if H not in seen: seen[H] = npos(H)
        if seen[H] > 1: return I
    return None

def dominated(a, b):
    s = t = 0
    for i in range(max(len(a), len(b))):
        s += a[i] if i < len(a) else 0; t += b[i] if i < len(b) else 0
        if s > t: return False
    return True
def support_ok(c, d, m):       # symmetric support is M-convex iff it is all partitions below one maximum
    ps = [p for p in partitions(d) if len(p) <= m]; S = [p for p in ps if c[p]]
    if any(c[p] < 0 for p in ps): return False
    if not S: return True
    top = max(S)
    return set(S) == {p for p in ps if dominated(p, top)}

def run(k, d):
    lams = [l for l in partitions(d) if rank(l) == k]
    nus = list(partitions(k)); fails = []; supp = []
    for lam in lams:
        for nu, c in coeffs(lam, nus).items():
            I = hess_fail(c, d, d)
            if I is not None:
                m0 = next(m for m in range(2, d + 1) if hess_fail(c, d, m) is not None)
                fails.append((lam, nu, m0))
            if not all(support_ok(c, d, m) for m in range(1, d + 1)): supp.append((lam, nu))
    return len(lams) * len(nus), fails, supp

if __name__ == "__main__":
    import time
    t0 = time.time()
    for k, lo, hi in [(1, 1, 11), (2, 4, 15), (3, 9, 15), (4, 16, 18)]:
        for d in range(lo, hi + 1):
            n, f, s = run(k, d)
            print(f"k={k} |lam|={d} pairs={n} hess_fail={len(f)} support_fail={len(s)} t={time.time()-t0:.0f}s", flush=True)
            for x in f: print("   FAIL", x, flush=True)
            for x in s: print("   SUPPORT", x, flush=True)
    print("DONE")
