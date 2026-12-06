#!/usr/bin/env python3
"""Verify a counterexample to Conjecture 5.4 of C. X. T. Zhang, "Newton polytopes of immanants of some combinatorial
matrices" (arXiv:2604.06615v2):

  For a partition lambda of rank k and nu |- k, the normalization N(Imm_nu G_lambda) is Lorentzian,
  where G_lambda = ( s_{(alpha_i | beta_j)} )_{i,j=1..k} is the Giambelli matrix (hook Schur functions),
  Imm_nu A = sum_{w in S_k} chi^nu(w) prod_i A_{i,w(i)},  N(sum c_a x^a) = sum c_a x^a / a!.

A homogeneous f of degree d is Lorentzian only if, for every multi-index I with |I| = d-2, the Hessian of
d^I f has at most one positive eigenvalue. For N(f) with f = sum c_a x^a, that Hessian is H_ij = c_{I+e_i+e_j}.

Counterexample: lambda = (3,3,3,3) = (2,1,0 | 3,2,1), nu = (2,1), in 4 variables, I = (4,3,2,1).
The Hessian has two positive eigenvalues. It also fails in every n >= 4 variables: setting variables to 0
preserves the Lorentzian property, and by Cauchy interlacing; both are checked directly for n = 5, 6, 12.

Only the Python 3 standard library is used, with exact integer/rational arithmetic. Every coefficient is computed by
two independent methods:
  Method 1: hook Schur polynomials by enumerating semistandard tableaux; S_3 characters from the Murnaghan-Nakayama rule.
  Method 2: hook Schur polynomials from the Jacobi-Trudi determinant in complete homogeneous polynomials h_r;
            characters from the Frobenius/Jacobi-Trudi formula chi^nu = sum_sigma sgn(sigma) * (Young permutation character).
The inertia is certified in two ways: (a) exact characteristic polynomial + Descartes' rule (exact for a symmetric
matrix), and (b) the structural argument H = [[0,B],[B^T,C]] with det B != 0, which has inertia (2,2,0).
"""
import json, os, sys, itertools
from fractions import Fraction
from collections import defaultdict
from math import factorial

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = json.load(open(os.path.join(HERE, '..', 'data', 'counterexample.json')))

# ---------- polynomials in n variables: dict {exponent tuple: int} ----------
def pmul(A, B):
    C = defaultdict(int)
    for ea, ca in A.items():
        for eb, cb in B.items():
            C[tuple(x + y for x, y in zip(ea, eb))] += ca * cb
    return {e: c for e, c in C.items() if c}
def padd(A, B, s=1):
    C = dict(A)
    for e, c in B.items():
        C[e] = C.get(e, 0) + s * c
        if C[e] == 0: del C[e]
    return C
def pscale(A, s): return {e: s * c for e, c in A.items()} if s else {}

def frobenius(lam):
    k = sum(1 for i, x in enumerate(lam) if x > i)
    conj = [sum(1 for x in lam if x > j) for j in range(lam[0])]
    return [lam[i] - i - 1 for i in range(k)], [conj[i] - i - 1 for i in range(k)]

# ======================= Method 1 =======================
def ssyt_hook_poly(a, b, n):
    """s_{(a+1,1^b)}(x_1..x_n) by enumerating SSYT of hook shape: corner c, arm (weakly increasing, >= c),
    leg (strictly increasing, > c)."""
    P = defaultdict(int)
    for c in range(n):
        for arm in itertools.combinations_with_replacement(range(c, n), a):
            for leg in itertools.combinations(range(c + 1, n), b):
                e = [0] * n; e[c] += 1
                for x in arm: e[x] += 1
                for x in leg: e[x] += 1
                P[tuple(e)] += 1
    return dict(P)

def mn_character(nu, cycle_type):
    """Murnaghan-Nakayama rule: chi^nu at a permutation of the given cycle type (border-strip removal)."""
    if not cycle_type: return 1 if sum(nu) == 0 else 0
    r = cycle_type[0]; rest = cycle_type[1:]
    # beta-numbers: removing a border strip of size r = moving a bead from position p to p-r
    L = len(nu); beads = [nu[i] + (L - 1 - i) for i in range(L)]
    total = 0
    for i, p in enumerate(beads):
        q = p - r
        if q < 0 or q in beads: continue
        sign = (-1) ** sum(1 for x in beads if q < x < p)
        nb = sorted([x for x in beads if x != p] + [q], reverse=True)
        newnu = [nb[j] - (L - 1 - j) for j in range(L)]
        total += sign * mn_character([x for x in newnu if x > 0] or [], rest)
    return total

def cycle_type(w):
    seen = [False] * len(w); ct = []
    for i in range(len(w)):
        if not seen[i]:
            L = 0; j = i
            while not seen[j]: seen[j] = True; j = w[j]; L += 1
            ct.append(L)
    return sorted(ct, reverse=True)

def immanant(G, chi):
    k = len(G); tot = {}
    for w in itertools.permutations(range(k)):
        c = chi(w)
        if c == 0: continue
        term = {tuple([0] * len(next(iter(G[0][0])))): 1}
        for i in range(k): term = pmul(term, G[i][w[i]])
        tot = padd(tot, pscale(term, c))
    return tot

def method1(lam, nu, n):
    a, b = frobenius(lam)
    G = [[ssyt_hook_poly(a[i], b[j], n) for j in range(len(b))] for i in range(len(a))]
    return immanant(G, lambda w: mn_character(list(nu), cycle_type(w)))

# ======================= Method 2 =======================
def h_poly(r, n):
    if r < 0: return {}
    P = defaultdict(int)
    for combo in itertools.combinations_with_replacement(range(n), r):
        e = [0] * n
        for x in combo: e[x] += 1
        P[tuple(e)] += 1
    return dict(P)

def det_poly(M, n):
    k = len(M); tot = {}
    for w in itertools.permutations(range(k)):
        sgn = (-1) ** sum(1 for i in range(k) for j in range(i + 1, k) if w[i] > w[j])
        term = {tuple([0] * n): 1}
        for i in range(k): term = pmul(term, M[i][w[i]])
        tot = padd(tot, pscale(term, sgn))
    return tot

def jt_hook_poly(a, b, n, cache={}):
    """s_mu with mu = (a+1, 1^b) via Jacobi-Trudi det(h_{mu_i - i + j})."""
    key = (a, b, n)
    if key not in cache:
        mu = [a + 1] + [1] * b; L = len(mu)
        M = [[h_poly(mu[i] - i + j, n) for j in range(L)] for i in range(L)]
        cache[key] = det_poly(M, n)
    return cache[key]

def young_perm_char(comp, w):
    """number of ordered set partitions (blocks of sizes comp) fixed by w = value of the permutation character
    Ind_{S_comp}^{S_k} 1 at w."""
    if any(c < 0 for c in comp): return 0
    k = len(w); cnt = 0
    for labels in itertools.product(range(len(comp)), repeat=k):
        if any(labels.count(t) != comp[t] for t in range(len(comp))): continue
        if all(labels[w[i]] == labels[i] for i in range(k)): cnt += 1
    return cnt

def jt_character(nu, w):
    """chi^nu(w) = sum_{sigma in S_L} sgn(sigma) * perm-char of composition (nu_i - i + sigma(i))."""
    L = len(nu); tot = 0
    for s in itertools.permutations(range(L)):
        sgn = (-1) ** sum(1 for i in range(L) for j in range(i + 1, L) if s[i] > s[j])
        comp = [nu[i] - i + s[i] for i in range(L)]
        tot += sgn * young_perm_char(comp, w)
    return tot

def method2(lam, nu, n):
    a, b = frobenius(lam)
    G = [[jt_hook_poly(a[i], b[j], n) for j in range(len(b))] for i in range(len(a))]
    return immanant(G, lambda w: jt_character(list(nu), w))

# ======================= Hessian and inertia =======================
def hessian(f, I, n):
    def c(alpha):
        # f is symmetric: look up the coefficient of any rearrangement present in the computed variable count
        return f.get(tuple(alpha), 0)
    return [[c([I[t] + (t == i) + (t == j) for t in range(n)]) for j in range(n)] for i in range(n)]

def charpoly(H):
    """Faddeev-LeVerrier, exact: returns coefficients [1, c1, ..., cn] of det(xI - H)."""
    n = len(H); A = [[Fraction(x) for x in row] for row in H]
    M = [[Fraction(0)] * n for _ in range(n)]; coeffs = [Fraction(1)]
    I = [[Fraction(int(i == j)) for j in range(n)] for i in range(n)]
    for k in range(1, n + 1):
        # M_k = A M_{k-1} + c_{k-1} I ; c_k = -tr(A M_k)/k
        AM = [[sum(A[i][t] * M[t][j] for t in range(n)) for j in range(n)] for i in range(n)]
        M = [[AM[i][j] + coeffs[-1] * I[i][j] for j in range(n)] for i in range(n)]
        AM = [[sum(A[i][t] * M[t][j] for t in range(n)) for j in range(n)] for i in range(n)]
        coeffs.append(-sum(AM[i][i] for i in range(n)) / k)
    return coeffs

def positive_roots_descartes(coeffs):
    nz = [c for c in coeffs if c != 0]
    return sum(1 for x, y in zip(nz, nz[1:]) if (x > 0) != (y > 0))

def restrict(f, n):
    """polynomial in N>=n variables -> set x_{n+1..N} = 0"""
    return {e[:n]: c for e, c in f.items() if all(x == 0 for x in e[n:])}

def main():
    lam, nu = DATA['lambda'], DATA['nu']; I0 = DATA['derivative_multiindex_I']; d = DATA['degree']
    a, b = frobenius(lam)
    print('lambda =', tuple(lam), ' Frobenius (%s | %s)' % (a, b), ' rank', len(a), ' nu =', tuple(nu), ' degree', d)
    ok = (a == DATA['frobenius']['alpha'] and b == DATA['frobenius']['beta'] and sum(lam) == d)
    # sanity: characters of S_3 and the Giambelli identity det G = s_lambda
    for w in itertools.permutations(range(3)):
        ok &= mn_character([2, 1], cycle_type(w)) == jt_character([2, 1], w)
    nmax = 6   # 6 variables suffice for every coefficient needed below (I has 4 nonzero parts, +2)
    print('Method 1 (SSYT hooks + Murnaghan-Nakayama), %d variables ...' % nmax, flush=True)
    f1 = method1(lam, nu, nmax)
    print('Method 2 (Jacobi-Trudi hooks + Frobenius characters), %d variables ...' % nmax, flush=True)
    f2 = method2(lam, nu, nmax)
    same = (f1 == f2); ok &= same
    print('  methods agree on all %d monomials: %s' % (len(f1), same))
    print('  all coefficients nonnegative (m-positivity, proved by Zhang/Li):', all(c > 0 for c in f1.values()))
    # Giambelli check with method 2 machinery: det G = s_lambda (compare with Jacobi-Trudi for s_lambda) in 4 vars
    n4 = 4
    G4 = [[jt_hook_poly(a[i], b[j], n4) for j in range(3)] for i in range(3)]
    detG = det_poly(G4, n4)
    L = len(lam); slam = det_poly([[h_poly(lam[i] - i + j, n4) for j in range(L)] for i in range(L)], n4)
    gi = (detG == slam); ok &= gi
    print('  Giambelli identity det G_lambda = s_lambda (4 vars):', gi)
    def c_sym(alpha):
        key = tuple(sorted(alpha, reverse=True))
        if sum(1 for x in key if x) > nmax: raise ValueError('need more variables')
        key = key[:nmax] + tuple([0] * max(0, nmax - len(key)))
        return f1.get(tuple(key[:nmax]), 0)
    for n in [DATA['num_variables']] + DATA['also_check_num_variables']:
        I = list(I0) + [0] * (n - len(I0))
        H = [[c_sym([I[t] + (t == i) + (t == j) for t in range(n)]) for j in range(n)] for i in range(n)]
        cp = charpoly(H); npos = positive_roots_descartes(cp)
        print('\n%d variables: Hessian of d^I N(f), I = %s' % (n, tuple(I)))
        if n <= 6:
            for row in H: print('   ', row)
        print('  charpoly coefficients:', [str(x) for x in cp])
        print('  positive eigenvalues (Descartes, exact for symmetric H):', npos)
        if n == DATA['num_variables']:
            ok &= (H == DATA['expected_hessian'])
            # structural certificate: H = [[0,B],[B^T,C]], det B != 0 => inertia (2,2,0)
            zero_block = all(H[i][j] == 0 for i in range(2) for j in range(2))
            detB = H[0][2] * H[1][3] - H[0][3] * H[1][2]
            print('  top-left 2x2 block is zero: %s; det B = %d  =>  H is nonsingular with a 2-dim isotropic subspace'
                  ', so inertia (2,2,0)' % (zero_block, detB))
            ok &= zero_block and detB != 0 and npos == 2
            # cross-check: the same Hessian built directly from the 4-variable polynomial of each method
            for name, f in (('method 1', method1(lam, nu, 4)), ('method 2', method2(lam, nu, 4))):
                Hd = hessian(f, I0, 4); ok &= (Hd == H)
                print('  Hessian rebuilt from the 4-variable polynomial (%s): %s' % (name, 'agrees' if Hd == H else 'DIFFERS'))
        else:
            ok &= npos >= 2
    print()
    if ok:
        print('RESULT: COUNTEREXAMPLE VERIFIED (N(Imm_(2,1) G_(3,3,3,3)) is not Lorentzian; Conjecture 5.4 fails)')
        return 0
    print('RESULT: VERIFICATION FAILED'); return 1

if __name__ == '__main__':
    sys.exit(main())
