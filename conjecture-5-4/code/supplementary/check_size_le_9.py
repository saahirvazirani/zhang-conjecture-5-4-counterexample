#!/usr/bin/env python3
"""Recompute the claim in Zhang (arXiv:2604.06615v2, Section 5) that Conjecture 5.4 holds for all partitions of size <= 9.

For every lambda with |lambda| <= 9 and every nu |- rank(lambda), builds N(Imm_nu G_lambda) in |lambda| variables
and tests the Hessian condition for every sorted multi-index I with |I| = |lambda| - 2 (the polynomial is symmetric).
Positive eigenvalues are counted exactly: integer characteristic polynomial + Descartes' rule (valid for symmetric
matrices). Only the Hessian condition is tested, not M-convexity of the support.
Expected output ends with: TOTAL pairs 148 FAILS []
Requires sympy. Run: python3 check_size_le_9.py   (about a minute)
"""
import itertools, sys, sympy as sp
from collections import defaultdict
def partitions(n, m=None):
    if m is None: m=n
    if n==0: yield (); return
    for k in range(min(n,m),0,-1):
        for p in partitions(n-k,k): yield (k,)+p
def conj(l): return tuple(sum(1 for x in l if x>j) for j in range(l[0])) if l else ()
def pmul(A,B):
    C=defaultdict(int)
    for ea,ca in A.items():
        for eb,cb in B.items(): C[tuple(x+y for x,y in zip(ea,eb))]+=ca*cb
    return {e:c for e,c in C.items() if c}
def padd(A,B,s=1):
    C=defaultdict(int,A)
    for e,c in B.items(): C[e]+=s*c
    return {e:c for e,c in C.items() if c}
def compositions(r,n):
    if n==1: yield (r,); return
    for i in range(r+1):
        for t in compositions(r-i,n-1): yield (i,)+t
cache={}
def h(r,n):
    return {e:1 for e in compositions(r,n)} if r>=0 else {}
def e_(r,n):
    if r<0 or r>n: return {}
    return {tuple(1 if i in c else 0 for i in range(n)):1 for c in itertools.combinations(range(n),r)}
def hook(a,b,n):  # s_(a|b)=sum_k (-1)^k h_{a+1+k} e_{b-k}
    key=(a,b,n)
    if key in cache: return cache[key]
    R={}
    for k in range(b+1):
        R=padd(R,pmul(h(a+1+k,n),e_(b-k,n)),(-1)**k)
    cache[key]=R; return R
def cyctype(p):
    seen=set();t=[]
    for i in range(len(p)):
        if i not in seen:
            c=0;j=i
            while j not in seen: seen.add(j);j=p[j];c+=1
            t.append(c)
    return tuple(sorted(t,reverse=True))
CH={ (1,):{(1,):1},
 (2,):{(1,1):1,(2,):1},(1,1):{(1,1):1,(2,):-1},
 (3,):{(1,1,1):1,(2,1):1,(3,):1},(2,1):{(1,1,1):2,(2,1):0,(3,):-1},(1,1,1):{(1,1,1):1,(2,1):-1,(3,):1}}
def pos_roots(M):
    n=M.shape[0]; x=sp.symbols('x'); cp=sp.Poly(M.charpoly(x).as_expr(),x).all_coeffs()
    cs=[c for c in cp if c!=0]; return sum(1 for a,b in zip(cs,cs[1:]) if a*b<0)
tot=0; fails=[]; maxpos=0
for d in range(1,10):
    for lam in partitions(d):
        lc=conj(lam); k=sum(1 for i,l in enumerate(lam) if l>i)
        al=[lam[i]-i-1 for i in range(k)]; be=[lc[i]-i-1 for i in range(k)]
        n=d
        G=[[hook(a,b,n) for b in be] for a in al]
        for nu in partitions(k):
            f={}
            for p in itertools.permutations(range(k)):
                c=CH[nu][cyctype(p)]
                if c==0: continue
                P={tuple([0]*n):c}
                for i in range(k): P=pmul(P,G[i][p[i]])
                f=padd(f,P)
            assert all(sum(e)==d for e in f) 
            ok=True
            if d>=2:
                for I in partitions(d-2):
                    I=tuple(I)+(0,)*(n-len(I))
                    # symmetric f: sorted-I suffices
                    H=sp.Matrix(n,n,lambda i,j:f.get(tuple(I[t]+(t==i)+(t==j) for t in range(n)),0))
                    if not H.is_zero_matrix:
                        pr=pos_roots(H); maxpos=max(maxpos,pr)
                        if pr>1: ok=False; fails.append((lam,nu,I,pr)); break
            tot+=1
    print('done |lambda|=',d,'pairs so far',tot,'fails',len(fails),flush=True)
print('TOTAL pairs',tot,'FAILS',fails)
