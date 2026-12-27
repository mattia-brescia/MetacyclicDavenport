# Independent check of the *numbers* in Challenge/Main.lean on small G(m,n,lam); elements x^i y^j <-> i*n+j
import sys, time
from functools import lru_cache
sys.setrecursionlimit(10000)
def mult(m,n,lam):
    N=m*n
    return [[((a//n+b//n)%m)*n+((a%n)*pow(lam,b//n,n)+b%n)%n for b in range(N)] for a in range(N)]
def order(l,n):
    if n==1: return 1
    e,t=1,l%n
    while t!=1%n:
        t=t*l%n; e+=1
        if e>n: return 0
    return e
def run(m,n,lam,tmax):
    M=mult(m,n,lam); N=m*n
    # associativity + relations sanity
    x,y=(n if m>1 else 0),(1%n)
    inv=[next(b for b in range(N) if M[a][b]==0) for a in range(N)]
    def pw(a,k):
        r=0
        for _ in range(k): r=M[r][a]
        return r
    assert M[M[inv[x]][y]][x]==pw(y,lam%n)
    right=[[0]*N for _ in range(N)]
    pi={():1}
    def getpi(T):
        if T in pi: return pi[T]
        r=0; prev=None
        for i,g in enumerate(T):
            if g==prev: continue
            prev=g
            s=getpi(T[:i]+T[i+1:]); row=M
            b=0
            while s:
                low=s&-s; b=low.bit_length()-1; s^=low
                r|=1<<row[b][g]
        pi[T]=r
        return r
    # minimal length of a product-one subsequence (0 = none); by DFS over multisets
    from itertools import combinations
    best=0; layer=[()]; L=0
    minlen={():0}
    def shortest(S):
        if S in minlen: return minlen[S]
        r=0
        prev=None
        for i,g in enumerate(S):
            if g==prev: continue
            prev=g
            s=shortest(S[:i]+S[i+1:])
            if s and (r==0 or s<r): r=s
        if r==0 and getpi(S)&1: r=len(S)
        minlen[S]=r
        return r
    t0=time.time()
    # d(G): grow product-one free multisets
    while layer:
        nxt=[]
        for S in layer:
            for g in range(S[-1] if S else 0,N):
                T=S+(g,)
                if shortest(T)==0: nxt.append(T)
        if not nxt: break
        layer=nxt; L+=1
        if time.time()-t0>tmax: return None
    d=L
    # s_{<=n}: grow n-short-free multisets ; f(G)
    layer=[()]; L=0
    while layer:
        nxt=[]
        for S in layer:
            for g in range(S[-1] if S else 0,N):
                T=S+(g,)
                s=shortest(T)
                if s==0 or s>n: nxt.append(T)
        if not nxt: break
        layer=nxt; L+=1
        if time.time()-t0>tmax or L>60: return (d,None,None)
    sn=L+1
    # f: max over sequences of length d+1 of shortest
    f=0
    import itertools
    from math import comb
    if comb(N+d,d+1)<3*10**5:
        for T in itertools.combinations_with_replacement(range(N),d+1):
            f=max(f,shortest(T))
    else: f=None
    return d,sn,f
for (m,n) in [(1,1),(1,2),(1,3),(2,3),(1,4),(2,4),(1,5),(2,5),(4,5),(2,6),(1,6),(3,7),(2,7),(2,8),(3,9)]:
    for lam in range(1,max(n,2)):
        if pow(lam,m,n)!=1%n or order(lam,n)!=m: continue
        primes=[q for q in range(2,n+1) if n%q==0 and all(q%r for r in range(2,q))]
        fp=any(order(lam,q)==m for q in primes)
        r=run(m,n,lam,6)
        print((m,n,lam),"faithful prime" if fp else "no faithful prime","computed (d,s_<=n,f)=",r,"formula (n+m-2,n+m-1,n)=",(n+m-2,n+m-1,n),flush=True)
