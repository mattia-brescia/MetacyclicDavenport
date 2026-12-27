"""Truth of LA(A,b), LA_s(A,b) and of their altered forms in the dihedral groups of order 2q, q odd prime (M = 2),
by exhaustion over all the sequences of the required length."""
from itertools import combinations_with_replacement
from functools import lru_cache
def group(q):
    E=[(e,i) for e in range(2) for i in range(q)]            # (0,i) = r^i, (1,i) = s r^i
    ix={g:k for k,g in enumerate(E)}
    def mul(a,b):                                             # s r^i * r^j = s r^(i+j); r^i * s = s r^(-i)
        (e,i),(f,j)=a,b
        return ((e+f)%2,((-i if f else i)+j)%q)
    return E,[[ix[mul(a,b)] for b in E] for a in E]
def analyse(q):
    E,M=group(q); n=len(E)
    @lru_cache(None)
    def pi(T):
        if not T: return frozenset([0])
        return frozenset(M[p][T[i]] for i in range(len(T)) if i==0 or T[i]!=T[i-1] for p in pi(T[:i]+T[i+1:]))
    @lru_cache(None)
    def subs(S):                                              # the non-empty subsequences, with their complements
        out={}
        for mask in range(1,1<<len(S)):
            t=tuple(S[i] for i in range(len(S)) if mask>>i&1); u=tuple(S[i] for i in range(len(S)) if not mask>>i&1)
            out[t]=u
        return tuple(out.items())
    @lru_cache(None)
    def packing(S,kind):                                      # largest number of disjoint members
        best=0
        for t,u in subs(S):
            ok = (0 in pi(t)) if kind=='one' else (0 in pi(t) and len(t)<=q) if kind=='short' else any(E[g][0]==0 for g in pi(t))
            if ok: best=max(best,1+packing(u,kind))
        return best
    def holds(length,kind,k,blocks):
        for S in combinations_with_replacement(range(n),length):
            if packing(S,kind)<k and packing(S,'block')<blocks: return False,[E[g] for g in S]
        return True,None
    return holds
h=analyse(3); q,m=3,2
def show(name,*a):
    r,w=h(*a); print(f'{name}: {r}',w or '')
for A,b in ((1,1),(2,1),(1,2)):
    L=A*q+b*m-1; k=A+b-1; B=A*q+b-1
    show(f'({A},{b}) LA','' or L,'one',k,B); show(f'({A},{b}) LA_s',L,'short',k,B)
    show(f'({A},{b}) LA length+1',L+1,'one',k,B) if L<7 else None
    show(f'({A},{b}) LA length-1',L-1,'one',k,B)
    show(f'({A},{b}) LA one more product-one',L,'one',k+1,B); show(f'({A},{b}) LA one more block',L,'one',k,B+1)
    show(f'({A},{b}) LA_s one more product-one',L,'short',k+1,B); show(f'({A},{b}) LA_s one more block',L,'short',k,B+1)
    show(f'({A},{b}) LA_s M and q exchanged',A*m+b*q-1,'short',k,B)
