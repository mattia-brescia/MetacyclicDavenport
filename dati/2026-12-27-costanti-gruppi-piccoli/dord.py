# d(G)+1 versus D_ord(G) for small non-abelian groups
import itertools, time, sys
sys.setrecursionlimit(100000)
def table(elts,mul,one):
    idx={e:i for i,e in enumerate(elts)}
    assert idx[one]==0
    return [[idx[mul(a,b)] for b in elts] for a in elts]
def semidirect(n,m,act):  # pairs (a in Z_n, b in Z_m), (a,b)(c,d)=(a+act^b c, b+d)
    E=[(a,b) for a in range(n) for b in range(m)]
    return table(E,lambda p,q:((p[0]+pow(act,p[1],n)*q[0])%n,(p[1]+q[1])%m),(0,0))
def direct(T,U):
    n,m=len(T),len(U); E=[(a,b) for a in range(n) for b in range(m)]
    return table(E,lambda p,q:(T[p[0]][q[0]],U[p[1]][q[1]]),(0,0))
def cyc(n): return [[(a+b)%n for b in range(n)] for a in range(n)]
def q8():
    # i^a j^b, a mod 4, b mod 2, j^2=i^2, j i = i^-1 j
    E=[(a,b) for a in range(4) for b in range(2)]
    def mul(p,q):
        a=p[0]+(-1)**p[1]*q[0]; b=p[1]+q[1]
        if b==2: a+=2; b=0
        return (a%4,b)
    return table(E,mul,(0,0))
def g16_3():  # (C2xC2):C4, C4 swaps the coordinates
    E=[((a,b),c) for a in range(2) for b in range(2) for c in range(4)]
    def mul(p,q):
        v=q[0] if p[1]%2==0 else (q[0][1],q[0][0])
        return (((p[0][0]+v[0])%2,(p[0][1]+v[1])%2),(p[1]+q[1])%4)
    return table(E,mul,((0,0),0))
def heis(p):
    E=[(a,b,c) for a in range(p) for b in range(p) for c in range(p)]
    return table(E,lambda s,t:((s[0]+t[0])%p,(s[1]+t[1])%p,(s[2]+t[2]+s[0]*t[1])%p),(0,0,0))
def dord(M,limit=None):
    N=len(M); right=[[M[a][g] for a in range(N)] for g in range(N)]
    # state: set of the products of the non-empty ordered subsequences (never contains 1)
    best=0; frontier={0:()}; L=0
    while frontier:
        nxt={}
        for s,w in frontier.items():
            for g in range(1,N):
                t=s|(1<<g); r=right[g]; x=s
                while x:
                    low=x&-x; t|=1<<r[low.bit_length()-1]; x^=low
                if not t&1 and t not in nxt: nxt[t]=w+(g,)
        if not nxt: return L+1,next(iter(frontier.values()))
        if limit and len(nxt)>limit:
            nxt=dict(list(sorted(nxt.items(),key=lambda z:bin(z[0]).count('1')))[:limit])
        frontier=nxt; L+=1
def small(M):
    N=len(M); pi={}
    def getpi(T):
        if not T: return 1
        if T in pi: return pi[T]
        r=0; prev=None
        for i,g in enumerate(T):
            if g==prev: continue
            prev=g; s=getpi(T[:i]+T[i+1:])
            while s:
                low=s&-s; r|=1<<M[low.bit_length()-1][g]; s^=low
        pi[T]=r; return r
    layer={()}; L=0
    while True:
        nxt=set()
        for S in layer:
            for g in range(S[-1] if S else 1,N):
                T=S+(g,)
                if getpi(T)&1: continue
                if all(T[:i]+T[i+1:] in layer for i in range(len(T))): nxt.add(T)
        if not nxt: return L+1
        layer=nxt; L+=1
G={'D6':semidirect(3,2,2),'D8':semidirect(4,2,3),'Q8':q8(),'D10':semidirect(5,2,4),'D12':semidirect(6,2,5),'Dic3':semidirect(3,4,2),
   'C2xD8':direct(semidirect(4,2,3),cyc(2)),'C2xQ8':direct(q8(),cyc(2)),'C4:C4':semidirect(4,4,3),'(16,3)':g16_3(),'M16':semidirect(8,2,5),'D16':semidirect(8,2,7),'SD16':semidirect(8,2,3)}
for name,M in G.items():
    t=time.time(); a=small(M); b,w=dord(M)
    print(name,len(M),'d+1 =',a,' D_ord =',b,'STRICT' if a<b else '',f'{time.time()-t:.1f}s',flush=True)
