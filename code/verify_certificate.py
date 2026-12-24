"""Exact rational arithmetic: Hartree-Fock energy of closed-shell 1s2 2s2 2p6 (N=10, Z=9), and of all 9-electron
hole states P-|h><h|, h in the 2p shell, for explicit Slater orbitals with rational exponents/coefficients."""
from fractions import Fraction as Q
from math import factorial as f
def I(n,a): return Q(f(n))/a**(n+1)                         # int r^n e^{-a r}
def inc(p,a,q,b): # int_0^oo r^p e^{-a r} int_r^oo s^q e^{-b s} ds dr   (exact)
    return sum(Q(f(q),f(j))/b**(q-j+1)*I(p+j,a+b) for j in range(q+1))
def Rk(k,n1,a,n2,b): # int int r^n1 e^{-a r} s^n2 e^{-b s} r<^k/r>^(k+1)
    return inc(n1+k,a,n2-k-1,b)+inc(n2+k,b,n1-k-1,a)
# basis: s: r^(n) e^{-z r} radial functions R(r); p likewise.  measure r^2 dr
def build(sb,pb):
    B=[(0,n,z) for n,z in sb]+[(1,n,z) for n,z in pb]; return B
def one(Z,B,l):
    b=[(n,z) for L,n,z in B if L==l]; m=len(b); S=[[0]*m for _ in b]; h=[[0]*m for _ in b]
    for i,(n,a) in enumerate(b):
        for j,(k,c) in enumerate(b):
            S[i][j]=I(n+k+2,a+c)
            # 1/2 int R_i' R_j' r^2 + l(l+1)/2 int R_i R_j - Z int R_i R_j r
            t=c*a*I(n+k+2,a+c)
            if n: t-=n*c*I(n+k+1,a+c)
            if k: t-=k*a*I(n+k+1,a+c)
            if n and k: t+=n*k*I(n+k,a+c)
            h[i][j]=t/2+Q(l*(l+1),2)*I(n+k,a+c)-Z*I(n+k+1,a+c)
    return S,h
def inv(M):
    n=len(M); A=[list(map(Q,r))+[Q(int(i==j)) for j in range(n)] for i,r in enumerate(M)]
    for i in range(n):
        p=next(r for r in range(i,n) if A[r][i]!=0); A[i],A[p]=A[p],A[i]; d=A[i][i]; A[i]=[x/d for x in A[i]]
        for r in range(n):
            if r!=i and A[r][i]!=0: c=A[r][i]; A[r]=[x-c*y for x,y in zip(A[r],A[i])]
    return [r[n:] for r in A]
def mm(A,B): return [[sum(a*b for a,b in zip(r,c)) for c in zip(*B)] for r in A]
def T(A): return [list(c) for c in zip(*A)]
def energies(Z,sb,pb,cs,cp):
    """cs: 2 rows of rational coefs over sb; cp: 1 row over pb.  returns exact E(P), eps_2p (so E(hole)=E(P)-eps_2p)"""
    B=build(sb,pb); Ss,hs=one(Z,B,0); Sp,hp=one(Z,B,1)
    def dens(c,S): return mm(mm(T(c),inv(mm(mm(c,S),T(c)))),c)   # projector density in basis, per spin & m
    Ds,Dp=dens(cs,Ss),dens([cp],Sp)
    ns,np_=len(sb),len(pb); tr=lambda D,M: sum(D[i][j]*M[j][i] for i in range(len(D)) for j in range(len(D)))
    from functools import lru_cache
    R=lru_cache(None)(Rk)
    def pairs(D,b): return [(D[i][j]*(1 if i==j else 2),b[i][0]+b[j][0]+2,b[i][1]+b[j][1]) for i in range(len(b)) for j in range(i,len(b))]
    ps,pp=pairs(Ds,sb),pairs(Dp,pb)
    F=lambda k,P1,P2: sum(d1*d2*R(k,n1,a,n2,b) for d1,n1,a in P1 for d2,n2,b in P2)
    J0ss,J0sp,F0pp,F2pp=F(0,ps,ps),F(0,ps,pp),F(0,pp,pp),F(2,pp,pp)
    # exchange s-s : sum_{ij,kl} D_ij D_kl (i k| l j) with R^0 ; s-p : R^1
    def Kx(k,D1,b1,D2,b2): return sum(D1[i][j]*D2[p][q]*R(k,b1[i][0]+b2[p][0]+2,b1[i][1]+b2[p][1],b1[j][0]+b2[q][0]+2,b1[j][1]+b2[q][1])
        for i in range(len(b1)) for j in range(len(b1)) for p in range(len(b2)) for q in range(len(b2)))
    K0ss,K1sp=Kx(0,Ds,sb,Ds,sb),Kx(1,Ds,sb,Dp,pb)
    # occupations: s-density total 2*ps ; p total 6*pp.   (1/2)J - (1/2)K
    Eone=2*tr(Ds,hs)+6*tr(Dp,hp)
    # direct: 1/2[ (2 ps+6 pp)|(2 ps+6 pp) ];  exchange: s-s: 1/2*2*K0ss ; s-p: per spin sum_m = 3*(1/3)R1 -> 2*(1/2)*2*K1sp ; p-p per spin 3 F0+ (6/5) F2
    E=Eone+(4*J0ss+24*J0sp+36*F0pp)/2 - K0ss - 2*K1sp - (3*F0pp+Q(6,5)*F2pp)
    eps=tr(Dp,hp)+2*J0sp+6*F0pp - Q(1,3)*K1sp - (F0pp+Q(2,5)*F2pp)
    return E,eps


if __name__=='__main__':
    ANION=dict(sb=[(0,Q(769,100)), (0,Q(379,25)), (1,Q(46,25)), (1,Q(13,4)), (1,Q(42,5))],
        pb=[(1,Q(99,100)), (1,Q(2,1)), (1,Q(97,25)), (1,Q(811,100))],
        cs=[[Q(1,1), Q(7711,100000), Q(-1,250000), Q(1369,1000000), Q(-214879,250000)],
            [Q(745129,1000000), Q(23221,250000), Q(-180099,1000000), Q(-1,1), Q(352443,500000)]],
        cp=[Q(29183,1000000), Q(309753,1000000), Q(1,1), Q(370819,1000000)])
    NEUTRAL=dict(sb=[(0,Q(224,25)), (0,Q(1547,100)), (1,Q(209,100)), (1,Q(343,100)), (1,Q(797,100))],
        pb=[(1,Q(147,100)), (1,Q(5,2)), (1,Q(111,25)), (1,Q(247,25))],
        cs=[[Q(1,1), Q(67623,1000000), Q(-1,40000), Q(7,4000), Q(372357,1000000)],
            [Q(101471,200000), Q(4751,125000), Q(-188337,1000000), Q(-617951,1000000), Q(1,1)]],
        cp=[Q(12743,125000), Q(100573,200000), Q(1,1), Q(52861,200000)])
    EA,_=energies(9,**ANION); EP,eps=energies(9,**NEUTRAL)
    print('E(P_minus) 10 electrons      =',float(EA)); print('E(P) - eps_2p  9 electrons   =',float(EP-eps)); print('difference                   =',float(EP-eps-EA))
    assert EA<=Q(-9945936,100000); assert EP-eps-EA>=Q(1,20)
    print('VERIFIED (exact rational arithmetic): E(P_minus) <= -99.45936 and E(P)-eps_2p-E(P_minus) >= 1/20')
