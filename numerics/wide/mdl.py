"""polynomial models of all functions on one cell r=yc(1+d eta)*tc(1+h xi), the way the integer check will compute them (floating point prototype).
polynomials: arrays [i,j] of xi^i eta^j; each model carries an error bound"""
import os,sys,pickle,numpy as np,sto,math
from math import factorial as F_,comb
NV=10
def mul(a,b):
    o=np.zeros((a.shape[0]+b.shape[0]-1,a.shape[1]+b.shape[1]-1))
    for i in range(a.shape[0]):
        for j in range(a.shape[1]):
            if a[i,j]: o[i:i+b.shape[0],j:j+b.shape[1]]+=a[i,j]*b
    return o
def add(*A):
    o=np.zeros((max(a.shape[0] for a in A),max(a.shape[1] for a in A)))
    for a in A: o[:a.shape[0],:a.shape[1]]+=a
    return o
def cut(a,I,J):
    'truncate, returns polynomial and sum of the dropped coefficients'
    b=a[:I+1,:J+1].copy();return b,np.abs(a).sum()-np.abs(b).sum()
def sumexp(terms,rc,V):
    """sum c r^n e^{-z r} as polynomial in v (degree NV) plus error; r=rc(1+v)"""
    o=np.zeros(NV+1);err=0.
    for c,n,z in terms:
        x=z*rc;w=c*rc**n*math.exp(-x);e=[(-x)**k/F_(k) for k in range(NV+1)]
        for k in range(NV+1): o[k]+=w*sum(comb(n,a)*e[k-a] for a in range(min(n,k)+1))
        # tail: (1+v)^n e^{-xv}, terms of degree > NV
        t=0.
        for k in range(NV+1,NV+30): t+=abs(sum(comb(n,a)*x**(k-a)/F_(k-a) for a in range(min(n,k)+1)))*V**k
        err+=abs(w)*t
    return o,err
def rx_b(D):
    import rx;T=rx.CT(D);from fx0 import RG,WG
    return T.b,(T.P[2]*T.gf[2](RG)*WG).sum()
class Funs:
    """exact data (numbers) of the certificate"""
    def __init__(s,D):
        s.D=D;c1,c2,cp=sto.coeffs();q=lambda A,B:sum(a*b*F_(n+m)/(z+w)**(n+m+1) for a,n,z in A for b,m,w in B);S=[[(a,n,z) for a,(n,z) in zip(c,B)] for c,B in ((c1,sto.SB),(c2,sto.SB),(cp,sto.PB))]
        n1=q(S[0],S[0])**.5;al=q(S[0],S[1])/n1**2;s2=S[1]+[(-al*a,n,z) for a,n,z in S[0]];n2=q(s2,s2)**.5;n3=q(S[2],S[2])**.5
        s.p=[[(a/n1,n,z) for a,n,z in S[0]],[(a/n2,n,z) for a,n,z in s2],[(a/n3,n,z) for a,n,z in S[2]]]
        sq=lambda A,B:s.col([(a*b,n+m,z+w) for a,n,z in A for b,m,w in B]);s.sq=[sq(p,p) for p in s.p]
        # potential of sum c r^n e^{-zr}/... : r*Y0 = N - e^{-zr}(...) ; Y2 separately
        rho=s.col([(2*a,n,z) for a,n,z in s.sq[0]+s.sq[1]]+[(5*a,n,z) for a,n,z in s.sq[2]])     # J - Y0(p^2)
        eta=[]
        for c,(n,z) in zip(D['et'],D['ez']): n=int(n);eta.append((c*(2*z)**(n+1)/F_(n),n,2*z))
        s.rY0=s.y0(s.col(rho+[(-a,n,z) for a,n,z in eta]));s.Z=-9+s.rY0[1];s.rpot=s.rY0[0]           # r*pot = Z + sum + mu r - .4 r Y2(p^2)
        s.y2=s.sq[2];s.mu=float(D['mu']);s.g=[[(c,m,z) for c,(m,z) in zip(g,D['cb'])] for g in D['g']];s.z=D['z'];s.X=D['tau']
        # remove the P components of g and move them to b
        b,g3=rx_b(D);s.b={0:b[0].copy(),1:b[1].copy()};q3=lambda p,h:q(p,h)
        for l,ix in ((0,(0,1)),(1,(2,))):
            cc_=np.array([[(q(s.p[j],s.g[i]) if i<2 else g3) for j in ix] for i in ix]);s.b[l]+=cc_+cc_.T
            if l==0: s.g=[s.col(s.g[i]+[(-cc_[i,j]*a,n,z) for j in (0,1) for a,n,z in s.p[j]]) for i in (0,1)]
            else: s.g3c=cc_[0,0]
    def col(s,T):
        d={}
        for a,n,z in T: d[(n,z)]=d.get((n,z),0.)+a
        return [(a,n,z) for (n,z),a in sorted(d.items()) if a!=0]
    def y0(s,T):
        """r Y0[f] = int_0^r f + r int_r^oo f/r' : terms and constant"""
        o=[];C=0.
        for a,n,z in T:
            C+=a*F_(n)/z**(n+1)
            for k in range(n+1): o.append((-a*F_(n)/F_(k)/z**(n+1-k),k,z))
            for k in range(n): o.append((a*F_(n-1)/F_(k)/z**(n-k),k+1,z))
        return s.col(o),C
    def y2r(s,T):
        """r Y2[f] = r^-2 int_0^r f r'^2 + r^3 int_r^oo f/r'^3 , as  r^-2 (C + sum)  : returns terms of r^3 Y2 """
        o=[];C=0.
        for a,n,z in T:
            C+=a*F_(n+2)/z**(n+3)
            for k in range(n+3): o.append((-a*F_(n+2)/F_(k)/z**(n+3-k),k,z))
            for k in range(n-2): o.append((a*F_(n-3)/F_(k)/z**(n-2-k),k+5,z))
        return s.col(o),C
if __name__=='__main__':
    import rx;from rx import CT;D=pickle.load(open('datm.pkl','rb'));f=Funs(D);T=CT(D);r=np.array([.05,.3,1.,3.,10.]);ev=lambda t,r:sum(a*r**n*np.exp(-z*r) for a,n,z in t);y2=f.y2r(f.y2)
    print('pot*r',f.Z+ev(f.rpot,r)+f.mu*r-.4*0-0,T.pot(r));print('with Y2',f.Z+ev(f.rpot,r)+f.mu*r-.4*(ev(y2[0],r)+y2[1])/r**2);print(len(f.rpot),len(y2[0]),max(abs(a) for a,_,_ in f.rpot));print([ev(p,r) for p in f.p],T.orb(r))
