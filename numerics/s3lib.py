from shorlib import *
import time,pickle,sys
from sympy.physics.quantum.cg import CG
@lru_cache(None)
def aL(l1,l2,L): return np.sqrt((2*l1+1)*(2*l2+1)/(4*np.pi*(2*L+1)))*float(CG(l1,0,l2,0,L,0).doit())
def ppvec(P):
    v=np.zeros(P.off[-1])
    if (1,1) in P.ch: v[P.off[P.ch.index((1,1))]]=1
    return v
def Jvec(P): # pair vector of multiplication by potential of density of |pp;L>
    L=P.L;R=P.R;phi=aL(1,1,L)*4*np.pi/(2*L+1)*R.Y(L,R.p**2);v=np.zeros(P.off[-1])
    for i,(a,b) in enumerate(P.ch): v[P.off[i]:P.off[i+1]]=aL(a,b,L)*((P.bas[a]*phi[:,None]).T@P.bas[b]).ravel()
    return v
def offmask(P): # gQ+Qg components
    m=np.zeros(P.off[-1],bool)
    for i,(a,b) in enumerate(P.ch):
        A=np.arange(P.bas[a].shape[1])<P.no[a];B=np.arange(P.bas[b].shape[1])<P.no[b];m[P.off[i]:P.off[i+1]]=(A[:,None]^B[None]).ravel()
    return m
def sphvec(P,f): # f[l]: matrix in basis l
    v=np.zeros(P.off[-1])
    for i,(a,b) in enumerate(P.ch): v[P.off[i]:P.off[i+1]]=(-1)**a*np.sqrt(2*a+1)*f[a].ravel()
    return v
def xis(P): 
    m=offmask(P);v=ppvec(P);K=P.W@v;J=Jvec(P)
    return m*(-(2*J-K)),m*K     # S=0 , S=1  (channel vectors of -W[T])
def lam00(P,t,V):
    R=P.R;f=[P.bas[l].T@(R.FP[l]-np.diag(t*V))@P.bas[l] for l in range(len(P.bas))]
    v=ppvec(P);K=P.W@v;J=Jvec(P);return offmask(P)*(np.sqrt(2)*sphvec(P,f)+(2*J-K)/np.sqrt(6))
