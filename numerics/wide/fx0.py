"""explicit functions: Slater-type P orbitals with exponents in Z/4 ; all radial integrals on a fine Gauss grid"""
import numpy as np,pickle,scipy.linalg as sl
from numpy.polynomial.legendre import leggauss
from sympy.physics.wigner import wigner_3j as w3
from functools import lru_cache
@lru_cache(None)
def C3(l,k,a): return float(w3(l,k,a,0,0,0)**2)
X_,W_=leggauss(10);ED=np.r_[0,np.geomspace(1e-3,60,150)];RG=np.concatenate([(p+q)/2+(q-p)/2*X_ for p,q in zip(ED[:-1],ED[1:])]);WG=np.concatenate([(q-p)/2*W_ for p,q in zip(ED[:-1],ED[1:])])
_V=np.polynomial.legendre.legvander(X_,9);_iV=np.linalg.inv(_V)
def cumint(f):
    """int_0^r f at the Gauss nodes (spectral inside each element) and total"""
    F=f.reshape(-1,10);h=np.diff(ED)/2;c=F@_iV.T;out=np.zeros_like(F);tot=np.r_[0,np.cumsum((F@W_)*h)]
    I=np.zeros((10,10))
    for n in range(10):      # int_{-1}^x P_n
        P=np.polynomial.legendre.Legendre.basis(n).integ();I[n]=P(X_)-P(-1.)
    return (tot[:-1,None]+(c@I)*h[:,None]).ravel(),tot[-1]
def Y(k,f,r=RG):
    """potential int f(r') r<^k/r>^{k+1} dr' at the nodes"""
    a,_=cumint(f*RG**k);b,B=cumint(f*RG**(-k-1.));return a/RG**(k+1)+(B-b)*RG**k
def itp(f):
    """evaluate a nodal function anywhere (barycentric in the element)"""
    F=f.reshape(-1,10);c=F@_iV.T
    def g(r):
        r=np.asarray(r,float);e=np.clip(np.searchsorted(ED,r,side='right')-1,0,len(ED)-2);x=np.clip((2*r-ED[e]-ED[e+1])/(ED[e+1]-ED[e]),-1,1);return (c[e]*np.polynomial.legendre.legvander(x,9)).sum(-1)
    return g
def sto(terms):
    """reduced radial function sum c r^n e^{-z r} , terms=[(c,n,z)]"""
    f=lambda r:sum(c*r**n*np.exp(-z*r) for c,n,z in terms);d1=lambda r:sum(c*(n*r**(n-1)-z*r**n)*np.exp(-z*r) for c,n,z in terms);d2=lambda r:sum(c*(n*(n-1)*r**(n-2.)-2*n*z*r**(n-1)+z*z*r**n)*np.exp(-z*r) for c,n,z in terms);return f,d1,d2
def fit(rn,un,basis,wt=None):
    """least squares in H1 on nodes"""
    f=np.interp(RG,rn,un);from scipy.interpolate import CubicSpline
    f=CubicSpline(rn,un)(np.minimum(RG,rn[-1]))*(RG<=rn[-1]);w=np.sqrt(WG*(1+1/(RG+.05)**1));A=np.array([RG**n*np.exp(-z*RG) for n,z in basis]).T;c,res,rk,s=np.linalg.lstsq(A*w[:,None],f*w,rcond=1e-13);e=A@c-f;return c,np.sqrt((e**2*WG).sum()),f
