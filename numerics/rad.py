"""spherical radial machinery for fluorine reference P (certified orbitals), radial basis per l, Slater integrals"""
import numpy as np, scipy.linalg as sl, pickle
from hf import lobatto
from functools import lru_cache
class Rad:
    def __init__(s,edges,n,lmax,nb,zr,Z=9):
        x,w,D=lobatto(n); ne=len(edges)-1;N=ne*(n-1)+1;r=np.zeros(N);W=np.zeros(N);T=np.zeros((N,N))
        for e in range(ne):
            a,b=edges[e],edges[e+1];h=(b-a)/2;i=np.arange(n)+e*(n-1);r[i]=a+h*(x+1);W[i]+=h*w;T[np.ix_(i,i)]+=D.T@np.diag(w)@D/h
        q=np.sqrt(W);T/=np.outer(q,q);k=slice(1,N-1);s.r=r[k];s.w=W[k];s.T=T[k,k];s.R=r[-1];s.sw=np.sqrt(s.w);s.N=len(s.r)
        s.lmax=lmax;s.G=[]
        for l in range(2*lmax+1):
            A=np.linalg.inv(s.T+np.diag(l*(l+1)/s.r**2));s.G.append((2*l+1)*A/np.outer(s.r*s.sw,s.r*s.sw)+np.outer(s.r**l,s.r**l)/s.R**(2*l+1))
        _,_,sb,pb,cs,cp=pickle.load(open('cert.pkl','rb'))[1]
        ms=np.array([s.r**(n+1)*np.exp(-float(z)*s.r)*s.sw for n,z in sb]).T;mp=np.array([s.r**(n+1)*np.exp(-float(z)*s.r)*s.sw for n,z in pb]).T
        s.S=np.linalg.qr(ms@np.array([[float(x) for x in t] for t in cs]).T)[0];p=mp@np.array([float(x) for x in cp]);s.p=p/np.linalg.norm(p)
        s.h=[.5*s.T+np.diag(l*(l+1)/(2*s.r**2)-Z/s.r) for l in range(lmax+1)]
        s.Y=lambda k,f:s.G[k]@f           # potential of radial density f (dvr: f=u*v)
        rs=(s.S**2).sum(1);rp=s.p**2
        s.V0=2*s.Y(0,rs)+6*s.Y(0,rp)
        def exch(l): # K_P on channel l
            K=np.zeros((s.N,s.N))
            for j in (0,1): u=s.S[:,j];K+=np.outer(u,u)*s.G[l]/(2*l+1)
            u=s.p
            for k in range(abs(l-1),l+2,2): K+=3*np.outer(u,u)*s.G[k]*s.c3(l,k,1)
            return K
        s.FP=[s.h[l]+np.diag(s.V0)-exch(l) for l in range(lmax+1)]
        s.Y0=s.Y(0,rp);s.Y2=s.Y(2,rp);s.F0=rp@s.Y0;s.F2=rp@s.Y2
        s.U=s.Y0+.4*s.Y2; s.eps=s.p@s.FP[1]@s.p
        s.B=[]
        for l in range(lmax+1):
            z=zr[0]*(zr[1]/zr[0])**(np.arange(nb)/(nb-1));M=(s.r[:,None]**(l+1)*np.exp(-np.outer(s.r,z)))*s.sw[:,None];M/=np.linalg.norm(M,axis=0)
            O=s.S if l==0 else (s.p[:,None] if l==1 else np.zeros((s.N,0)));
            for _ in (0,1): M-=O@(O.T@M)
            M=np.linalg.qr(M[:,::-1])[0]; M-=O@(O.T@M); M=np.linalg.qr(M)[0]
            s.B.append((O,M))
    @staticmethod
    @lru_cache(None)
    def c3(l,k,l2):
        from sympy.physics.wigner import wigner_3j
        return float(wigner_3j(l,k,l2,0,0,0)**2)
