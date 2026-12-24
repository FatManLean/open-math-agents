import numpy as np,sys,scipy.optimize as so
from rad import *
from sympy.physics.wigner import wigner_3j,wigner_6j
from functools import lru_cache
@lru_cache(None)
def ang(l1,l2,m1,m2,L,k): # <l1 l2 L|P_k|m1 m2 L>
    a=float(wigner_3j(l1,k,m1,0,0,0)*wigner_3j(l2,k,m2,0,0,0))
    if a==0: return 0.
    return (-1)**(L)*np.sqrt((2*l1+1)*(2*l2+1)*(2*m1+1)*(2*m2+1))*a*float(wigner_6j(l1,l2,L,m2,m1,k))*(1)
R=Rad([0,.15,.45,1,1.9,3.2,5,7.5,11,16,24,36],11,4,10,(.35,14.))
print('F0',R.F0,'F2',R.F2,'eps',R.eps,'e_p',R.F0-.2*R.F2-R.eps,'max pair',R.F0+.4*R.F2)
@lru_cache(None)
def ang(l1,l2,m1,m2,L,k):
    a=float(wigner_3j(l1,k,m1,0,0,0)*wigner_3j(l2,k,m2,0,0,0))
    return 0. if a==0 else (-1)**(L+k)*np.sqrt((2*l1+1)*(2*l2+1)*(2*m1+1)*(2*m2+1))*a*float(wigner_6j(l1,l2,L,m2,m1,k))
class Pair:
    def __init__(s,R,L,lmax=None,par=0):
        s.par=par
        s.R=R;s.L=L;lm=R.lmax if lmax is None else lmax
        s.bas=[np.concatenate(R.B[l],1) for l in range(lm+1)]; s.no=[2,1]+[0]*(lm-1)
        s.ch=[(a,b) for a in range(lm+1) for b in range(lm+1) if abs(a-b)<=L<=a+b and (a+b+L)%2==par]
        s.dim=[s.bas[a].shape[1]*s.bas[b].shape[1] for a,b in s.ch];s.off=np.cumsum([0]+s.dim);n=s.off[-1];s.W=np.zeros((n,n))
        for i,(a,b) in enumerate(s.ch):
            for j,(c,d) in enumerate(s.ch):
                if j<i: continue
                bl=0
                for k in range(0,2*lm+1):
                    g=ang(a,b,c,d,L,k)
                    if g==0: continue
                    f1=np.einsum('ra,rc->acr',s.bas[a],s.bas[c]).reshape(-1,R.N);f2=np.einsum('rb,rd->bdr',s.bas[b],s.bas[d]).reshape(-1,R.N)
                    t=(f1@R.G[k]@f2.T).reshape(s.bas[a].shape[1],s.bas[c].shape[1],s.bas[b].shape[1],s.bas[d].shape[1]).transpose(0,2,1,3).reshape(s.dim[i],s.dim[j]);bl=bl+g*t
                if np.isscalar(bl): continue
                s.W[s.off[i]:s.off[i+1],s.off[j]:s.off[j+1]]=bl; s.W[s.off[j]:s.off[j+1],s.off[i]:s.off[i+1]]=bl.T
    def H(s,C):
        H=-s.W.copy()
        for i,(a,b) in enumerate(s.ch):
            o=slice(s.off[i],s.off[i+1]);H[o,o]+=np.kron(C[a],np.eye(len(C[b])))+np.kron(np.eye(len(C[a])),C[b])
        return H
    def grad(s,rho): # d tr(rho H)/dC_l
        g=[np.zeros((b.shape[1],)*2) for b in s.bas]
        for i,(a,b) in enumerate(s.ch):
            na,nb=s.bas[a].shape[1],s.bas[b].shape[1];o=slice(s.off[i],s.off[i+1]);r=rho[o,o].reshape(na,nb,na,nb)
            g[a]+=np.einsum('ijkj->ik',r);g[b]+=np.einsum('ijil->jl',r)
        return g
def Cmat(R,lam,t,mu,V=None):
    V=R.Y0 if V is None else V; C=[]
    for l in range(R.lmax+1):
        O,M=R.B[l];no=O.shape[1];n=no+M.shape[1];c=np.zeros((n,n))
        c[no:,no:]=M.T@(lam*(R.FP[l]-np.diag(R.U))-np.diag(t*V))@M+mu*np.eye(n-no)
        if l==0:
            S=R.S;e=-(S.T@R.FP[0]@S)+S.T@np.diag(R.Y0)@S-(1/3)*(S*R.p[:,None]).T@R.G[1]@(S*R.p[:,None])
            c[:2,:2]=lam*e+t*S.T@np.diag(V)@S-mu*np.eye(2)
        if l==1: c[0,0]=lam*(R.F0-.2*R.F2-R.eps)+t*R.p@(V*R.p)-mu
        C.append(c)
    return C
def optimize(R,Ps,lam,t,mu,z0=None,betas=(60,250,1000),V=None):
    C0=Cmat(R,lam,t,mu,V);ns=C0[0].shape[0]-2;npq=C0[1].shape[0]-1
    # scale variables by excitation-energy to precondition
    def withZ(z):
        C=[c.copy() for c in C0];Zs=z[:2*ns].reshape(2,ns);Zp=z[2*ns:]
        C[0][:2,2:]+=Zs;C[0][2:,:2]+=Zs.T;C[1][0,1:]+=Zp;C[1][1:,0]+=Zp;return C
    z=np.zeros(2*ns+npq) if z0 is None else z0
    for be in betas:
        def f(z):
            C=withZ(z);F=0;val=[];Es=[]
            for P in Ps: e,U=np.linalg.eigh(P.H(C));Es.append((e,U))
            m=min(e[0] for e,_ in Es);Zt=sum(np.exp(-be*(e-m)).sum() for e,_ in Es);F=m-np.log(Zt)/be;g=np.zeros_like(z)
            for P,(e,U) in zip(Ps,Es):
                w=np.exp(-be*(e-m))/Zt;k=w>1e-14;rho=(U[:,k]*w[k])@U[:,k].T;G=P.grad(rho)
                g[:2*ns]+=2*G[0][:2,2:].ravel();g[2*ns:]+=2*G[1][0,1:]
            return -F,-g
        r=so.minimize(f,z,jac=True,method='L-BFGS-B',options=dict(maxiter=150));z=r.x
    C=withZ(z);ev=[np.linalg.eigvalsh(P.H(C))[:4] for P in Ps];return min(e[0] for e in ev),z,ev,C
if __name__=='__main__':
    import time
    P0=Pair(R,0);print('dims',P0.W.shape)
    for lam,t in ((.85,0),(.85,.15),(.85,.25),(.9,.15),(.9,.2),(.95,.1),(1,.05)):
        mu=1/(8*lam)+.003;tt=time.time();m,z,ev,C=optimize(R,[P0],lam,t,mu)
        e0=np.linalg.eigvalsh(P0.H(Cmat(R,lam,t,mu)))[:2];C1=Cmat(R,lam,t,mu)
        print(f'lam={lam} t={t} mu={mu:.3f} pp diag={2*C1[1][0,0]-1.01228:.4f} lowest Q {[round(float(np.linalg.eigvalsh(c[n:,n:])[0]),3) for c,n in zip(C1,(2,1,0,0,0))]} no-Z min {e0.round(4)}  opt-Z min {m:.4f} {ev[0].round(4)} {time.time()-tt:.0f}s',flush=True)
