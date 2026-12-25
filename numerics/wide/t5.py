from sc2 import *
from rich2 import RJ
import rich,sys
T2,o=pickle.load(open('sc2_4.5.pkl','rb'));f=S.f
def solveLM(b,q,tv,z,mus,eps,itmax=200,show=True,lsv=(0,1,2,3),tmin=None):
    """like solve_y, with Levenberg damping; fields a in (1e-3,1)"""
    r=b.Q.r;w=b.Q.w;o=q.o;nact=o[2];C=b.g.S.Cm;lam=1e-6;tot=0
    def ev(z,t,mu,ep,der=True):
        a=z[:nact]
        if a.min()<=1e-3 or a.max()>=1: return (-np.inf,)
        val=t+mu*(np.log(a-1e-3)+np.log(1-a)).sum()-1e-8*(z[nact:]**2).sum();R=q.W(z,ep,der);W,L=R[:2]
        if der:
            G,HH=R[2:];Dp=-(np.einsum('ar,ajr->jr',G,q.D)-q.gD);Dk=-.5*q.D[0];g=np.zeros(len(z)+1);g[-1]=1.;Hh=np.zeros((len(z)+1,)*2);g[:nact]+=mu*(1/(a-1e-3)-1/(1-a));g[nact:-1]-=2e-8*z[nact:];ii=np.arange(nact);Hh[ii,ii]-=mu*(1/(a-1e-3)**2+1/(1-a)**2);jj=np.arange(nact,len(z));Hh[jj,jj]-=2e-8;D0=0
        for l in lsv:
            U,Gr=b.Q.U[min(l,2)],b.Q.G[min(l,2)];ll=l*(l+1)/(2*r*r);M=.5*(Gr*((1-L[0])*w))@Gr.T+(U*((UR+tv-t-W+ll*(1-L[1]))*w))@U.T
            try: Lc=np.linalg.cholesky(M)
            except np.linalg.LinAlgError: return (-np.inf,)
            val+=mu*2*np.log(np.diag(Lc)).sum()
            if der:
                LU=sl.solve_triangular(Lc,U*np.sqrt(w),lower=True);LG=sl.solve_triangular(Lc,Gr*np.sqrt(w),lower=True);S0=LU.T@LU;S1=LU.T@LG;S2=LG.T@LG;d0=np.diag(S0).copy();d1=np.diag(S2).copy();S0*=S0;S1*=S1;S2*=S2
                X=np.vstack([Dp-ll*q.D[1],-np.ones(len(r))]);K=np.vstack([Dk,np.zeros(len(r))]);g+=mu*(X@d0+K@d1);XS=X@S0+K@S1.T;XG=X@S1+K@S2;Hh-=mu*(XS@X.T+XG@K.T);D0=D0+d0
        if der:
            HD=np.einsum('abr,bjr->ajr',HH*D0,q.D);Hh[:-1,:-1]-=mu*np.einsum('air,ajr->ij',q.D,HD);return val,g,Hh
        return (val,)
    UR=f.U(np.maximum(b.rq,1e-6));UR[0]=0.;t=-1. if tmin is None else tmin
    while ev(z,t,1e-3,eps[0],False)[0]==-np.inf: t=t*1.5
    for mu,ep in zip(mus,eps):
        while ev(z,t,mu,ep,False)[0]==-np.inf: t-=.003
        for it in range(itmax):
            v,g,Hh=ev(z,t,mu,ep);sc=1/np.sqrt(np.abs(np.diag(Hh))+1e-14);A=-Hh*np.outer(sc,sc);h=1.
            while True:
                try: d=sc*sl.cho_solve(sl.cho_factor(A+lam*np.eye(len(A))),sc*g);break
                except np.linalg.LinAlgError: lam=max(lam*10,1e-9)
            dec=g@d
            while h>1e-6:
                vn=ev(z+h*d[:-1],t+h*d[-1],mu,ep,False)[0]
                if vn>=v+.1*h*dec: break
                h*=.5
            else:
                lam=max(lam*30,1e-8)
                if lam>1e4: break
                continue
            lam=min(lam*4,1e4) if h<.2 else max(lam/6,1e-11) if h>.9 else lam;z=z+h*d[:-1];t=t+h*d[-1];tot+=1
            if dec<.5*mu: break
        if show: print('   mu %.0e ep %.0e t %.5f it %d dec/mu %.2g lam %.0e'%(mu,ep,t,it,dec/mu,lam),flush=True)
    return t,z
if __name__=='__main__':
    iy=int(sys.argv[1]);J=int(sys.argv[2]);b=S.b[iy];tv=np.interp(b.Q.r,S.kn,T2@S.Hy[:,iy]);q=RJ(b,0,J);t0=time.time();t,z=solveLM(b,q,tv,q.z0(),(1e-3,1e-4,1e-5,1e-6,1e-7),(.02,.005,.001,.0003,.0001));print(S.y[iy],t,time.time()-t0)
