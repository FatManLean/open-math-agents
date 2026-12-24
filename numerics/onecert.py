"""One certificate for every hole: v in the 2p shell only.
lambda=<v|gamma|v> <= tr P_core(1-gamma), so a multiplier kappa moves weight from the core to v and C stays spherical."""
import shorlib,sys,time,json
from rad import Rad
cfg=dict(A=([0,.15,.45,1,1.9,3.2,5,7.5,11,16,24,36],11,4,10,(.35,14.)),B=([0,.12,.35,.8,1.5,2.6,4.2,6.5,10,15,22,32,46],11,6,11,(.25,18.)))[sys.argv[1]]
RN=Rad(*cfg);shorlib.R=RN
import s3lib,s4lib;s3lib.R=RN;s4lib.R=RN
import s7lib;s7lib.R=RN
import s5lib;s5lib.R=RN
import scan2x as S
from scan2x import *
print('eps %.4f F0 %.4f F2 %.4f'%(RN.eps,RN.F0,RN.F2),'core -F',(-FPs).round(3).tolist())
Bq=RN.B[1][1];pr=RN.p
VQp=Bq.T@(V*pr);FQp=Bq.T@(RN.FP[1]@pr)
def opt(C0,kx,t,Ps,betas,it,z0=None):
    ns=C0[0].shape[0]-2;npq=C0[1].shape[0]-1;m0=FQp-t*VQp
    def withZ(z):
        C=[c.copy() for c in C0];Zs=z[:2*ns].reshape(2,ns);Zp=z[2*ns:]
        C[0][:2,2:]+=Zs;C[0][2:,:2]+=Zs.T;C[1][0,1:]+=Zp;C[1][1:,0]+=Zp
        m=m0-C[1][1:,0];C[1][1:,1:]-=np.outer(m,m)/kx;return C,m
    z=np.zeros(2*ns+npq) if z0 is None else z0
    for be in betas:
        def f(z):
            C,m=withZ(z);g=np.zeros_like(z);Es=[np.linalg.eigh(P.H(C)) for P in Ps];mn=min(e[0] for e,_ in Es);Zt=sum(np.exp(-be*(e-mn)).sum() for e,_ in Es)
            for P,(e,U) in zip(Ps,Es):
                w=np.exp(-be*(e-mn))/Zt;k=w>1e-14;rho=(U[:,k]*w[k])@U[:,k].T;G=P.grad(rho);g[:2*ns]+=2*G[0][:2,2:].ravel();g[2*ns:]+=2*G[1][0,1:]+2*(G[1][1:,1:]@m)/kx
            return -(mn-np.log(Zt)/be),-g
        r=so.minimize(f,z,jac=True,method='L-BFGS-B',options=dict(maxiter=it));z=r.x
    return withZ(z)[0],z
def run(t,mu,kx,ex,exact=False,betas=(100,400,1500),it=100):
    S.EX=tuple(ex)+(3,)*10
    C1=Cmat(RN,1.,t,mu,V);cp=C1[1][0,0];kap=cp-(RN.eps-t*RN.F0+mu)+kx
    C0=Cth(0.,0,t,mu,V,cp,C1[0][:2,:2]-kap*np.eye(2));Wm,B=S.modify(C0)
    for k in Pd: Pd[k].W=(W0[k] if exact else Wm[k])
    C,z=opt(C0,kx,t,[Pd['0'],Pd['1n']],betas,it)
    e={k:round(float(np.linalg.eigvalsh(P.H(C))[0]),4) for k,P in Pd.items()}
    out=dict(t=t,mu=mu,kx=kx,kap=round(float(kap),3),Ccore=np.round(np.diag(C0[0])[:2],3).tolist(),cp=round(float(cp),3),eig=e)
    if min(e.values())<=0:
        for k in Pd: Pd[k].W=W0[k]
        return out
    HI={k:np.linalg.inv(P.H(C)) for k,P in Pd.items()}
    for k in Pd: Pd[k].W=W0[k]
    cpo=Coup(Pd,C,0,t,V);cpo.HI=HI
    a=np.zeros(cpo.np_+cpo.ns);a[1:cpo.np_]=-(FQp-t*VQp)
    def cost(h):
        T=cpo.terms(h);c=0
        for k,x,A in T: y=x+(A@a if np.ndim(A) else 0);c+=y@cpo.HI[k]@y
        return .5*c
    hs=hsamples(0.,0,60);out['cost_fixed_a']=round(max(cost(h) for h in hs)+.5*RN.F0*t*t,4);out['cost_opt_a']=round(max(cpo.cost(h)[0] for h in hs)+.5*RN.F0*t*t,4)
    return out
if __name__=='__main__':
    ex=(8,8,7,6,5,4,4)
    for t,mu,kx in eval(sys.argv[2]):
        t0=time.time();print(json.dumps(run(t,mu,kx,ex)),round(time.time()-t0),flush=True)
