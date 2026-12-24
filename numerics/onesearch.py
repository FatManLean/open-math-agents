"""Search for the single certificate.  python3 onesearch.py NAME SEED SECONDS EXACT(0/1) GRID ; resumes from onesearch_NAME.json"""
import sys,json,time,os
name,seed,lim,exact,grid=sys.argv[1],int(sys.argv[2]),float(sys.argv[3]),int(sys.argv[4]),sys.argv[5]
import shorlib
from rad import Rad
GR=dict(s=([0,.2,.6,1.4,2.8,5,8.5,14,24,36],9,3,8,(.35,12.)),A=([0,.15,.45,1,1.9,3.2,5,7.5,11,16,24,36],11,4,10,(.35,14.)))
RN=Rad(*GR[grid]);shorlib.R=RN
import s3lib,s4lib;s3lib.R=RN;s4lib.R=RN
import s7lib;s7lib.R=RN
import s5lib;s5lib.R=RN
import scan2x as S
from scan2x import *
r=RN.r;p2=RN.p**2;s22=RN.S[:,1]**2;s12=RN.S[:,0]**2
nz=lambda f:f/f.sum()
DB=[p2,nz(s22),nz(s12),nz(p2*r**2),nz(p2/r),nz(p2*r**4)]
YB=[RN.Y(0,f) for f in DB];DD=np.array([[f@y for y in YB] for f in DB])
Bq=RN.B[1][1];pr=RN.p;FQp=Bq.T@(RN.FP[1]@pr);ns=RN.B[0][1].shape[1];npq=Bq.shape[1]
def inner(C0,kx,VQp,Ps,z0,betas,it):
    m0=FQp-VQp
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
        rr=so.minimize(f,z,jac=True,method='L-BFGS-B',options=dict(maxiter=it));z=rr.x
    return withZ(z)[0],z
HS=hsamples(0.,0,40)
def evalx(x,z0,full=False):
    et=x[:len(DB)];mu,kx=x[-2],x[-1]
    if kx<.02: return dict(s=-9),z0
    VV=sum(a*y for a,y in zip(et,YB));Dc=.5*et@DD@et;VQp=Bq.T@(VV*pr)
    C1=Cmat(RN,1.,1.,mu,VV);cp=C1[1][0,0];kap=cp-(RN.eps-pr@(VV*pr)+mu)+kx
    C0=Cth(0.,0,1.,mu,VV,cp,C1[0][:2,:2]-kap*np.eye(2))
    if exact: Wm=W0
    else: Wm,_=S.modify(C0)
    for k in Pd: Pd[k].W=Wm[k]
    C,z=inner(C0,kx,VQp,[Pd['0'],Pd['1n']],z0,(300,1500),40 if not full else 150)
    e={k:float(np.linalg.eigvalsh(P.H(C))[0]) for k,P in Pd.items()};m=min(e.values())
    out=dict(s=m,eig={k:round(v,4) for k,v in e.items()},kap=round(float(kap),3),Dc=round(float(Dc),4),cost=None)
    if m>0:
        HI={k:np.linalg.inv(P.H(C)) for k,P in Pd.items()}
        for k in Pd: Pd[k].W=W0[k]
        co=Coup(Pd,C,0,1.,VV);co.HI=HI;a=np.zeros(co.np_+co.ns);a[1:co.np_]=-(FQp-VQp)
        def cost(h): return .5*sum((x_+(A@a if np.ndim(A) else 0))@co.HI[k]@(x_+(A@a if np.ndim(A) else 0)) for k,x_,A in co.terms(h))
        c=max(cost(h) for h in HS)+Dc;out['cost']=round(float(c),4);out['s']=float(min(m,5*(.05-c)) if c>=.05 else min(m,5*(.05-c)))
        if c>=.05: out['s']=float(min(0,.2*(.05-c)))
    for k in Pd: Pd[k].W=W0[k]
    return out,z
fn=f'onesearch_{name}.json';rng=np.random.default_rng(seed);t0=time.time()
if os.path.exists(fn): st=json.load(open(fn));best=np.array(st['x']);z=np.array(st['z']) if len(st['z'])==2*ns+npq else None
else: best=np.array([.133,0,0,0,0,0,.209,.3]);z=None
o,z=evalx(best,z);bs=o['s'];sig=np.array([.05,.05,.05,.05,.05,.05,.04,.06]);w=1.;print(name,'start',json.dumps(o),flush=True);n=0
while time.time()-t0<lim:
    mask=rng.random(8)<.5
    y=best+w*sig*rng.normal(size=8)*mask
    try: o,zz=evalx(y,z)
    except Exception as ex: continue
    n+=1
    if o['s']>bs:
        bs=o['s'];best=y;z=zz;w=min(2,w*1.3);json.dump(dict(x=best.tolist(),z=z.tolist(),out=o,exact=exact,grid=grid),open(fn+'.tmp','w'));os.replace(fn+'.tmp',fn)
        print(round(time.time()-t0),n,'s=%.4f'%bs,json.dumps(o),'x',best.round(3).tolist(),flush=True)
    else: w=max(.1,w*.97)
