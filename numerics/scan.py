"""python3 scan.py 'thetas' 'phis' t0 mu0 : optimise (t,mu,Z) per (theta,phi), maximise min(eig, 3*(allowed-total))"""
from s7lib import *
import time,sys,json
exec("def hsamples"+open('s7.py').read().split("def hsamples")[1].split("print('check")[0])
Pd={'0':Pair(R,0),'1n':Pair(R,1),'1u':Pair(R,1,par=1),'2':Pair(R,2)};rng=np.random.default_rng(7);V=R.Y0;Z={}
def numin(th,phi,cs0,cp0,t,mu,n):
    b=min(((nu_of(h,cs0,cp0,t,mu,V),i,h) for i,h in enumerate(hsamples(th,phi,n))),key=lambda x:x[0]);
    if n>100 and th>0: # local refinement
        f=lambda x:nu_of(mkh(th,phi,(x[:6]+1j*x[6:12]).reshape(3,2),x[12:14]+1j*x[14:16]),cs0,cp0,t,mu,V)
        for h in sorted(hsamples(th,phi,40),key=lambda h:nu_of(h,cs0,cp0,t,mu,V))[:3]:
            x0=np.r_[h[2:].real.ravel(),h[2:].imag.ravel(),(h[0]+h[1]).real,(h[0]+h[1]).imag]+1e-3*rng.normal(size=16);r=so.minimize(f,x0,method='Powell',options=dict(maxiter=15));b=min(b,(r.fun,-1,None),key=lambda x:x[0])
    return min(b[0],0)
def trial(th,phi,t,mu,full=False):
    C1=Cmat(R,1.,t,mu,V);cp0,cs0=C1[1][0,0],C1[0][:2,:2];nu=numin(th,phi,cs0,cp0,t,mu,300 if full else 20)
    C0=Cth(th,phi,t,mu,V,cp0+nu,cs0+nu*np.eye(2));C,z=optC([Pd['0']],C0,z0=Z.get('z'),betas=(300,1500) if not full else (300,1500,5000),it=60 if not full else 150);Z['z']=z
    e=np.linalg.eigvalsh(Pd['0'].H(C))[0]
    if full: e=min(np.linalg.eigvalsh(P.H(C))[0] for P in Pd.values())
    if e<=0: return e,9,0,nu
    cp=Coup(Pd,C,phi,t,V);c=max(cp.cost(h)[0] for h in hsamples(th,phi,150 if full else 4));return e,c,.5*R.F0*t*t,nu
t0=time.time();x=[float(sys.argv[3]),float(sys.argv[4])];lim=float(sys.argv[5])
for th in eval(sys.argv[1]):
  for phi in eval(sys.argv[2]):
    al=.05+wh(th,phi);sc=lambda r:r[0] if r[0]<=0 else min(r[0],3*(al-r[1]-r[2]))
    cur=(sc(trial(th,phi,*x)),list(x));st=[.03,.03]
    for it in range(7):
        imp=False
        for d in ((st[0],0),(-st[0],0),(0,st[1]),(0,-st[1])):
            y=[cur[1][0]+d[0],cur[1][1]+d[1]]
            if y[1]<.13: continue
            s=sc(trial(th,phi,*y))
            if s>cur[0]+1e-4: cur=(s,y);imp=True;break
        if not imp: st=[a/2 for a in st]
        if st[0]<.005: break
    x=cur[1];r=trial(th,phi,*x,full=True)
    print(json.dumps(dict(th=round(th,3),phi=phi,t=round(x[0],3),mu=round(x[1],3),nu=round(r[3],4),eig=round(float(r[0]),4),coup=round(float(r[1]),4),D=round(r[2],4),total=round(float(r[1]+r[2]),4),allowed=round(al,4),ok=bool(r[0]>0 and r[1]+r[2]<al))),flush=True)
    if time.time()-t0>lim: sys.exit()
