from s7lib import *
import time,sys
exec("def hsamples"+open('s7.py').read().split("def hsamples")[1].split("print('check")[0])
Pd={'0':Pair(R,0),'1n':Pair(R,1),'1u':Pair(R,1,par=1),'2':Pair(R,2)};rng=np.random.default_rng(3)
rs2=S0[:,1]**2;Vs={'p':R.Y0,'ps':.75*R.Y0+.25*R.Y(0,rs2)}
def Deta(k): f=p*p if k=='p' else .75*p*p+.25*rs2;return f@R.Y(0,f)
zlast={}
def trial(th,phi,t,mu,k,full=False):
    V=Vs[k];C1=Cmat(R,1.,t,mu,V);cp0,cs0=C1[1][0,0],C1[0][:2,:2]
    nu=min(min(nu_of(h,cs0,cp0,t,mu,V) for h in hsamples(th,phi,80)),0)
    C0=Cth(th,phi,t,mu,V,cp0+nu,cs0+nu*np.eye(2));C,z=optC([Pd['0']],C0,z0=zlast.get(th),betas=(300,1500),it=60);zlast[th]=z
    e,U=np.linalg.eigh(Pd['0'].H(C));cp=Coup(Pd,C,phi,t,V) if e[0]>-1 else None
    c=max(cp.cost(h)[0] for h in hsamples(th,phi,10));return e[:3],c,.5*Deta(k)*t*t,nu
t0=time.time()
for th in eval(sys.argv[1]):
    best=None;x=[float(sys.argv[2]),float(sys.argv[3])];k=sys.argv[4]
    step=[.05,.02];cur=None
    def score(r,th): e,c,D,nu=r;return e[0] if c>0 and c+D<.05+wh(th,0)-.01 else -9
    cur=(score(trial(th,0,*x,k),th),x)
    for it in range(8):
        imp=False
        for d in ((step[0],0),(-step[0],0),(0,step[1]),(0,-step[1])):
            y=[cur[1][0]+d[0],cur[1][1]+d[1]];r=trial(th,0,*y,k);s=score(r,th)
            if s>cur[0]+1e-4: cur=(s,y);imp=True;rb=r
        if not imp: step=[step[0]/2,step[1]/2]
        if step[1]<.005 or time.time()-t0>560: break
    r=trial(th,0,*cur[1],k);print(f'th={th} eta={k} best t,mu={np.round(cur[1],3)} eig {np.round(r[0],4)} coup {r[1]:.4f} D {r[2]:.4f} total {r[1]+r[2]:.4f} allowed {.05+wh(th,0):.4f} nu {r[3]:.4f} {time.time()-t0:.0f}s',flush=True)
    if time.time()-t0>560: break
