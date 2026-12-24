from s7lib import *
import time,sys
exec("def hsamples"+open('s7.py').read().split("def hsamples")[1].split("print('check")[0])
Pd={'0':Pair(R,0),'1n':Pair(R,1),'1u':Pair(R,1,par=1),'2':Pair(R,2)};rng=np.random.default_rng(int(sys.argv[1]));V=R.Y0;z=None
grid=eval(sys.argv[2]);t0=time.time()
for th,phi,t,mu in grid:
    if time.time()-t0>560: print('time');break
    hs=hsamples(th,phi,60);C1=Cmat(R,1.,t,mu,V);cp0,cs0=C1[1][0,0],C1[0][:2,:2]
    nu=min(min(nu_of(h,cs0,cp0,t,mu,V) for h in hs+hsamples(th,phi,300)),0)
    C0=Cth(th,phi,t,mu,V,cp0+nu,cs0+nu*np.eye(2));C,z=optC([Pd['0'],Pd['1n']],C0,z0=z,betas=(200,1200),it=80)
    mins={k:round(float(np.linalg.eigvalsh(P.H(C))[0]),4) for k,P in Pd.items()};cp=Coup(Pd,C,phi,t,V)
    cc=[cp.cost(h)[0] for h in hs];m=max(cc);cD=.5*R.F0*t*t;w=wh(th,phi)
    print(f'th={th:.2f} phi={phi} t={t} mu={mu} nu={nu:.4f} min {mins} coup {m:.4f} D {cD:.4f} TOTAL {m+cD:.4f} allowed {0.05+w:.4f} {"OK" if min(mins.values())>0 and m+cD<.05+w else "--"}',flush=True)
