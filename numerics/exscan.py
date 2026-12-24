"""How small can the exactly treated orbital set be?  One line per configuration, theta=0 (the tightest direction so far)."""
import shorlib,sys,time,json,os
from rad import Rad
cfg=([0,.15,.45,1,1.9,3.2,5,7.5,11,16,24,36],11,4,10,(.35,14.))
RN=Rad(*cfg);shorlib.R=RN
import s3lib,s4lib;s3lib.R=RN;s4lib.R=RN
import s7lib;s7lib.R=RN
import s5lib;s5lib.R=RN
import scan2x as S
from scan2x import *
from s5lib import Kbas
def run(ex,kp,t,mu,nu,th=0.):
    S.EX=tuple(ex)+(0,)*10
    ka=lambda r:kp[0]+(kp[1]-kp[0])*r/(r+kp[2]);kd=lambda r:(kp[1]-kp[0])*kp[2]/(r+kp[2])**2
    S.K=Kbas(RN,ka,kd)
    C1=Cmat(RN,1.,t,mu,V);C0=Cth(th,0,t,mu,V,C1[1][0,0]+nu,C1[0][:2,:2]+nu*np.eye(2));Wm,B=S.modify(C0)
    for k in Pd: Pd[k].W=Wm[k]
    C,z=optC([Pd['0']],C0,z0=None,betas=(100,400,1500),it=80)
    e={k:float(np.linalg.eigvalsh(P.H(C))[0]) for k,P in Pd.items()}
    if min(e.values())<=0:
        for k in Pd: Pd[k].W=W0[k]
        return e,None
    HI={k:np.linalg.inv(P.H(C)) for k,P in Pd.items()}
    for k in Pd: Pd[k].W=W0[k]
    cp=Coup(Pd,C,0,t,V);cp.HI=HI;c=max(cp.cost(h)[0] for h in hsamples(th,0,30))
    return e,c+.5*RN.F0*t*t
if __name__=='__main__':
    lim=float(sys.argv[1]);t0=time.time();rng=np.random.default_rng(int(sys.argv[2]))
    exs=[(8,8,7,6,5),(6,6,5,4,3),(5,5,4,3,2),(5,5,4,2,0),(4,4,3,2,1),(4,4,3,1,0),(4,3,2,1,0),(3,3,2,1,0),(3,3,2,0,0),(3,3,1,0,0),(2,2,1,0,0)]
    best={}
    kps=[(.02,1.,4,1),(.02,1.,2,1),(.05,1.,4,1),(.02,2.,6,1),(.01,.6,2,1),(.05,2.,8,1),(.1,1.5,6,1)]
    while time.time()-t0<lim:
        for ex in exs:
            b=best.get(ex)
            if b is None: kp,t,mu,nu=kps[0],.15,.2,0.
            elif rng.random()<.5: kp=kps[rng.integers(len(kps))];t,mu,nu=b[1:4]
            else: kp=b[0];t,mu,nu=max(0,b[1]+.04*rng.normal()),max(.13,b[2]+.04*rng.normal()),0.
            try: e,c=run(ex,kp,t,mu,nu)
            except Exception as x: print('err',ex,repr(x)[:120],flush=True);continue
            m=min(e.values());s=m if m<=0 else min(m,5*(.05-c))
            if b is None or s>b[4]:
                best[ex]=(kp,t,mu,nu,s)
                print(json.dumps(dict(ex=ex,kp=kp,t=round(t,3),mu=round(mu,3),eig=round(m,4),cost=None if c is None else round(c,4),sec=round(time.time()-t0))),flush=True)
