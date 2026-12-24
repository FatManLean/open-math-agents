"""Small exact sets only: continuous search over the kinetic weight a(r) and (t, mu); promising points re-checked on the larger grid B."""
import json,sys,time
import numpy as np
import exscan as E
lim=float(sys.argv[1]);rng=np.random.default_rng(int(sys.argv[2]));t0=time.time()
exs=[(4,4,3,1,0),(3,3,2,0,0),(3,3,1,0,0),(4,4,2,0,0),(3,3,2,1,0),(4,3,2,0,0),(2,2,1,0,0),(3,2,1,0,0),(3,2,0,0,0),(2,2,0,0,0)]
best={}
while time.time()-t0<lim:
    for ex in exs:
        b=best.get(ex)
        if b is None: kp,t,mu=(.02,1.,4,1),.135,.225
        else:
            w=b[5];kp=(max(.002,b[0][0]*np.exp(w*rng.normal())),b[0][1]*np.exp(w*rng.normal()),b[0][2]*np.exp(w*rng.normal()),1);t=max(0,b[1]+.1*w*rng.normal());mu=max(.13,b[2]+.1*w*rng.normal())
        try: e,c=E.run(ex,kp,t,mu,0.)
        except Exception as x: continue
        m=min(e.values());s=m if m<=0 else min(m,5*(.05-c))
        if b is None or s>b[3]:
            best[ex]=(kp,t,mu,s,time.time(),.4 if b is None else min(.5,b[5]*1.2))
            print(json.dumps(dict(ex=ex,kp=[round(float(x),4) for x in kp],t=round(float(t),3),mu=round(float(mu),3),eig=round(m,4),cost=None if c is None else round(float(c),4),sec=round(time.time()-t0))),flush=True)
        elif b is not None: best[ex]=b[:5]+(max(.05,b[5]*.93),)
