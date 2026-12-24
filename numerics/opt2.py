import numpy as np, scipy.optimize as so, sys
import opt
from opt import scf
def run(ns,npp,x0,it=4):
    def split(x): z=np.exp(x); return [(0,v) for v in z[:ns]],[(1,v) for v in z[ns:]]
    def obj(x):
        try:
            z=np.exp(x)
            if min(abs(np.diff(np.sort(z[:ns]))/np.sort(z[:ns])[1:]).min(), abs(np.diff(np.sort(z[ns:]))/np.sort(z[ns:])[1:]).min())<.04: return 0
            return scf(*split(x),mode='anion',it=120)[0]
        except Exception: return 0
    x=np.log(x0)
    for _ in range(it): r=so.minimize(obj,x,method='Nelder-Mead',options=dict(maxiter=900,xatol=1e-4,fatol=1e-8)); x=r.x
    return np.exp(x),r.fun
for ns,npp,x0 in ((5,3,[1.6,2.8,5.5,8.6,13,1.0,2.4,5.5]),(5,4,[1.6,2.8,5.5,8.6,13,0.9,1.8,3.4,7.5]),(6,4,[1.3,2.2,3.6,6.5,8.8,14,0.9,1.8,3.4,7.5])):
    z,e=run(ns,npp,x0);print(ns,npp,round(e,6),z[:ns].round(3),z[ns:].round(3),flush=True)
