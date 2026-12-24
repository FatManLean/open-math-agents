from s5lib import *
from s5lib import R
import scipy.optimize as so
C1=Cmat(R,1.,.15,.18)
def mk(p):
    a0,a1,r0,pw=p
    return (lambda r:a0+(a1-a0)*r**pw/(r**pw+r0**pw)),(lambda r:(a1-a0)*pw*r**(pw-1)*r0**pw/(r**pw+r0**pw)**2)
def dq(p):
    K=Kbas(R,*mk(p));return [float(np.linalg.eigvalsh((c-k)[n:,n:])[0]) for c,k,n in zip(C1,K,(2,1,0,0,0))]
best=None
for p in [(.02,a1,r0,pw) for a1 in (.6,.8,1.) for r0 in (1,2,4,7) for pw in (1,1.5,2)]:
    d=dq(p);m=min(d)
    if best is None or m>best[0]: best=(m,p,d)
print(best)
f=lambda x:-min(dq((abs(x[0])+1e-3,x[1],abs(x[2])+.1,abs(x[3])+.8)))
x0=np.array(best[1]);x0[3]-=.8;r=so.minimize(f,x0,method='Nelder-Mead',options=dict(maxiter=400));p=(abs(r.x[0])+1e-3,r.x[1],abs(r.x[2])+.1,abs(r.x[3])+.8);print('opt',p,dq(p))
