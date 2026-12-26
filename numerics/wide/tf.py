"""tune the outer field per y"""
import sys;src=sys.argv[1];sys.argv=['x',src]
from tm import *;from scipy.optimize import minimize;from multiprocessing import Pool
def tm2(i,x,lo=-.06,hi=.06,it=9):
    s=jf.PS[i];tv=x@s.D4
    for _ in range(it):
        t=(lo+hi)/2;ok=True
        for m in (1,0):
            M,g=s.T(m,tv,t)
            if M is None: ok=False;break
            try: np.linalg.cholesky(M)
            except np.linalg.LinAlgError: ok=False;break
        lo,hi=(t,hi) if ok else (lo,t)
    return lo
TF={5.3:(4.197,2.435,.672,.883),6.4:(3.383,6.045,.69,.929),7.8:(5.213,3.388,.709,.436),9.5:(5.948,4.524,.766,.653),12.:(7.098,5.466,.84,.817),15.5:(8.442,7.287,.805,.897),20.:(7.559,12.413,.896,1.177),28.:(11.693,13.158,.864,1.188)}
def tune(i):
    s=jf.PS[i];y=s.y;best=[-9,None]
    def f(p):
        r1,wd,a0,am,r3,w3=p
        if r1<0 or wd<1 or not .3<a0<.98 or am<.2 or r3<r1 or w3<1.5: return 1.
        s.setfield(tuple(p));v=tm2(i,x)
        if v>best[0]: best[:]=[v,tuple(np.round(p,3))]
        return -v
    p_=TF[y];st=[np.r_[p_,p_[0]+.8*p_[1],8.]]
    for p0 in st:
        S0=np.array([p0]+[p0+d for d in np.diag([.8,.8,-.06,.3,2.,4.])]);minimize(f,p0,method='Nelder-Mead',options=dict(initial_simplex=S0,maxfev=80))
    return y,best
if __name__=='__main__':
    with Pool(2) as P:
        for r in P.imap_unordered(tune,[26,25,24,23,22,21,20,19]): print(r,time.strftime('%H:%M'),flush=True)
