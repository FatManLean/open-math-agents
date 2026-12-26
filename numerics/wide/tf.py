"""tune the outer field per y"""
import sys;src=sys.argv[1];sys.argv=['x',src]
from tm import *;from scipy.optimize import minimize;from multiprocessing import Pool
def tm2(i,x,lo=-.2,hi=.2,it=10):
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
TF=dict(FLD)
def tune(i):
    s=jf.PS[i];y=s.y;best=[-9,None]
    def f(p):
        r1,wd,a0,am,r3,w3,r4,w4=p
        if r1<0 or wd<1 or not .3<a0<.98 or am<.2 or r3<r1 or w3<1.5 or r4<1.05*y or w4<.2*y: return 1.
        s.setfield(tuple(p));v=tm2(i,x)
        if v>best[0]: best[:]=[v,tuple(np.round(p,3))]
        return -v
    p_=TF[y];st=[np.array(p_)]
    for p0 in st:
        S0=np.array([p0]+[p0+d for d in np.diag([.8,.8,-.06,.3,2.,4.,.2*y,.3*y])]);minimize(f,p0,method='Nelder-Mead',options=dict(initial_simplex=S0,maxfev=110))
    return y,best
if __name__=='__main__':
    with Pool(2) as P:
        for r in P.imap_unordered(tune,[int(a) for a in os.environ['IDX'].split(',')]): print(r,time.strftime('%H:%M'),flush=True)
