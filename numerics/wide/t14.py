import sys;sys.argv=['x','gwo_a.pkl','0']
exec(open('t12.py').read().split("np.set_printoptions")[0])
def shp(p):
    r1,wd,aout,am=p
    def S(r): u=np.clip((r-r1)/wd,0,1);return u*u*(3-2*u)
    al=lambda r:S(r);dl=lambda r:np.where((r>r1)&(r<r1+wd),6*np.clip((r-r1)/wd,0,1)*(1-np.clip((r-r1)/wd,0,1))/wd,0.);a=lambda r:1e-4+aout*S(r)**am;return a,al,dl
def tmf(C,L,p,nst=500,it=7):
    f=shp(p);lo,hi=-.06,.06
    if not ricF(C,L,*f,shift=lo,nst=nst)[0]: return -9.+min(ricF(C,L,*f,shift=lo,nst=3)[4],0)
    for _ in range(it):
        m=(lo+hi)/2
        if ricF(C,L,*f,shift=m,nst=nst)[0]: lo=m
        else: hi=m
    return lo
from scipy.optimize import minimize as mz
for i in (19,20,21,22,23,24,25,26):
    C=RC(i);t0=time.time();out=[]
    for L in (8,12):
        best=(-99,)
        for p0 in ((1.5,2.5,.9,1.),(2.5,3.,.85,.7),(.45*C.y,.4*C.y,.9,1.)):
            f=lambda v:-tmf(C,L,v) if v[0]>.2 and v[1]>.3 and .3<v[2]<.98 and v[3]>.2 else 99.
            o=mz(f,p0,method='Nelder-Mead',options=dict(maxfev=40,xatol=.02,fatol=2e-4,initial_simplex=np.array([p0]+[np.array(p0)+np.diag([.4,.6,-.06,.3])[j] for j in range(4)])))
            if -o.fun>best[0]: best=(-o.fun,o.x.round(3))
        out.append((L,round(best[0],4),best[1]))
    print('y %.2f'%C.y,out,'%.0fs'%(time.time()-t0),flush=True)
