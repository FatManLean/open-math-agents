import pickle,numpy as np,rx,cz
from rx import *
rx.CRU=2;rx.SPH=1;D=pickle.load(open('datl.pkl','rb'));T=CT(D);y=5.3;par=D['FLD'].get(y);print(par)
r=np.geomspace(.05,12,8);print('field rx',[np.round(a,5) for a in rx.field(par,r)])
import fy
print('field fy',[np.round(a,5) for a in fy.fieldf(r,par)])
def tm(f,lo=-.05,hi=.06,it=7):
    if not f(lo): return -9
    for _ in range(it): t=(lo+hi)/2;lo,hi=(t,hi) if f(t) else (lo,t)
    return lo
for p in (None,par[:4],par): print(p,'rx',tm(lambda t:rx.ric(T,y,13,0,t,p)[0]),'cz',tm(lambda t:cz.ric(T,y,13,0,p,dw=t)[0]))
