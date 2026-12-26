"""|m|>=3 : pointwise scalar bound.  G = (1-a)(6/r^2) - [(1-al)/(2|r-y|)+|al'|/4+al^2/(8a)] + pot + tau - K3 ,  al = field with al(y)=1 ; minimise over simple fields; prints min_r G per y"""
import rx;from rx import *;from fyl import *
from scipy.optimize import minimize
D=pickle.load(open(sys.argv[1],'rb'));T=CT(D);r=np.geomspace(.02,58,900)
def G(y,p):
    # al: 0 below t1*y, smoothstep up to 1 at y ; stays 1 ; a = free pointwise given al : maximise (1-a)6/r^2 - al^2/(8a)  -> a = al r/sqrt(48) (<=.97)
    t1=p[0];u=np.clip((r/y-t1)/(1-t1),0,1);al=u*u*(3-2*u);dal=6*u*(1-u)/(1-t1)/y;hi=p[1];v=np.clip((r/y-1)/hi,0,1);
    al=np.where(r>y,1-p[2]*v*v*(3-2*v),al);dal=np.where(r>y,-p[2]*6*v*(1-v)/hi/y,dal)
    a=np.clip(al*r/np.sqrt(80.),1e-9,.98);W=(1-al)/(2*np.maximum(np.abs(r-y),1e-12))+np.abs(dal)/4+al**2/(8*a);po=T.orb(r);K=po[0]**2/20+po[1]**2/20+3*po[2]**2/12
    return (1-a)*10/r**2-W+T.pot(r)/r+T.tau(r,y)-K
for y in list(YS)+[2.3,3.4,4.,4.8,6.,7.,8.5,11.,14.]:
    f=lambda p:-G(y,(np.clip(p[0],0,.98),max(p[1],.05),np.clip(p[2],0,1))).min();b=min((minimize(f,p0,method='Nelder-Mead',options=dict(maxfev=200)) for p0 in ((.3,1.,.5),(0.,3.,1.),(.6,.5,.9))),key=lambda o:o.fun);g=G(y,(np.clip(b.x[0],0,.98),max(b.x[1],.05),np.clip(b.x[2],0,1)));print('y %.3f'%y,'min %.4f'%-b.fun,'at r %.2f'%r[np.argmin(g)],b.x.round(2))
