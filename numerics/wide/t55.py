import pickle,numpy as np,rx,cz
from rx import *
rx.CRU=2;rx.SPH=1;D=pickle.load(open('datl.pkl','rb'));T=CT(D);r=RG;p=T.orb(r);g=[f(r) for f in T.gf]
print('norms p',[(a*a*WG).sum()**.5 for a in p],'norms g',[(a*a*WG).sum()**.5 for a in g],'max',[np.abs(a).max() for a in g]);print('b',T.b)
import cc
s,d=cc.integ(T,.9,13,0,np.geomspace(40,.012,60)/.9,None,dict(dw=1e-3,dchi=1e-4,ds=0.))
for k in (0,20,30,40,50,59): print(np.round(np.diag(s[k])[21:],3))
