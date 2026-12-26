import pickle,numpy as np,rx,cz
from rx import *
rx.CRU=2;rx.SPH=1;D=pickle.load(open('datl.pkl','rb'));T=CT(D);y=5.3;par=D['FLD'].get(y)
for t in (.002,.005,.01,.02):
    a=rx.ric(T,y,13,0,t,par);b=cz.ric(T,y,13,0,par,dw=t);print(t,a[0],a[1] if not a[0] else '',b[0],b[1:] if not b[0] else '')
r=np.geomspace(.01,60,4000);G=cz.build(T,y,13,0,r,par)[5];i=G.argmin();print('G min',G.min(),r[i])
for ns in (2400,6000): print(ns,rx.ric(T,y,13,0,.01,par,nst=ns)[0],cz.ric(T,y,13,0,par,dw=.01,nst=ns)[0])
