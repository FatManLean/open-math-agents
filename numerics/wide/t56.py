import numpy as np,pickle,rx,cz,cc
from rx import CT
from ck import *
rx.CRU=2;rx.SPH=1;D_=pickle.load(open('datl.pkl','rb'));T=CT(D_);y,L,m,p,q,d=.9,13,2,8,4,.05;kw=dict(dw=1e-3,dchi=1e-4,ds=1e-3,dh=2e-5)
x=np.cos(np.pi*(np.arange(p+1)+.5)/(p+1));xe=np.cos(np.pi*(np.arange(q+1)+.5)/(q+1));ratio=1.22
c,h=.0562,.099
for sub in (6,24):
    nodes=np.r_[1.,c*(1+h),c*(1+h*x)];nodes=np.r_[np.exp(np.linspace(np.log(3),np.log(c*(1+h)),30)),c*(1+h*x)]
    S=np.array([cc.integ(T,y*(1+d*e),L,m,nodes,None,kw,sub=sub)[0] for e in xe]);dims=(L-m+1,0,0)
    Q=S[:,30:30+p+1];Vx=np.linalg.inv(np.vander(x,p+1,increasing=True));Ve=np.linalg.inv(np.vander(xe,q+1,increasing=True));C=np.einsum('ab,cd,bdij->caij',Ve,Vx,Q);D,Sh=cellcheck(T,y,d,c,h,L,m,None,C,dims)
    print(sub,'const diag',D[0,0].diagonal()[:3],'sum abs rest',(np.abs(D).sum((0,1))-np.abs(D[0,0])).diagonal()[:3]);print(np.array2string(np.abs(D[:,:,0,0]),precision=1,max_line_width=200))
    print('rc*S',Sh[0,0].diagonal()[:5])
