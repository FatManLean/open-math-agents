import sys,pickle,numpy as np,time,rx,cz,cc
from cm import *
from rx import CT
rx.CRU=2;rx.SPH=1;D=pickle.load(open('datm.pkl','rb'));T=CT(D);F=Funs(D)
y,L,m,tc,h=float(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),float(sys.argv[4]),float(sys.argv[5]);d=.05
t0=time.time();q=cellmats(F,y,d,tc,h,L,m);ls=list(range(m,L+1));_,_,_,_,dims,_=cz.build(T,y,L,m,np.array([1.]));o,eo,rF,eF=full(F,None,q,dims,ls,m);print('time %.2f'%(time.time()-t0),'errors M %.1e F %.1e'%(eo.max(),eF.max()),'G low',2*q[4][0][0,0]-np.abs(q[4][0]).sum(),'pen',q[4][1][:3],q[4][1][-3:]);n=dims[0]+dims[1]
for xi,eta in ((0,0),(.7,-.5),(-1,1)):
    r=y*(1+d*eta)*tc*(1+h*xi);M,A,K,B,_,G=cz.build(T,y*(1+d*eta),L,m,np.array([r]));px=xi**np.arange(o.shape[0]*1.);pe=eta**np.arange(o.shape[1]*1.);X=np.einsum('a,b,abij->ij',px,pe,o);D_=X-M[0,:n,:n]*r*r;print('diff M diag (penalty)',D_.diagonal()[[0,1,-1]],'off',np.abs(D_-np.diag(D_.diagonal())).max(),'F',np.abs(np.einsum('a,b,abij->ij',px,pe,rF)-A[0,n:,:n]*r).max() if dims[2] else 0,'pen true',)
