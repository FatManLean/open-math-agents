import sys,pickle,numpy as np,rx
from ck2 import *
rx.CRU=2;rx.SPH=1;D_=pickle.load(open('datl.pkl','rb'));T=CT(D_);y,L,m,p,q,tt=float(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]),int(sys.argv[5]),float(sys.argv[6])
kw=dict(dw=1e-3,dchi=1e-4,ds=1e-3,dh=2e-5);ed=edges(y,1.22,30.,.01,[2.5**-j*.078125 for j in range(5)]);cen,hs,th,dims,Cs=sigma(T,y,.05,L,m,ed,p,q,kw);n=dims[0]+dims[1];i=np.argmin(abs(cen-tt));c,h,C=cen[i],hs[i],Cs[i]
o=check(T,y,.05,c,h,L,m,None,C[:,:,:n,:n],C[:,:,:n,n:],C[:,:,n:,n:],dims,dict(kw,th=th) if abs(c-1)<.002 else kw);np.set_printoptions(precision=1,linewidth=200)
D=o['D'];A=np.abs(D);print('cell',c,h);print('diag const',D[0,0].diagonal());print('sum over degrees (max over entries):');print(A.max((2,3))[:14,:8]);s=A.sum((0,1));s=s-np.diag(s.diagonal());print('off row sums',s.sum(1));print('off const only',(A[0,0]-np.diag(A[0,0].diagonal())).sum(1));print(s[:6,:14])
