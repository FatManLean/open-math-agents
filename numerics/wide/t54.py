import pickle,numpy as np,rx,cz
from rx import *
rx.CRU=2;rx.SPH=1;D=pickle.load(open('datl.pkl','rb'));T=CT(D);y=2.15;R=45.;nst=3000;r0=.05
h=np.log(R/r0)/nst;of=((np.log(R)-np.log(y))/h)%1.;tg=np.log(R)-h*(np.arange(nst+1)+of-.25);r=np.exp(np.r_[tg,(tg[1:]+tg[:-1])/2]);M,A,K,B,(nc,ne,ns),G=cz.build(T,y,13,0,r,None,dw=-.02);X=B.copy();h=-h;f=lambda X,g:-r[g]*(M[g]+X@A[g]+(X@A[g]).T-(X*K[g])@X)
for t in range(len(tg)-1):
    g=(t,nst+1+t,t+1);k1=f(X,g[0]);k2=f(X+h/2*k1,g[1]);k3=f(X+h/2*k2,g[1]);k4=f(X+h*k3,g[2]);X=X+h/6*(k1+2*k2+2*k3+k4)
    if t%300==0: S=X*r[t+1];print(round(r[t+1],3),np.linalg.eigvalsh(S[:nc,:nc])[[0,-1]].round(3),np.linalg.eigvalsh(S[nc:nc+ne,nc:nc+ne]).round(3),np.abs(S[:nc,nc:nc+ne]).max().round(3),np.abs(X[nc+ne:,nc+ne:]).max().round(2))
