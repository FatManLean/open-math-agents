import pickle,numpy as np,rx,cz
from rx import *
rx.CRU=2;rx.SPH=1;D=pickle.load(open('datl.pkl','rb'));T=CT(D);y=5.3;par=D['FLD'].get(y)
Rm=45.;nst=6000;r0=2e-5;h=np.log(Rm/r0)/nst;of=((np.log(Rm)-np.log(y))/h)%1.;tg=np.log(Rm)-h*(np.arange(nst+1)+of-.25);r=np.exp(np.r_[tg,(tg[1:]+tg[:-1])/2]);M,A,K,B,dims,G=cz.build(T,y,13,0,r,par,dw=.01);X=B.copy()
f=lambda X,g:-r[g]*(M[g]+X@A[g]+(X@A[g]).T-(X*K[g])@X);h=-h;mx=[]
for t in range(len(tg)-1):
    g=(t,nst+1+t,t+1);k1=f(X,g[0]);k2=f(X+h/2*k1,g[1]);k3=f(X+h/2*k2,g[1]);k4=f(X+h*k3,g[2]);X=X+h/6*(k1+2*k2+2*k3+k4);nc=dims[0];e=np.linalg.eigvalsh(X[:nc,:nc])*r[t+1];mx.append((r[t+1],e[0],e[-1],np.abs(X[nc:]).max()))
mx=np.array(mx);print(mx[::400].round(3));print('largest',mx[np.abs(mx[:,1:3]).max(1).argsort()[-5:]])
