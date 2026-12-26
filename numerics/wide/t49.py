import pickle,numpy as np,rx,cz
from rx import *
rx.CRU=2;rx.SPH=1;D=pickle.load(open('datl.pkl','rb'));T=CT(D);y=5.3;par=D['FLD'].get(y)
Rm=45.
def run(dw,nst,r0,R=45.):
    h=np.log(R/r0)/nst;of=((np.log(R)-np.log(y))/h)%1.;tg=np.log(R)-h*(np.arange(nst+1)+of-.25);r=np.exp(np.r_[tg,(tg[1:]+tg[:-1])/2]);M,A,K,B,dims,G=cz.build(T,y,13,0,r,par,dw=dw);X=B.copy();h=-h;o=[]
    f=lambda X,g:-r[g]*(M[g]+X@A[g]+(X@A[g]).T-(X*K[g])@X)
    for t in range(len(tg)-1):
        g=(t,nst+1+t,t+1);k1=f(X,g[0]);k2=f(X+h/2*k1,g[1]);k3=f(X+h/2*k2,g[1]);k4=f(X+h*k3,g[2]);X=X+h/6*(k1+2*k2+2*k3+k4);n=dims[0]+dims[1];S=X[:n,:n]*r[t+1];ev=np.linalg.eigvalsh(S);cx=np.linalg.eigvalsh(S[14:,14:]);o.append((r[t+1],ev[0],ev[-1],cx[0],cx[-1]))
    return np.array(o)
o=run(.01,8000,.05);print(o[::400].round(3)); j=np.abs(np.diff(o[:,1])).argmax();print(o[j-2:j+3])
