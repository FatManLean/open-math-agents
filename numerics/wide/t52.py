import pickle,numpy as np,rx,cz
from rx import *
rx.CRU=2;rx.SPH=1;D=pickle.load(open('datl.pkl','rb'));T=CT(D);y=5.3;par=D['FLD'].get(y);R=45.
def path(which,dw,nst=3000,r0=.05,noex=False,par=par):
    h=np.log(R/r0)/nst;of=((np.log(R)-np.log(y))/h)%1.;tg=np.log(R)-h*(np.arange(nst+1)+of-.25);r=np.exp(np.r_[tg,(tg[1:]+tg[:-1])/2]);M,A,K,B,(nc,ne,ns),G=cz.build(T,y,13,0,r,par,dw=dw)
    if noex: M[:,:nc,nc:nc+ne]=0;M[:,nc:nc+ne,:nc]=0
    X=B.copy();h=-h;f=lambda X,g:-r[g]*(M[g]+X@A[g]+(X@A[g]).T-(X*K[g])@X);out=[]
    if which=='e':   # accumulators instead of fields
        L=[(0,0,1.,0),(0,0,1.,1),(0,1,1.,2),(1,1,1/3.,0),(1,1,1/3.,1),(1,0,1.,2),(1,2,.4,2)];po=T.orb(r);M2=M.copy();A2=A.copy();K2=K.copy();M2[:,nc:nc+ne,:]=0;M2[:,:,nc:nc+ne]=0;K2[:,nc:nc+ne]=0
        for i,(l,k,c,o) in enumerate(L):
            if noex: continue
            v=c*po[o]/r;M2[:,l,nc+i]-=v;M2[:,nc+i,l]-=v;A2[:,nc+i,l]=po[o];A2[:,nc+i,nc+i]=-k/r
        f=lambda X,g:-r[g]*(M2[g]+X@A2[g]+(X@A2[g]).T-(X*K2[g])@X)
    for t in range(len(tg)-1):
        g=(t,nst+1+t,t+1);k1=f(X,g[0]);k2=f(X+h/2*k1,g[1]);k3=f(X+h/2*k2,g[1]);k4=f(X+h*k3,g[2]);X=X+h/6*(k1+2*k2+2*k3+k4)
        if not np.isfinite(X).all() or np.abs(X[:nc,:nc]).max()*r[t+1]>1e4: return 'FAIL at',r[t+1]
        out.append((r[t+1],X[0,0],X[1,1],np.linalg.eigvalsh(X[:nc,:nc])[0]*r[t+1]))
    return np.array(out)[::nst//8].round(4).tolist()
for ne_ in (True,False):
    for w in ('e','x'): print('noex' if ne_ else 'ex',w,path(w,.01,noex=ne_))
