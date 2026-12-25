"""fixed y: best local radial K with K - V/2 >= 0 on (a) L2, (b) with penalty beta*P on l=0,1.   C+tau-K >= t on Q"""
from sc2 import *
import sys
XK=[]
def sdp(iy,tau,beta,LM=6,maxt=200,refk=False,extra=0.):
    b=BB(iy);y=S.y[iy];r=b.Q.r;w=b.Q.w;k=b.ak[0]
    k=np.unique(np.r_[k,XK]);nk=len(k);H=np.array([np.interp(r,k,np.eye(nk)[i]) for i in range(nk)]);tv=np.interp(r,S.kn,tau@S.Hy[:,iy]);UR=S.f.U(np.maximum(b.rq,1e-6));UR[0]=0
    U,G=b.Q.U,b.Q.G;U2,G2=U[2],G[2];n=len(U2);L=LM+1;pr=[[np.where(r<S.f.rm,g(np.minimum(r,S.f.rm)),0) for g in ([S.f.S,S.f.S2] if a==0 else [S.f.p])] for a in (0,1)]
    D1=[];C1=[]
    for l in range(3):
        ll=l*(l+1)/(2*r*r);C1.append(.5*(G[l]*w)@G[l].T+(U[l]*((UR+tv+ll)*w))@U[l].T);D1.append(np.array([-.5*(G[l]*(H[i]*w))@G[l].T for i in range(nk)]+[-(U[l]*(ll*H[i]*w))@U[l].T for i in range(nk)]+[-(U[l]*(H[i]*w))@U[l].T for i in range(nk)]+[-np.eye(len(U[l]))]))
    VV=np.zeros((L*n,)*2);lo=np.minimum(r,y);hi=np.maximum(r,y);D2=[]
    for l in range(L):
        ll=l*(l+1)/(2*r*r);D2.append(np.array([.5*(G2*(H[i]*w))@G2.T for i in range(nk)]+[(U2*(ll*H[i]*w))@U2.T for i in range(nk)]+[(U2*(H[i]*w))@U2.T for i in range(nk)]))
        for l2 in range(L):
            v=sum(ck(l,q,l2,0)*lo**q/hi**(q+1) for q in range(abs(l-l2),l+l2+1,2));VV[l*n:(l+1)*n,l2*n:(l2+1)*n]=.5*(U2*(v*w))@U2.T
        if l<2 and beta:
            for p in pr[l]: z=U2@(w*p);VV[l*n:(l+1)*n,l*n:(l+1)*n]-=beta*np.outer(z,z)
    nv=3*nk+1;K=3*nk
    def ev(x,mu,der=True):
        a=x[:2*nk];c=np.r_[a-1e-3,1.0-a]
        if c.min()<=0: return (-np.inf,)
        val=x[-1]+mu*np.log(c).sum();g=np.zeros(nv);g[-1]=1;h=np.zeros((nv,nv))
        if der: g[:2*nk]+=mu*(1/(a-1e-3)-1/(1-a));ii=np.arange(2*nk);h[ii,ii]-=mu*(1/(a-1e-3)**2+1/(1-a)**2)
        for l in range(3):
            M=C1[l]+np.tensordot(x,D1[l],(0,0))
            try: F=np.linalg.cholesky(M)
            except np.linalg.LinAlgError: return (-np.inf,)
            val+=mu*2*np.log(np.diag(F)).sum()
            if der: X=np.matmul(np.linalg.inv(M),D1[l]);g+=mu*np.einsum('iaa->i',X);h-=mu*np.tensordot(X.reshape(nv,-1),X.transpose(0,2,1).reshape(nv,-1),(1,1))
        M=-VV.copy()
        for l in range(L): M[l*n:(l+1)*n,l*n:(l+1)*n]+=np.tensordot(x[:-1],D2[l],(0,0))
        try: F=np.linalg.cholesky(M)
        except np.linalg.LinAlgError: return (-np.inf,)
        val+=mu*2*np.log(np.diag(F)).sum()
        if der:
            Mi=np.linalg.inv(M);Xs=[[np.matmul(D2[l],Mi[l*n:(l+1)*n,l2*n:(l2+1)*n]) for l2 in range(L)] for l in range(L)]
            for l in range(L): g[:K]+=mu*np.einsum('iaa->i',Xs[l][l])
            for l in range(L):
                for l2 in range(l,L): h[:K,:K]-=(1 if l==l2 else 2)*mu*np.tensordot(Xs[l][l2].reshape(K,-1),Xs[l2][l].transpose(0,2,1).reshape(K,-1),(1,1)) if l==l2 else mu*(lambda T:T+T.T)(np.tensordot(Xs[l][l2].reshape(K,-1),Xs[l2][l].transpose(0,2,1).reshape(K,-1),(1,1)))
            return val,g,h
        return (val,)
    x=np.r_[np.clip(.5*k,.02,.9),np.clip(.5*k,.02,.9),1./k+.4,-5.];t0=time.time()
    while ev(x,1e-3,False)[0]==-np.inf: x[-1]*=1.7;x[2*nk:3*nk]*=1.1
    mu=1e-2
    while True:
        for it in range(40):
            v,g,h=ev(x,mu);sc=1/np.sqrt(np.abs(np.diag(h)));d=sc*np.linalg.lstsq(-h*np.outer(sc,sc),sc*g,rcond=1e-13)[0];dec=g@d;s=1.
            while s>1e-8 and not ev(x+s*d,mu,False)[0]>=v+.1*s*dec: s*=.5
            x=x+s*d
            if dec<.5*mu or time.time()-t0>maxt: break
        if mu<=2e-6 or time.time()-t0>maxt: break
        mu*=.15
    return x[-1],mu,time.time()-t0
def BB(iy):
    import richfe
    K0=richfe.KG.copy();richfe.KG=np.unique(np.r_[K0,XK]);R0=richfe.REL2.copy();richfe.REL2=R0
    y=S.y[iy];
    class B2(YB): pass
    k=np.sort(np.r_[K0[(K0<.2*y)|(K0>4*y)],R0*y]);allk=np.unique(np.r_[k,XK]);richfe.KG=allk;richfe.REL2=np.array([1.0]);old=(None,)
    # force the edges: KG filter keeps everything
    f0=richfe.YB.__init__
    src=allk/y;richfe.REL2=src;richfe.KG=np.array([1e9]);b=YB(S.f,y,lm=2,n=4);richfe.KG=K0;richfe.REL2=R0;return b
if __name__=='__main__':
    T2,o=pickle.load(open('sc2_4.5.pkl','rb'))
    for iy in map(int,sys.argv[1].split(',')):
        out=[]
        for xk in ([],[.75,1.05,1.3,1.5,1.9],[.5,.75,.95,1.15,1.3,1.4,1.5,1.75,1.9,2.2]): XK[:]=xk;a=sdp(iy,T2,0.,LM=5,maxt=130);out.append((round(float(a[0]),4),'%.0e'%a[1]));print('y %.2f'%S.y[iy],'extra core knots: none / 5 / 10',out,flush=True)
