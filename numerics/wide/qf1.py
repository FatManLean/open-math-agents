"""fixed y, full fibre: best local radial K (ar,as,W; optionally W_l for l=0,1,>=2) with K>=V/2 on L2, C+tau-K>=t"""
from fs1 import *
def sdp(iy,x,LM=5,maxt=150,sep=0):
    b=BB[iy];y=YS[iy];r=b.Q.r;w=b.Q.w;k=QS[iy].k;nk=len(k);H=QS[iy].H;tv=(unp(x)@HY[:,iy])@HT[iy];U2,G2=b.FU,b.FG;n=len(U2);L=LM+1;nw=3 if sep else 1;K=(2+nw)*nk;nv=K+1
    D1=[];C1=[];D2=[];VV=np.zeros((L*n,)*2);lo=np.minimum(r,y);hi=np.maximum(r,y);Z0=np.zeros((n,n))
    kin=[.5*(G2*(H[i]*w))@G2.T for i in range(nk)];pt=[(U2*(H[i]*w))@U2.T for i in range(nk)];cf_=[(U2*(H[i]*w/(2*r*r)))@U2.T for i in range(nk)];pw=[(U2*(lo**q/hi**(q+1)*w))@U2.T for q in range(2*LM+1)]
    for l in range(L):
        c=min(l,2) if sep else 0;D=np.array(kin+[l*(l+1)*z for z in cf_]+sum([[p if j==c else Z0 for p in pt] for j in range(nw)],[]));D2.append(D)
        if l<3: C1.append(b.Cl[l]+(U2*(tv*w))@U2.T);D1.append(np.concatenate([-D,-np.eye(n)[None]]))
        for l2 in range(L):
            VV[l*n:(l+1)*n,l2*n:(l2+1)*n]=.5*sum(ck(l,q,l2,0)*pw[q] for q in range(abs(l-l2),l+l2+1,2))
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
        M=-VV
        M=M.copy()
        for l in range(L): M[l*n:(l+1)*n,l*n:(l+1)*n]+=np.tensordot(x[:-1],D2[l],(0,0))
        try: F=np.linalg.cholesky(M)
        except np.linalg.LinAlgError: return (-np.inf,)
        val+=mu*2*np.log(np.diag(F)).sum()
        if der:
            Mi=np.linalg.inv(M);Xs=[[np.matmul(D2[l],Mi[l*n:(l+1)*n,l2*n:(l2+1)*n]) for l2 in range(L)] for l in range(L)]
            for l in range(L): g[:K]+=mu*np.einsum('iaa->i',Xs[l][l])
            for l in range(L):
                for l2 in range(l,L):
                    T=np.tensordot(Xs[l][l2].reshape(K,-1),Xs[l2][l].transpose(0,2,1).reshape(K,-1),(1,1));h[:K,:K]-=mu*(T if l==l2 else T+T.T)
            return val,g,h
        return (val,)
    x=np.r_[np.clip(.5*k,.02,.9),np.clip(.5*k,.02,.9),np.tile(1./k+.4,nw),-5.];t0=time.time()
    while ev(x,1e-3,False)[0]==-np.inf: x[-1]*=1.7;x[2*nk:K]*=1.1
    mu=1e-2
    while True:
        for it in range(40):
            v,g,h=ev(x,mu);sc=1/np.sqrt(np.abs(np.diag(h)));d=sc*np.linalg.lstsq(-h*np.outer(sc,sc),sc*g,rcond=1e-13)[0];dec=g@d;s=1.
            while s>1e-8 and not ev(x+s*d,mu,False)[0]>=v+.1*s*dec: s*=.5
            x=x+s*d
            if dec<.5*mu or time.time()-t0>maxt: break
        if mu<=2e-6 or time.time()-t0>maxt: break
        mu*=.15
    return x[-1],mu
if __name__=='__main__':
    for y in map(float,sys.argv[3].split(',')):
        iy=int(np.argmin(abs(YS-y)));tv=(unp(X_)@HY[:,iy])@HT[iy];ex=low(cf,BB[iy],YS[iy],tv,5,(0,))[0];a=sdp(iy,X_);c=sdp(iy,X_,sep=1);print('y %.2f'%YS[iy],'exact %.4f'%ex,'K radial %.4f (%.0e)'%a,'with W_l %.4f (%.0e)'%c,flush=True)
