"""interior point SDP for the separable bound: max t, C_l-K_l>=t on Q (l<=3), K+K-V>=0 (L=0, symmetric)"""
from kk1 import *
def ipm(tb,b,kn,z=None,maxt=300,mu1=1e-6,cl=None,show=True,obj=None):
    nk=len(kn);r=b.Q.r;w=b.Q.w;H=np.array([np.interp(r,kn,np.eye(nk)[i]) for i in range(nk)]);m=tb.m;L=tb.lm+1;n=tb.n;C=b.g.S.Cm;t0=time.time()
    # derivative matrices
    D1=[];D2=[]
    for l in range(len(C)):
        ll=l*(l+1)/(2*r*r);A=[-.5*(b.Q.G[l]*(H[i]*w))@b.Q.G[l].T for i in range(nk)]+[-(b.Q.U[l]*(ll*H[i]*w))@b.Q.U[l].T for i in range(nk)]+[-(b.Q.U[l]*(H[i]*w))@b.Q.U[l].T for i in range(nk)]+[-np.eye(len(C[l]))];D1.append(np.array(A))
    for l in range(L):
        ll=l*(l+1)/(2*tb.r**2);A=[tb.sym(.5*(tb.G*(tb.H[i]*tb.w))@tb.G.T) for i in range(nk)]+[tb.sym((tb.U*(ll*tb.H[i]*tb.w))@tb.U.T) for i in range(nk)]+[tb.sym((tb.U*(tb.H[i]*tb.w))@tb.U.T) for i in range(nk)];D2.append(np.array(A))
    nv=3*nk+1
    def ev(x,mu,der=True):
        a=x[:2*nk];c=np.r_[a-1e-3,1-a]
        if c.min()<=0: return (-np.inf,)
        val=x[-1]+mu*np.log(c).sum();g=np.zeros(nv);g[-1]=1;h=np.zeros((nv,nv))
        if der: g[:2*nk]+=mu*(1/(a-1e-3)-1/(1-a));h[np.arange(2*nk),np.arange(2*nk)]-=mu*(1/(a-1e-3)**2+1/(1-a)**2)
        for l in range(len(C)):
            M=C[l]+np.tensordot(x,D1[l],(0,0))
            try: F=np.linalg.cholesky(M)
            except np.linalg.LinAlgError: return (-np.inf,)
            val+=mu*2*np.log(np.diag(F)).sum()
            if der: Mi=np.linalg.inv(M);X=np.einsum('ab,ibc->iac',Mi,D1[l],optimize=True);g+=mu*np.einsum('iaa->i',X);h-=mu*np.einsum('iab,jba->ij',X,X,optimize=True)
        M=-tb.VV.copy()
        for l in range(L): M[l*m:(l+1)*m,l*m:(l+1)*m]+=np.tensordot(x[:-1],D2[l],(0,0))
        try: F=np.linalg.cholesky(M)
        except np.linalg.LinAlgError: return (-np.inf,)
        val+=mu*2*np.log(np.diag(F)).sum()
        if der:
            Mi=np.linalg.inv(M);k=3*nk
            Xs=[[None]*L for _ in range(L)]
            for l in range(L):
                g[:k]+=mu*np.einsum('iab,ba->i',D2[l],Mi[l*m:(l+1)*m,l*m:(l+1)*m],optimize=True)
                for l2 in range(L): Xs[l][l2]=np.matmul(D2[l],Mi[l*m:(l+1)*m,l2*m:(l2+1)*m])   # i,a(l),b(l2)
            for l in range(L):
                for l2 in range(L): h[:k,:k]-=mu*np.tensordot(Xs[l][l2].reshape(k,-1),Xs[l2][l].transpose(0,2,1).reshape(k,-1),(1,1))
            return val,g,h
        return (val,)
    if z is None: z=np.r_[np.clip(.5*kn,.02,.9),np.clip(.5*kn,.02,.9),1./kn+.2]
    while tb.low(*np.split(z,3))[0][0]<=1e-4: z=z.copy();z[2*nk:]*=1.2
    t=-1.
    while ev(np.r_[z,t],1e-3,False)[0]==-np.inf: t*=1.6
    x=np.r_[z,t];mu=1e-2 if cl is None else cl
    while True:
        for it in range(50):
            v,g,h=ev(x,mu);sc=1/np.sqrt(np.abs(np.diag(h)));d=sc*np.linalg.lstsq(-h*np.outer(sc,sc),sc*g,rcond=1e-13)[0];dec=g@d;s=1.
            while s>1e-8:
                if ev(x+s*d,mu,False)[0]>=v+.1*s*dec: break
                s*=.5
            x=x+s*d
            if dec<.3*mu or time.time()-t0>maxt: break
        if show: print('mu %.0e t %.5f it %d dec/mu %.2g %.0fs'%(mu,x[-1],it,dec/mu,time.time()-t0),flush=True)
        if mu<=mu1 or time.time()-t0>maxt: break
        mu*=.2
    return x
def report(kn,x):
    nk=len(kn);np.set_printoptions(precision=3,suppress=True,linewidth=200);print('r  ',kn);print('ar ',x[:nk]);print('as ',x[nk:2*nk]);print('W*r',x[2*nk:3*nk]*kn)
if __name__=='__main__':
    kn=np.array([.02,.06,.12,.2,.32,.5,.75,1.05,1.45,1.95,2.6,3.5,4.7,6.3,8.5,11.5,16.,24.]);b=YB(S.f,3.,lm=3,n=4,split=1);ed=np.array([.06,.15,.3,.55,.9,1.35,1.9,2.6,3.5,4.6,6.,8.,11.,15.,21.,30.]);z=None
    for lm in map(int,sys.argv[1].split(',')):
        tb=TB(kn,ed,lm);x=ipm(tb,b,kn,None,maxt=170);print('lmax',lm,'T = %.5f'%x[-1]);report(kn,x);z=x[:-1].copy();pickle.dump((kn,x),open('kk2_%d.pkl'%lm,'wb'))
