from s3lib import *
from s3lib import R
def avec(P): # matrix A: columns = pair vectors |q_i p;L>+|p q_i;L> for basis i of l=1 channel (i=0 is 2p itself)
    n=P.bas[1].shape[1];A=np.zeros((P.off[-1],n))
    if (1,1) in P.ch:
        k=P.off[P.ch.index((1,1))]
        for i in range(n): A[k+i*n+0,i]+=1;A[k+0*n+i,i]+=1
    return A
def weights(h): # h 3x2 complex (cartesian p, spin) -> w_{LS}
    h=h/np.linalg.norm(h);w={}
    T=np.einsum('is,jt->ijst',h,h.conj());sg=[np.eye(2),np.array([[0,1],[1,0]]),np.array([[0,-1j],[1j,0]]),np.diag([1,-1])]
    for S in (0,1):
        w0=w1=w2=0
        for s in ([0] if S==0 else [1,2,3]):
            M=np.einsum('ijst,ts->ij',T,sg[s])/np.sqrt(2);tr=np.trace(M)/3;a=(M-M.T)/2;b=(M+M.T)/2-tr*np.eye(3)
            w0+=3*abs(tr)**2;w1+=np.linalg.norm(a)**2;w2+=np.linalg.norm(b)**2
        w[0,S],w[1,S],w[2,S]=w0,w1,w2
    return w
def coupling(R,Ps,C,t,V,hs,rng=None):
    HI=[np.linalg.inv(P.H(C)) for P in Ps]
    # quadratic form in a for weights w: cost(a)= sum_c w_c/2 (x_c+A a)^T Hi (x_c+A a) , 00 channel separately
    items=[]
    for P,Hi in zip(Ps,HI):
        A=avec(P);x0,x1=xis(P)
        if P.L==0:
            l0=lam00(P,t,V);items.append(((0,0),l0,-A/np.sqrt(6),Hi,True))
            items.append(((0,1),x1,A,Hi,False))
        elif np.abs(A).max()>0:
            items.append(((P.L,0),x0,A,Hi,False));items.append(((P.L,1),x1,A,Hi,False))
    def quad(w):
        n=items[0][2].shape[1];Q=np.zeros((n,n));b=np.zeros(n);c=0
        for k,x,A,Hi,fix in items:
            ww=1 if fix else w[k];Q+=ww*A.T@Hi@A;b+=ww*A.T@Hi@x;c+=ww*x@Hi@x
        return Q,b,c
    w0=weights(hs[0]);Q,b,c=quad(w0);a=-np.linalg.lstsq(Q,b,rcond=1e-10)[0]
    out=[]
    for h in hs: Q,b,c=quad(weights(h));out.append(.5*(c+2*a@b+a@Q@a))
    parts={k:.5*(x+A@a)@Hi@(x+A@a) for k,x,A,Hi,f in items}
    return np.array(out),parts,a
if __name__=='__main__':
    rng=np.random.default_rng(0)
    hs=[np.array([[0,0],[0,0],[0,1.]]),np.array([[0,1],[0,1j],[0,0]]),np.array([[1,0],[0,1j],[0,0]]),np.array([[1,0],[0,1],[0,0]]),np.array([[1,1j],[1j,-1],[0,0]]),np.array([[1,0],[1j,0],[0,1.4]])]+[rng.normal(size=(3,2))+1j*rng.normal(size=(3,2)) for _ in range(300)]+[rng.normal(size=(3,2)) for _ in range(100)]
    Ps=[Pair(R,0),Pair(R,1,par=1),Pair(R,2)]
    zz={}
    for t,mu in ((.1,.17),(.15,.17),(.15,.19),(.2,.2)):
        m,z,ev,C=optimize(R,[Ps[0]],1.,t,mu,betas=(100,400,1500));zz[t,mu]=(m,z)
        o,parts,a=coupling(R,Ps,C,t,R.Y0,hs);cD=.5*R.F0*t*t
        print(f't={t} mu={mu} min {m:.4f} parts { {k:round(v,4) for k,v in parts.items()} } coupling p0dn {o[0]:.4f} max {o.max():.4f} costD {cD:.4f} TOTAL {o.max()+cD:.4f} (budget .0500)',flush=True)
    pickle.dump(zz,open('s4.pkl','wb'))
