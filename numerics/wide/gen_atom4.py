"""Single-certificate test for a general halogen (F: Z=9, Cl: Z=17).  Radial HF for the average of the np^5 configuration, then condition (S'')."""
import numpy as np,scipy.optimize as so,sys,json,time,os
from hf import lobatto
from functools import lru_cache
from sympy.physics.wigner import wigner_3j,wigner_6j
from sympy.physics.quantum.cg import CG
@lru_cache(None)
def c3(a,k,b): return float(wigner_3j(a,k,b,0,0,0)**2)
@lru_cache(None)
def ang(l1,l2,m1,m2,L,k):
    a=float(wigner_3j(l1,k,m1,0,0,0)*wigner_3j(l2,k,m2,0,0,0));return 0. if a==0 else (-1)**(L+k)*np.sqrt((2*l1+1)*(2*l2+1)*(2*m1+1)*(2*m2+1))*a*float(wigner_6j(l1,l2,L,m2,m1,k))
@lru_cache(None)
def aL(l1,l2,L): return np.sqrt((2*l1+1)*(2*l2+1)/(4*np.pi*(2*L+1)))*float(CG(l1,0,l2,0,L,0).doit())
class At:
    def __init__(s,Z,nsocc,npocc,edges,n,lmax,nb,zr):
        s.Z=Z;x,w,D=lobatto(n);ne=len(edges)-1;N=ne*(n-1)+1;r=np.zeros(N);W=np.zeros(N);T=np.zeros((N,N))
        for e in range(ne):
            a,b=edges[e],edges[e+1];h=(b-a)/2;i=np.arange(n)+e*(n-1);r[i]=a+h*(x+1);W[i]+=h*w;T[np.ix_(i,i)]+=D.T@np.diag(w)@D/h
        q=np.sqrt(W);T/=np.outer(q,q);k=slice(1,N-1);s.r=r[k];s.sw=np.sqrt(W[k]);s.T=T[k,k];s.R=r[-1];s.N=len(s.r);s.lmax=lmax
        s.G=[(2*l+1)*np.linalg.inv(s.T+np.diag(l*(l+1)/s.r**2))/np.outer(s.r*s.sw,s.r*s.sw)+np.outer(s.r**l,s.r**l)/s.R**(2*l+1) for l in range(2*lmax+1)]
        s.h=[.5*s.T+np.diag(l*(l+1)/(2*s.r**2)-Z/s.r) for l in range(lmax+1)];s.Y=lambda k,f:s.G[k]@f
        # SCF: valence np occupied by 5/6 in density and with average-of-configuration exchange (occupation f=5/6 everywhere, self pair 4/5)
        S=np.linalg.eigh(s.h[0]+np.diag(.7*Z/s.r*(1-np.exp(-s.r*2))))[1][:,:nsocc];Pp=np.linalg.eigh(s.h[1]+np.diag(.7*Z/s.r*(1-np.exp(-s.r*2))))[1][:,:npocc];mix=None
        occp=np.ones(npocc);occp[-1]=5/6
        def fock(S,Pp,occp,avg):
            V=2*s.Y(0,(S**2).sum(1))+6*s.Y(0,(Pp**2)@occp);F=[]
            for l in range(lmax+1):
                K=np.zeros((s.N,s.N))
                for j in range(nsocc): K+=np.outer(S[:,j],S[:,j])*s.G[l]/(2*l+1)
                for j in range(npocc):
                    for kk in range(abs(l-1),l+2,2): K+=occp[j]*3*np.outer(Pp[:,j],Pp[:,j])*s.G[kk]*c3(l,kk,1)
                F.append(s.h[l]+np.diag(V)-K)
            if avg: # open shell acting on itself: 4/5 of a full shell instead of 5/6
                u=Pp[:,-1];K=sum(3*np.outer(u,u)*s.G[kk]*c3(1,kk,1) for kk in (0,2));d=np.diag(6*s.Y(0,u*u))-K
                Fo=F[1]-d/30
                return V,F,Fo
            return V,F
        for it in range(120):
            V,F,Fo=fock(S,Pp,occp,True);S2=np.linalg.eigh(F[0])[1][:,:nsocc]
            if npocc>1:
                C2=np.linalg.eigh(F[1])[1][:,:npocc-1];Pj=np.eye(s.N)-C2@C2.T;e,U=np.linalg.eigh(Pj@Fo@Pj+1e3*C2@C2.T);P2=np.concatenate([C2,U[:,:1]],1)
            else: P2=np.linalg.eigh(Fo)[1][:,:1]
            def al(A,B): return B*np.sign((A*B).sum(0))
            S2,P2=al(S,S2),al(Pp,P2);d=np.abs(S2-S).max()+np.abs(P2-Pp).max();S=np.linalg.qr(.5*S+.5*S2)[0];Pp=np.linalg.qr(.5*Pp+.5*P2)[0];S,Pp=al(S2,S),al(P2,Pp)
            if d<1e-9: break
        s.S,s.Pp,s.p=S,Pp,Pp[:,-1];s.V0,s.FP=fock(S,Pp,np.ones(npocc),False)
        p2=s.p**2;s.Y0=s.Y(0,p2);s.Y2=s.Y(2,p2);s.F0=p2@s.Y0;s.F2=p2@s.Y2;s.U=s.Y0+.4*s.Y2;s.eps=s.p@s.FP[1]@s.p
        rs=(S**2).sum(1);rp=(Pp**2).sum(1)
        EP=2*np.trace(S.T@(s.h[0]+s.FP[0])@S)/2+6*np.trace(Pp.T@(s.h[1]+s.FP[1])@Pp)/2;s.EP=EP
        s.no=[nsocc,npocc]+[0]*(lmax-1);s.occ=[S,Pp]+[np.zeros((s.N,0))]*(lmax-1);s.bas=[]
        for l in range(lmax+1):
            z=zr[0]*(zr[1]/zr[0])**(np.arange(nb)/(nb-1));M=(s.r[:,None]**(l+1)*np.exp(-np.outer(s.r,z)))*s.sw[:,None];M/=np.linalg.norm(M,axis=0);O=s.occ[l]
            for _ in (0,1): M-=O@(O.T@M)
            u,sv,_v=np.linalg.svd(M,full_matrices=False);M=u[:,sv>1e-5];M-=O@(O.T@M);M=np.linalg.qr(M)[0];s.bas.append(np.concatenate([O,M],1))
def kbas(A,ka,kd):
    from scipy.interpolate import InterpolatedUnivariateSpline as Sp
    x,w=np.polynomial.legendre.leggauss(16);ed=np.unique(np.r_[0,A.r[::2],A.R]);rr=np.concatenate([(p+q)/2+(q-p)/2*x for p,q in zip(ed[:-1],ed[1:])]);ww=np.concatenate([(q-p)/2*w for p,q in zip(ed[:-1],ed[1:])])
    aa=ka(rr);bb=1/(8*aa);K=[];rg=np.r_[0,A.r,A.R]
    for l,B in enumerate(A.bas):
        U=[];dU=[]
        for j in range(B.shape[1]): f=Sp(rg,np.r_[0,B[:,j]/A.sw,0],k=5);U.append(f(rr));dU.append(f.derivative()(rr))
        U=np.array(U);dU=np.array(dU);g=dU-U/rr;K.append(.5*(g*(aa*ww))@g.T+(U*(ww*(l*(l+1)*aa/(2*rr**2)+bb)))@U.T)
    return K
class Pair:
    def __init__(s,A,L,par):
        s.A=A;s.L=L;b=A.bas;lm=A.lmax;s.ch=[(a,c) for a in range(lm+1) for c in range(lm+1) if abs(a-c)<=L<=a+c and (a+c+L)%2==par]
        s.dim=[b[a].shape[1]*b[c].shape[1] for a,c in s.ch];s.off=np.cumsum([0]+s.dim);n=s.off[-1];s.W=np.zeros((n,n))
        for i,(a,c) in enumerate(s.ch):
            for j,(d,e) in enumerate(s.ch):
                if j<i: continue
                bl=0
                for k in range(2*lm+1):
                    g=ang(a,c,d,e,L,k)
                    if g==0: continue
                    f1=np.einsum('ra,rc->acr',b[a],b[d]).reshape(-1,A.N);f2=np.einsum('rb,rd->bdr',b[c],b[e]).reshape(-1,A.N)
                    bl=bl+g*(f1@A.G[k]@f2.T).reshape(b[a].shape[1],b[d].shape[1],b[c].shape[1],b[e].shape[1]).transpose(0,2,1,3).reshape(s.dim[i],s.dim[j])
                if np.isscalar(bl): continue
                s.W[s.off[i]:s.off[i+1],s.off[j]:s.off[j+1]]=bl;s.W[s.off[j]:s.off[j+1],s.off[i]:s.off[i+1]]=bl.T
        o=[(np.arange(b[a].shape[1])<A.no[a],np.arange(b[c].shape[1])<A.no[c]) for a,c in s.ch]
        s.pp=np.concatenate([(u[:,None]&v[None]).ravel() for u,v in o]);s.qq=np.concatenate([(~u[:,None]&~v[None]).ravel() for u,v in o]);s.m=~(s.pp|s.qq);s.V=s.W
    def one(s,C):
        H=np.zeros_like(s.W)
        for i,(a,c) in enumerate(s.ch): o=slice(s.off[i],s.off[i+1]);H[o,o]=np.kron(C[a],np.eye(len(C[c])))+np.kron(np.eye(len(C[a])),C[c])
        return H
    def H(s,C): return s.one(C)-s.V
    def grad(s,rho):
        b=s.A.bas;g=[np.zeros((x.shape[1],)*2) for x in b]
        for i,(a,c) in enumerate(s.ch):
            na,nc=b[a].shape[1],b[c].shape[1];o=slice(s.off[i],s.off[i+1]);r=rho[o,o].reshape(na,nc,na,nc);g[a]+=np.einsum('ijkj->ik',r);g[c]+=np.einsum('ijil->jl',r)
        return g
    def setV(s,C0,K,EX):
        W=s.W.copy()
        if K is not None:
            W[np.ix_(s.pp,s.qq)]=0;W[np.ix_(s.qq,s.pp)]=0;B=[]
            for l,c in enumerate(C0):
                n=s.A.no[l];e,u=np.linalg.eigh((c-K[l])[n:,n:]);X=np.zeros_like(c);v=u[:,EX[l]:];X[n:,n:]=v@v.T;B.append(X)
            for i,(a,c) in enumerate(s.ch):
                pass
            n=len(W);QQ=np.zeros((n,n));KM=np.zeros((n,n))
            for i,(a,c) in enumerate(s.ch):
                o=slice(s.off[i],s.off[i+1]);QQ[o,o]=np.kron(B[a],B[c]);KM[o,o]=np.kron(B[a]@K[a]@B[a],B[c])+np.kron(B[a],B[c]@K[c]@B[c])
            W=W-QQ@W@QQ+KM
        s.V=W
def rand_weights(n,rng):
    out=[];sg=[np.eye(2),np.array([[0,1],[1,0]]),np.array([[0,-1j],[1j,0]]),np.diag([1,-1])]
    for j in range(n):
        h=rng.normal(size=(3,2))+1j*rng.normal(size=(3,2))*(j%3>0)
        if j%4==0: h[:,1]=0
        if j%5==0: h[1:]=0
        h=h/np.linalg.norm(h);T=np.einsum('is,jt->ijst',h,h.conj());w={}
        for S in (0,1):
            a=np.zeros(3)
            for q in ([0] if S==0 else [1,2,3]):
                M=np.einsum('ijst,ts->ij',T,sg[q])/np.sqrt(2);tr=np.trace(M)/3;x=(M-M.T)/2;y=(M+M.T)/2-tr*np.eye(3);a+=[3*abs(tr)**2,np.linalg.norm(x)**2,np.linalg.norm(y)**2]
            for L in range(3): w[L,S]=a[L]
        out.append(w)
    return out
class Cert:
    def __init__(s,A,EX,kp=(.02,1.,4)):
        s.A=A;s.EX=EX;s.K=kbas(A,lambda r:kp[0]+(kp[1]-kp[0])*r/(r+kp[2]),lambda r:(kp[1]-kp[0])*kp[2]/(r+kp[2])**2) if EX is not None else None
        s.P={'0':Pair(A,0,0),'1n':Pair(A,1,0),'1u':Pair(A,1,1),'2':Pair(A,2,0)};s.ws=rand_weights(60,np.random.default_rng(3))
        nz=lambda f:f/f.sum();p2=A.p**2;s2=A.S[:,-1]**2;r=A.r
        s.DB=[p2,s2,nz((A.S[:,:-1]**2).sum(1)),nz(p2*r**2),nz(p2/r),nz(p2*r**4)];s.YB=[A.Y(0,f) for f in s.DB];s.DD=np.array([[f@y for y in s.YB] for f in s.DB])
    def ev(s,x,z0=None,th=0.,betas=(300,1500),it=40):
        A=s.A;et,mu,kx=x[:6],x[6],x[7];VV=sum(a*y for a,y in zip(et,s.YB));Dc=.5*et@s.DD@et;no=A.no;b=A.bas;p=A.p
        Vb=[(b[l]*VV[:,None]).T@b[l] for l in range(A.lmax+1)];Fb=[b[l].T@A.FP[l]@b[l] for l in range(A.lmax+1)];Ub=[(b[l]*A.U[:,None]).T@b[l] for l in range(A.lmax+1)]
        iv=no[1]-1;Vpp=Vb[1][iv,iv];cp=(1+th)*(A.F0-.2*A.F2)-A.eps+Vpp-mu;kap=cp-(A.eps-Vpp+mu)+kx
        C0=[]
        for l in range(A.lmax+1):
            n=len(Fb[l]);c=np.zeros((n,n));q=slice(no[l],n);c[q,q]=(Fb[l]-(1+th)*Ub[l]-Vb[l])[q,q]+mu*np.eye(n-no[l])
            if l==0:
                S=A.S;o=slice(0,no[0]);Fsp=(S*A.Y0[:,None]).T@S;Gsp=(S*p[:,None]).T@A.G[1]@(S*p[:,None])/3;c[o,o]=-Fb[0][o,o]+(1+th)*(Fsp-Gsp)+Vb[0][o,o]-(mu+kap)*np.eye(no[0])
            if l==1:
                o=slice(0,iv);c[o,o]=-Fb[1][o,o]+Vb[1][o,o]-(mu+kap)*np.eye(iv);c[iv,iv]=cp
            C0.append(c)
        for P in s.P.values(): P.setV(C0,s.K,s.EX)
        nsq=len(C0[0])-no[0];npq=len(C0[1])-no[1];n1=no[0]*nsq;m0=(Fb[1]-Vb[1])[no[1]:,iv]
        def withZ(z):
            C=[c.copy() for c in C0];a=z[:n1].reshape(no[0],nsq);c=z[n1:].reshape(no[1],npq);C[0][:no[0],no[0]:]+=a;C[0][no[0]:,:no[0]]+=a.T;C[1][:no[1],no[1]:]+=c;C[1][no[1]:,:no[1]]+=c.T
            m=m0-c[iv];C[1][no[1]:,no[1]:]-=np.outer(m,m)/kx;return C,m
        nz=n1+no[1]*npq;z=np.zeros(nz) if z0 is None or len(z0)!=nz else z0;Ps=[s.P['0'],s.P['1n']]
        for be in betas:
            def f(z):
                C,m=withZ(z);g=np.zeros_like(z);Es=[np.linalg.eigh(P.H(C)) for P in Ps];mn=min(e[0] for e,_ in Es);Zt=sum(np.exp(-be*(e-mn)).sum() for e,_ in Es)
                for P,(e,U) in zip(Ps,Es):
                    w=np.exp(-be*(e-mn))/Zt;k=w>1e-14;G=P.grad((U[:,k]*w[k])@U[:,k].T);g[:n1]+=2*G[0][:no[0],no[0]:].ravel();gc=2*G[1][:no[1],no[1]:].copy();gc[iv]+=2*(G[1][no[1]:,no[1]:]@m)/kx;g[n1:]+=gc.ravel()
                return -(mn-np.log(Zt)/be),-g
            z=so.minimize(f,z,jac=True,method='L-BFGS-B',options=dict(maxiter=it)).x
        C,m=withZ(z);e={k:float(np.linalg.eigvalsh(P.H(C))[0]) for k,P in s.P.items()};out=dict(eig={k:round(v,4) for k,v in e.items()},kap=round(float(kap),3),cp=round(float(cp),3),Dc=round(float(Dc),4),cost=None);mn=min(e.values());s.C=C
        if mn>0:
            x_={}
            for k,P in s.P.items():
                if k=='1n': continue
                L=P.L;v=np.zeros(P.off[-1]);i=P.ch.index((1,1));v[P.off[i]:P.off[i+1]]=np.outer(np.eye(len(C[1]))[iv],np.eye(len(C[1]))[iv]).ravel()
                Wv=P.W@v;phi=aL(1,1,L)*4*np.pi/(2*L+1)*A.Y(L,p**2);Jv=np.zeros(P.off[-1])
                for j,(a,c) in enumerate(P.ch): Jv[P.off[j]:P.off[j+1]]=aL(a,c,L)*((b[a]*phi[:,None]).T@b[c]).ravel()
                aa=np.zeros(P.off[-1]);av=np.r_[np.zeros(no[1]),-m0];M=np.zeros((len(C[1]),)*2);M[:,iv]+=av;M[iv,:]+=av;aa[P.off[i]:P.off[i+1]]=M.ravel()
                Hi=np.linalg.inv(P.H(C));x0=(1+th)*P.m*(Wv-2*Jv);x1=(1+th)*P.m*Wv
                if L==0:
                    base=np.zeros(P.off[-1])
                    for j,(a,c) in enumerate(P.ch): base[P.off[j]:P.off[j+1]]=(-1)**a*np.sqrt(2*a+1)*(Fb[a]-Vb[a]).ravel()
                    y=np.sqrt(2)*P.m*base-(x0+aa)/np.sqrt(6);x_[0,0]=('fix',y@Hi@y)
                else: x_[L,0]=('w',(x0+aa)@Hi@(x0+aa))
                x_[L,1]=('w',(x1+aa)@Hi@(x1+aa))
            c=max(.5*sum(q if t=='fix' else w[k]*q for k,(t,q) in x_.items()) for w in s.ws)+Dc;out['cost']=round(float(c),4)
        return out,z
AT=dict(F=dict(Z=9,ns=2,np=1,edges=[0,.2,.6,1.4,2.8,5,8.5,14,24,36],zr=(.35,12.)),Cl=dict(Z=17,ns=3,np=2,edges=[0,.08,.25,.6,1.2,2.2,3.8,6.2,10,16,26,40],zr=(.28,14.)))
def make(name,n=9,lmax=3,nb=8): a=AT[name];zr=dict(F=(.2,40.),Cl=(.15,60.))[name];return At(a['Z'],a['ns'],a['np'],a['edges'],n,lmax,nb,zr)
if __name__=='__main__':
    for nm in sys.argv[1].split(','):
        t=time.time();A=make(nm);print(nm,'E(P) %.5f eps %.5f E(P)-eps %.5f F0 %.4f F2 %.4f'%(A.EP,A.eps,A.EP-A.eps,A.F0,A.F2),round(time.time()-t),flush=True)
        for EX in (None,(8,8,7,6,5),(3,3,2,0,0)):
            Ct=Cert(A,EX)
            for x in ([.007,.176,-.067,-.052,.037,.085,.169,.045],[.0,.1,0,0,0,.05,.12,.05],[.0,.05,0,0,0,.02,.1,.05]):
                o,z=Ct.ev(np.array(x));print(nm,EX,x[6:],json.dumps(o),round(time.time()-t),flush=True)
