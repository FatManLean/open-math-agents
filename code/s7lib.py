from s4lib import *
from s4lib import R
import itertools
sP=np.array([[0,1],[1,0]],complex),np.array([[0,-1j],[1j,0]]),np.diag([1,-1]).astype(complex)
sg=[np.eye(2,dtype=complex),*sP]
# ---- integrals inside P (spatial real orbitals: 1s,2s,px,py,pz)
S0=R.S;p=R.p
def rint(k,f,g): return f@R.Y(k,g)
G1=np.array([[rint(1,S0[:,i]*p,S0[:,j]*p) for j in (0,1)] for i in (0,1)])/3   # (s p|s' p)
Fsp=np.array([[rint(0,S0[:,i]*S0[:,j],p*p) for j in (0,1)] for i in (0,1)])
Fss=np.array([[[[rint(0,S0[:,i]*S0[:,j],S0[:,k]*S0[:,l]) for l in (0,1)] for k in (0,1)] for j in (0,1)] for i in (0,1)])
ERI=np.zeros((5,)*4) # (ab|cd)
for i,j,k,l in itertools.product(range(2),repeat=4): ERI[i,j,k,l]=Fss[i,j,k,l]
for i,j in itertools.product(range(2),repeat=2):
    for m in range(2,5):
        ERI[i,j,m,m]=ERI[m,m,i,j]=Fsp[i,j]
        for a,b,c,d in ((i,m,j,m),(m,i,j,m),(i,m,m,j),(m,i,m,j)): ERI[a,b,c,d]=G1[i,j]
def ang2(a,b,c,d): # quadrupole coefficient for p_a p_b | p_c p_d : F2 * 3/25*(2/3)... via traceless tensors
    q=lambda x,y,u,v:(((x==u)&(y==v))+((x==v)&(y==u)))/2-((x==y)&(u==v))/3
    return 6/25*q(a,b,c,d)
for a,b,c,d in itertools.product(range(3),repeat=4): ERI[2+a,2+b,2+c,2+d]=R.F0*(a==b)*(c==d)+R.F2*ang2(a,b,c,d)
assert abs(ERI[2,2,2,2]-(R.F0+4/25*R.F2))<1e-9 and abs(ERI[2,3,2,3]-3/25*R.F2)<1e-9
FPs=S0.T@R.FP[0]@S0
FPp=np.zeros((5,5));FPp[:2,:2]=FPs;FPp[2:,2:]=np.eye(3)*R.eps
def Wmat(h): # h (5,2) spinor -> 10x10 matrix of J_h-K_h  index (a,sigma)
    J=np.einsum('is,js,abij->ab',h.conj(),h,ERI);K=np.einsum('is,jt,aijb->asbt',h,h.conj(),ERI)
    return np.kron(J,np.eye(2))-K.reshape(10,10)
def mkh(th,phi,v,s): # v (3,2), s (2,) spinor
    h=np.zeros((5,2),complex);h[2:]=np.cos(th)*v/np.linalg.norm(v);s=s/np.linalg.norm(s);h[0]=np.sin(th)*np.sin(phi)*s;h[1]=np.sin(th)*np.cos(phi)*s;return h
def nu_of(h,C0s,C0p,t,mu,V): # shift needed so that h-perp block of M_P - C >= 0
    M=np.kron(-FPp,np.eye(2))+Wmat(h);D=np.zeros((5,5));D[:2,:2]=t*S0.T@np.diag(V)@S0-mu*np.eye(2);D[2:,2:]=np.eye(3)*(t*p@(V*p)-mu)
    M=M+np.kron(D,np.eye(2));C=np.zeros((5,5));C[:2,:2]=C0s;C[2:,2:]=np.eye(3)*C0p
    x=h.reshape(10);Q=np.linalg.svd(np.eye(10)-np.outer(x,x.conj()))[0][:,:9]
    return np.linalg.eigvalsh(Q.conj().T@(M-np.kron(C,np.eye(2)))@Q)[0]
def Utheta(th,phi):
    a,b=np.cos(th),np.sin(th);s=np.sin(phi)*S0[:,0]+np.cos(phi)*S0[:,1]
    return a*a*(R.Y0+.4*R.Y2)+b*b*R.Y(0,s*s)+2*a*b*abs(R.Y(1,s*p))/np.sqrt(3)
def wh(th,phi): s=np.array([np.sin(phi),np.cos(phi)]);return np.sin(th)**2*(R.eps-s@FPs@s)
def Cth(th,phi,t,mu,V,cp,cs): # cp: scalar on 2p ; cs: 2x2 on s
    C=[]
    U=Utheta(th,phi)
    for l in range(R.lmax+1):
        O,M=R.B[l];no=O.shape[1];n=no+M.shape[1];c=np.zeros((n,n));c[no:,no:]=M.T@(R.FP[l]-np.diag(U+t*V))@M+mu*np.eye(n-no)
        if l==0:c[:2,:2]=cs
        if l==1:c[0,0]=cp
        C.append(c)
    return C
def optC(Ps,C0,z0=None,betas=(100,400,1500),it=150):
    ns=C0[0].shape[0]-2;npq=C0[1].shape[0]-1
    def withZ(z):
        C=[c.copy() for c in C0];Zs=z[:2*ns].reshape(2,ns);Zp=z[2*ns:]
        C[0][:2,2:]+=Zs;C[0][2:,:2]+=Zs.T;C[1][0,1:]+=Zp;C[1][1:,0]+=Zp;return C
    z=np.zeros(2*ns+npq) if z0 is None else z0
    for be in betas:
        def f(z):
            C=withZ(z);g=np.zeros_like(z);Es=[np.linalg.eigh(P.H(C)) for P in Ps];m=min(e[0] for e,_ in Es);Zt=sum(np.exp(-be*(e-m)).sum() for e,_ in Es)
            for P,(e,U) in zip(Ps,Es):
                w=np.exp(-be*(e-m))/Zt;k=w>1e-14;rho=(U[:,k]*w[k])@U[:,k].T;G=P.grad(rho);g[:2*ns]+=2*G[0][:2,2:].ravel();g[2*ns:]+=2*G[1][0,1:]
            return -(m-np.log(Zt)/be),-g
        r=so.minimize(f,z,jac=True,method='L-BFGS-B',options=dict(maxiter=it));z=r.x
    return withZ(z),z
# ---- coupling for general h
def pv(P,l1,f,l2,g): # pair vector radial f(x)g(y) in channel (l1,l2), f,g grid vectors
    v=np.zeros(P.off[-1])
    if (l1,l2) in P.ch:
        i=P.ch.index((l1,l2));v[P.off[i]:P.off[i+1]]=np.outer(P.bas[l1].T@f,P.bas[l2].T@g).ravel()
    return v
def Jof(P,l1,l2,rad): # potential pair vector for density of |l1 l2;L> with radial density rad
    L=P.L;phi=aL(l1,l2,L)*4*np.pi/(2*L+1)*R.Y(L,rad);v=np.zeros(P.off[-1])
    for i,(a,b) in enumerate(P.ch): v[P.off[i]:P.off[i+1]]=aL(a,b,L)*((P.bas[a]*phi[:,None]).T@P.bas[b]).ravel()
    return v
class Coup:
    def __init__(s,Pd,C,phi,t,V):
        s.Pd=Pd;s.HI={k:np.linalg.inv(P.H(C)) for k,P in Pd.items()};st=np.sin(phi)*S0[:,0]+np.cos(phi)*S0[:,1];s.st=st
        nq=R.B[1][0].shape[1]+R.B[1][1].shape[1];Bp=np.concatenate(R.B[1],1);Bs=np.concatenate(R.B[0],1);np_,ns=Bp.shape[1],Bs.shape[1];s.np_,s.ns=np_,ns
        s.ch={}
        P=Pd['0'];m=offmask(P);f=[P.bas[l].T@(R.FP[l]-np.diag(t*V))@P.bas[l] for l in range(len(P.bas))]
        s.base=m*np.sqrt(2)*sphvec(P,f)
        def lin(P,l1,f1,l2,g1,S): # -W[T] on offdiag for T=|f g;L>, plus nothing
            v=pv(P,l1,f1,l2,g1);K=P.W@v
            return m_(P)*(K-(2*Jof(P,l1,l2,f1*g1) if S==0 else 0))
        m_=offmask
        def Xp(P,l1,l2,g,left): # columns: basis i of l-channel times fixed g
            B=P.bas[l1] if left else P.bas[l2];n=B.shape[1];return np.stack([pv(P,l1,B[:,i],l2,g) if left else pv(P,l1,g,l2,B[:,i]) for i in range(n)],1)
        s.x={};s.A={}
        for S in (0,1):
            s.x['0','pp',S]=lin(P,1,p,1,p,S);s.x['0','ss',S]=lin(P,0,st,0,st,S)
        s.A['0','pp']=np.concatenate([Xp(P,1,1,p,True)+Xp(P,1,1,p,False),np.zeros((P.off[-1],ns))],1)
        s.A['0','ss']=np.concatenate([np.zeros((P.off[-1],np_)),Xp(P,0,0,st,True)+Xp(P,0,0,st,False)],1)
        for k in ('1u','2'):
            P2=Pd[k]
            for S in (0,1): s.x[k,'pp',S]=lin(P2,1,p,1,p,S)
            sgn=1; s.A[k,'pp']=np.concatenate([Xp(P2,1,1,p,True)+Xp(P2,1,1,p,False),np.zeros((P2.off[-1],ns))],1)
        P1=Pd['1n']
        for q in (1,-1): # q=+1: |ps>+|sp> ; q=-1 : |ps>-|sp>
            for S in (0,1):
                v=pv(P1,1,p,0,st)+q*pv(P1,0,st,1,p);K=P1.W@v;J=Jof(P1,1,0,p*st)*(1+q)
                s.x['1n',q,S]=offmask(P1)*(K-(2*J if S==0 else 0))
            Ap=Xp(P1,1,0,st,True)+q*Xp(P1,0,1,st,False);As=Xp(P1,1,0,p,False)+q*Xp(P1,0,1,p,True)
            s.A['1n',q]=np.concatenate([Ap,As],1)
    def terms(s,h):
        """list of (key,vector x, matrix A) with weights folded in"""
        v=h[2:];sv=h[0]*np.sin(0)+0;st=None
        a2=np.linalg.norm(v)**2;sp_=h[0]+0*h[1];ns_=np.linalg.norm(h[:2]);b2=ns_**2
        out=[];w=weights(v) if a2>1e-14 else {k:0 for k in itertools.product((0,1,2),(0,1))}
        chi=None
        if b2>1e-14:
            u,sig,vh=np.linalg.svd(h[:2]);chi=vh[0]
            # orient chi so that h[:2]=radial*chi with radial ~ (sin phi,cos phi)*sin th
            r=h[:2]@chi.conj();k=np.argmax(abs(r));chi=chi*(r[k]/abs(r[k]))
        # L=0,S=0
        X=s.base.copy();A=0
        X=X-(a2/np.sqrt(6))*s.x['0','pp',0]*1.0;A=-(a2/np.sqrt(6))*s.A['0','pp']
        # tau0=+1/sqrt3 = -|pp;0>, ss: |ss;0> = +|s><s|
        X=X+(b2/np.sqrt(2))*s.x['0','ss',0];A=A+(b2/np.sqrt(2))*s.A['0','ss'];out.append(('0',X,A))
        # L=0,S=1 spin vectors
        up=np.array([np.einsum('is,ts,it->',v,g,v.conj()).real for g in sP])/np.sqrt(2)/np.sqrt(3)
        us=np.zeros(3) if chi is None else b2*np.array([(chi.conj()@g@chi).real for g in sP])/np.sqrt(2)
        for j in range(3): out.append(('0',-up[j]*s.x['0','pp',1]+us[j]*s.x['0','ss',1],-up[j]*s.A['0','pp']+us[j]*s.A['0','ss']))
        for k,L in (('1u',1),('2',2)):
            for S in (0,1):
                c=np.sqrt(w[L,S])*a2;out.append((k,c*s.x[k,'pp',S],c*s.A[k,'pp']))
        if chi is not None and a2>1e-14:
            for S in (0,1):
                cc=[np.einsum('s,ts,t->',v[i]*np.sqrt(b2),g,chi.conj())/np.sqrt(2) for i in range(3) for g in (sg[:1] if S==0 else sP)]
                re=np.linalg.norm(np.real(cc));im=np.linalg.norm(np.imag(cc))
                out.append(('1n',re*s.x['1n',1,S],re*s.A['1n',1]));out.append(('1n',im*s.x['1n',-1,S],im*s.A['1n',-1]))
        return out
    def cost(s,h):
        T=s.terms(h);n=s.np_+s.ns;Q=np.zeros((n,n));b=np.zeros(n);c=0
        for k,x,A in T: HA=s.HI[k]@A;Q+=A.T@HA;b+=HA.T@x;c+=x@s.HI[k]@x
        a=-np.linalg.lstsq(Q,b,rcond=1e-9)[0];return .5*(c+2*a@b+a@Q@a),.5*c
