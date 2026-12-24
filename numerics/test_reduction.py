"""Independent 3D spinor test of the single-certificate reduction on random rank-9 projections (s and p functions)."""
import pickle,numpy as np,json,sys
from hf import *
rng=np.random.default_rng(int(sys.argv[1]) if len(sys.argv)>1 else 0)
A,N=pickle.load(open('cert.pkl','rb'));_,_,sb,pb,cs,cp=N
nr=5;a=Atom(9,[0,.05,.15,.35,.7,1.2,2,3.2,5,7.5,11,16,24,34],n=12,lmax=1,nr=nr);sq=np.sqrt(a.w)
ms=np.array([a.r**(n+1)*np.exp(-float(z)*a.r)*sq for n,z in sb]).T;mp=np.array([a.r**(n+1)*np.exp(-float(z)*a.r)*sq for n,z in pb]).T
us=np.linalg.qr(ms@np.array([[float(x) for x in r] for r in cs]).T)[0];up=mp@np.array([float(x) for x in cp]);up/=np.linalg.norm(up)
ex=lambda z,l:(a.r**(l+1)*np.exp(-z*a.r)*sq)[:,None]
rs=np.linalg.qr(np.concatenate([us,ex(.6,0),ex(1.3,0),ex(3.,0)],1))[0];rp=np.linalg.qr(np.concatenate([up[:,None],ex(.5,1),ex(1.1,1),ex(2.5,1),ex(6.,1)],1))[0]
a.rad=[rs,rp]
nb=a.nb;h=np.zeros((nb,nb))
for i,(l,m) in enumerate(a.lm): h[i*nr:(i+1)*nr,i*nr:(i+1)*nr]=a.rad[l].T@a.h[l]@a.rad[l]
M=np.stack([a.Mmat(a.grid(np.eye(nb)[:,[b]])[:,:,0]) for b in range(nb)],1)  # (a,b,q)
ERI=np.einsum('abq,cdq->abcd',M,M,optimize=True)
I2=np.eye(2);hs=np.kron(I2,h)
def sp(D): return D.reshape(2,nb,2,nb)
def J(D): d=np.einsum('iaib->ab',sp(D));return np.kron(I2,np.einsum('abcd,dc->ab',ERI,d))
def K(D): return np.einsum('acdb,icjd->iajb',ERI,sp(D)).reshape(2*nb,2*nb)
tr=lambda X,Y:np.trace(X@Y).real
Dd=lambda X,Y:tr(J(X),Y);Xx=lambda X,Y:tr(K(X),Y.conj().T)
E=lambda g:tr(hs,g)+.5*Dd(g,g)-.5*Xx(g,g)
iP=[sg*nb+n for sg in (0,1) for n in (0,1)]+[sg*nb+(1+m)*nr for sg in (0,1) for m in range(3)];core=iP[:4];pp=iP[4:]
P=np.zeros((2*nb,)*2);P[iP,iP]=1;Pc=np.zeros_like(P);Pc[core,core]=1;Q=np.eye(2*nb)-P
FP=hs+J(P)-K(P);eps=FP[pp[0],pp[0]];print('eps',eps,'E(P)-eps',E(P)-eps)
def dens_pot(lst): # potential matrix and self energy of eta=sum c |orbital|^2 spherical average
    D=np.zeros_like(P)
    for c,k in lst:
        if k=='p': 
            for i in pp: D[i,i]+=c/6
        elif k=='2s':
            for i in (core[1],core[3]): D[i,i]+=c/2
        else:
            for s in (0,1):
                for m in range(3): D[s*nb+(1+m)*nr+1,s*nb+(1+m)*nr+1]+=c/6
    return J(D),Dd(D,D)
Veta,Dee=dens_pot([(.05,'p'),(.15,'2s'),(-.06,'x')]);mu=.17;kx=.1
# spherical bound U=Y0+2/5 Y2 >= J_v-K_v : build as potential matrix
gr=a.r;p2=up**2
G0=a.B[0]@a.B[0].T/(4*np.pi);G2=a.B[2]@a.B[2].T*5/(4*np.pi);U=G0@p2+.4*(G2@p2);Ub=np.zeros((nb,nb))
for i,(l,m) in enumerate(a.lm): Ub[i*nr:(i+1)*nr,i*nr:(i+1)*nr]=a.rad[l].T@(U[:,None]*a.rad[l])
Ub=np.kron(I2,Ub)
F0=p2@G0@p2;F2=p2@G2@p2;S0=us
Fsp=(S0.T@((G0@p2)[:,None]*S0));G1=a.B[1]@a.B[1].T*3/(4*np.pi);Gsp=np.array([[ (S0[:,i]*up)@G1@(S0[:,j]*up) for j in (0,1)] for i in (0,1)])/3
Vpp=Veta[pp[0],pp[0]];Cpp=F0-.2*F2-eps+Vpp-mu;kap=Cpp-(eps-Vpp+mu)+kx
C=np.zeros((2*nb,2*nb))
C[np.ix_(pp,pp)]=np.eye(6)*Cpp
for s in (0,1):
    ii=core[2*s:2*s+2];C[np.ix_(ii,ii)]=-FP[np.ix_(ii,ii)]+Fsp-Gsp+Veta[np.ix_(ii,ii)]-(mu+kap)*np.eye(2)
zp=rng.normal(size=nr-1)*.2;zs=rng.normal(size=(2,nr-2))*.2
mvec=FP[pp[0]+1:pp[0]+nr,pp[0]]-Veta[pp[0]+1:pp[0]+nr,pp[0]]-zp
QQ=Q@(FP-Ub-Veta+mu*np.eye(2*nb))@Q
for i in pp: QQ[i+1:i+nr,i+1:i+nr]-=np.outer(mvec,mvec)/kx;C[i+1:i+nr,i]+=zp;C[i,i+1:i+nr]+=zp
for s in (0,1):
    for n in (0,1): i=core[2*s+n];rng_=slice(s*nb+2,s*nb+nr);C[rng_,i]+=zs[n];C[i,rng_]+=zs[n]
C=C+QQ
print('kappa',kap,'C on core',np.diag(C)[core],'Cpp',Cpp)
worst=9;worst1=9;worst2=9;wl=9;cnt=0
def orth(X): return np.linalg.qr(X)[0]
for it in range(4000):
    amp=10**rng.uniform(-2,1)
    # start from a random 9-dim subspace near P or completely random
    B0=np.zeros((2*nb,9),complex);R=orth(rng.normal(size=(10,10))+1j*rng.normal(size=(10,10)))
    if rng.random()<.5: # keep the core, random 2p hole
        R=np.eye(10,dtype=complex);R[4:,4:]=orth(rng.normal(size=(6,6))+1j*rng.normal(size=(6,6)))
    B0[iP]=R[:,:9] if rng.random()<.3 else R[:,1:]
    X=orth(B0+amp*.2*(rng.normal(size=B0.shape)+1j*rng.normal(size=B0.shape))/np.sqrt(2*nb));g9=X@X.conj().T
    u,s,vh=np.linalg.svd(X[iP].conj().T);h_=np.zeros(2*nb,complex);h_[iP]=vh[-1].conj()   # gamma h=0
    assert np.linalg.norm(g9@h_)<1e-9
    vp=np.zeros_like(h_);vp[pp]=h_[pp];c=np.linalg.norm(vp)
    if c<1e-8: continue
    v=vp/c;g=P-np.outer(v,v.conj());d=g9-g;lam=(v.conj()@g9@v).real;wl=min(wl,tr(Pc,np.eye(2*nb)-g9)-lam)
    I=np.eye(2*nb);vv=np.outer(v,v.conj());Fg=FP-J(vv)+K(vv);G1_=I-g
    # operator inequalities
    M1=G1_@(Fg-Veta+mu*I+kap*vv-C)@G1_;M2=g@(-Fg+Veta-mu*I-kap*Pc-C)@g
    worst1=min(worst1,np.linalg.eigvalsh((M1+M1.conj().T)/2)[0]);worst2=min(worst2,np.linalg.eigvalsh((M2+M2.conj().T)/2)[0])
    off=g@d@G1_+G1_@d@g;L=Fg-Veta
    form=tr(C,d@d)+tr(L,off)-.5*(Xx(d,d)-2*Xx(P@d@P,Q@d@Q))
    gap=E(g9)-E(g)+.5*Dee-form;worst=min(worst,gap);cnt+=1
print('tests',cnt,'min[E-lower bound] %.3e'%worst,' min eig of the two operator inequalities %.2e %.2e'%(worst1,worst2),' min[tr Pc(1-gamma)-lambda] %.2e'%wl)
