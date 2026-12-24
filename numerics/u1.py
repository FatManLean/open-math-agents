from s7lib import *
import time
class PairD(Pair):
    """gg-QQ block of the exchange coupling removed, allowed because X(A,B)>=0 for A,B>=0"""
    def __init__(s,R,L,par=0,lmax=None):
        super().__init__(R,L,lmax,par);s.Wfull=s.W.copy();g=np.zeros(s.off[-1],bool);q=g.copy()
        for i,(a,b) in enumerate(s.ch):
            A=np.arange(s.bas[a].shape[1])<s.no[a];B=np.arange(s.bas[b].shape[1])<s.no[b];o=slice(s.off[i],s.off[i+1]);g[o]=(A[:,None]&B[None]).ravel();q[o]=(~A[:,None]&~B[None]).ravel()
        s.g=g;s.q=q;s.W[np.ix_(g,q)]=0;s.W[np.ix_(q,g)]=0
rng=np.random.default_rng(1)
hs=[np.array([[0,0],[0,0],[0,1.]]),np.array([[1,0],[0,1.],[0,0]]),np.array([[0,1],[0,1j],[0,0]])]+[rng.normal(size=(3,2))+1j*rng.normal(size=(3,2))*(k%2) for k in range(60)]
hs=[mkh(0,0,h,np.array([1,0.])) for h in hs]
Pd0={'0':Pair(R,0),'1n':Pair(R,1),'1u':Pair(R,1,par=1),'2':Pair(R,2)};Pd1={'0':PairD(R,0),'1n':PairD(R,1),'1u':PairD(R,1,par=1),'2':PairD(R,2)}
import s7lib
for name,Pd in (('full',Pd0),('decoupled',Pd1)):
    z=None
    for t,mu in ((.1,.15),(.135,.165),(.135,.2),(.17,.2),(.17,.24)):
        C1=Cmat(R,1.,t,mu);C0=Cth(0,0,t,mu,R.Y0,C1[1][0,0],C1[0][:2,:2]);C,z=optC([Pd['0']],C0,z0=z,betas=(300,1500),it=100)
        e={k:round(float(np.linalg.eigvalsh(P.H(C))[0]),4) for k,P in Pd.items()}
        # coupling uses W only through offdiag columns -> keep full W for Lambda, decoupled for H
        cp=Coup.__new__(Coup);save={k:P.W for k,P in Pd.items()}
        HI={k:np.linalg.inv(P.H(C)) for k,P in Pd.items()}
        cp=Coup(Pd0,C,0,t,R.Y0);cp.HI=HI;c=max(cp.cost(h)[0] for h in hs)
        qq=np.linalg.eigvalsh(Pd1['0'].H(C)[np.ix_(Pd1['0'].q,Pd1['0'].q)])[0]
        print(name,'t',t,'mu',mu,'eig',e,'QQ only',round(float(qq),4),'2mu-1/4=%.3f'%(2*mu-.25),'total %.4f'%(c+.43*t*t),flush=True)
