from s7lib import *
from s5lib import Kbas
import time,itertools
def af(p):
    a0,a1,r0,pw=p;return (lambda r:a0+(a1-a0)*r**pw/(r**pw+r0**pw)),(lambda r:(a1-a0)*pw*r**(pw-1)*r0**pw/(r**pw+r0**pw)**2)
t,mu=.15,.21
C1=Cmat(R,1.,t,mu);no=(2,1,0,0,0)
def levels(p):
    K=Kbas(R,*af(p));out=[]
    for l in range(5):
        n=no[l];e=np.linalg.eigvalsh((C1[l]-K[l])[n:,n:]);out.append(e[:4])
    return K,out
def test(p,ex):
    """ex: number of extra exact functions per l"""
    K,lv=levels(p);C=[c.copy() for c in C1];W={}
    # rotate Q basis to eigenvectors of C-K
    U=[]
    for l in range(5):
        n=no[l];e,u=np.linalg.eigh((C1[l]-K[l])[n:,n:]);V=np.eye(len(C1[l]));V[n:,n:]=u;U.append(V)
    P=Pair(R,0);T=np.zeros_like(P.W)
    for i,(a,b) in enumerate(P.ch): o=slice(P.off[i],P.off[i+1]);T[o,o]=np.kron(U[a],U[b])
    W=T.T@P.W@T;CC=[u.T@c@u for u,c in zip(U,C1)];KK=[u.T@k@u for u,k in zip(U,K)]
    g=[];q=[];r=[]
    for i,(a,b) in enumerate(P.ch):
        A=np.arange(len(U[a]));g.append((np.less.outer(A,-1)|((A[:,None]<no[a])&(A[None]<no[b]))).ravel());q.append(((A[:,None]>=no[a])&(A[None]>=no[b])).ravel());r.append(((A[:,None]>=no[a]+ex[a])&(A[None]>=no[b]+ex[b])).ravel())
    g,q,r=map(np.concatenate,(g,q,r))
    W[np.ix_(g,q)]=0;W[np.ix_(q,g)]=0
    KM=np.zeros_like(W)
    for i,(a,b) in enumerate(P.ch): o=slice(P.off[i],P.off[i+1]);KM[o,o]=np.kron(KK[a],np.eye(len(U[b])))+np.kron(np.eye(len(U[a])),KK[b])
    W[np.ix_(r,r)]=KM[np.ix_(r,r)];P.W=W
    m0=[np.linalg.eigvalsh(P.H(CC))[0]]
    C,z=optC([P],CC,betas=(200,1000),it=80)
    return lv,np.linalg.eigvalsh(P.H(C))[:3]
for p in ((.05,.8,2,1.5),(.05,.9,3,1),(.02,1.,4,1)):
    print(p,[x.round(3) for x in levels(p)[1]][:3])
for p in ((.05,.8,2,1.5),(.02,1.,4,1)):
    for ex in ((1,1,0,0,0),(2,2,1,0,0),(3,3,2,1,0),(4,4,3,2,1),(6,6,5,4,3)):
        lv,e=test(p,ex);print(p,ex,'min eig',e.round(4),flush=True)
