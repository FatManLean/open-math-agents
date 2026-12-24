import pickle,numpy as np
from hf import *
A,N=pickle.load(open('cert.pkl','rb'))
for nm,(E,e,sb,pb,cs,cp) in (('anion',A),('neutral',N)):
    a=Atom(9,[0,.05,.15,.35,.7,1.2,2,3.2,5,7.5,11,16,24,34],n=12,lmax=1,nr=5)
    sq=np.sqrt(a.w)
    ms=np.array([a.r**(n+1)*np.exp(-float(z)*a.r)*sq for n,z in sb]).T; mp=np.array([a.r**(n+1)*np.exp(-float(z)*a.r)*sq for n,z in pb]).T
    us=np.linalg.qr(ms@np.array([[float(x) for x in r] for r in cs]).T)[0]; up=mp@np.array([float(x) for x in cp]); up/=np.linalg.norm(up)
    # radial basis: exact orbitals first, padded with orthonormal extras
    rs=np.linalg.qr(np.concatenate([us,ms[:,:3]],1))[0][:,:5]; rp=np.linalg.qr(np.concatenate([up[:,None],mp],1))[0][:,:5]
    a.rad=[rs,rp]; nr=5; a.hb[:]=0
    for i,(l,m) in enumerate(a.lm): a.hb[i*nr:(i+1)*nr,i*nr:(i+1)*nr]=a.rad[l].T@a.h[l]@a.rad[l]
    C=np.zeros((2*a.nb,10));k=0
    for sg in (0,1):
        for n in (0,1): C[sg*a.nb+n,k]=1;k+=1
        for m in range(3): C[sg*a.nb+(1+m)*nr,k]=1;k+=1
    F,E2=a.fock(C); print(nm,'exact',float(E),float(e),' grid code',E2,(C.T@F@C)[2,2])
