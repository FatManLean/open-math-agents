from s4lib import *
from s4lib import R
import time
def Kbas(R,afun,dafun):
    # 1/2 p a p + (1+|a'|)/(8a) in basis: derivative matrix elements via DVR: <u|1/2 p a p|v> radial: 1/2 int a (u'-u/r)(v'-v/r) + l(l+1)a/(2r^2)
    a=afun(R.r);b=(1+abs(dafun(R.r)))/(8*a);K=[]
    # derivative on fine grid through spline of basis functions
    from scipy.interpolate import InterpolatedUnivariateSpline as Sp
    x,w=np.polynomial.legendre.leggauss(16);ed=np.unique(np.r_[0,R.r[::2],R.R]);rr=np.concatenate([(p+q)/2+(q-p)/2*x for p,q in zip(ed[:-1],ed[1:])]);ww=np.concatenate([(q-p)/2*w for p,q in zip(ed[:-1],ed[1:])])
    aa=afun(rr);bb=(1+abs(dafun(rr)))/(8*aa)
    for l in range(R.lmax+1):
        B=np.concatenate(R.B[l],1);k=[]
        rg=np.r_[0,R.r,R.R]
        U=[];dU=[]
        for j in range(B.shape[1]):
            f=Sp(rg,np.r_[0,B[:,j]/R.sw,0],k=5);U.append(f(rr));dU.append(f.derivative()(rr))
        U=np.array(U);dU=np.array(dU);g=dU-U/rr
        K.append(.5*(g*(aa*ww))@g.T+(U*(ww*(l*(l+1)*aa/(2*rr**2)+bb)))@U.T)
    return K
class PairK(Pair):
    """QQ-QQ block of 1/|x-y| replaced by K_x+K_y"""
    def __init__(s,R,L,K,par=0,lmax=None):
        super().__init__(R,L,lmax,par);q=np.zeros(s.off[-1],bool);KK=np.zeros_like(s.W)
        for i,(a,b) in enumerate(s.ch):
            na,nb=s.bas[a].shape[1],s.bas[b].shape[1];A=np.arange(na)>=s.no[a];B=np.arange(nb)>=s.no[b];o=slice(s.off[i],s.off[i+1]);q[o]=(A[:,None]&B[None]).ravel()
            KK[o,o]=np.kron(K[a],np.eye(nb))+np.kron(np.eye(na),K[b])
        ix=np.ix_(q,q);e=np.linalg.eigvalsh((KK-s.W)[ix])[0];s.Rmin=e;s.W0=s.W.copy();s.W[ix]=KK[ix]
