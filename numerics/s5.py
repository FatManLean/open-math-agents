from s3lib import *
from s3lib import R
import time,sys
exec(open('s4.py').read().split("def coupling")[0].split("from s3lib import R")[1])
exec("def coupling"+open('s4.py').read().split("def coupling")[1].split("if __name__")[0])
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
if __name__=='__main__':
    T=[.5*(b.T@R.T@b) for b in [np.concatenate(x,1) for x in R.B]]
    print('check K a=1:',abs(Kbas(R,lambda r:1+0*r,lambda r:0*r)[1]-np.eye(T[1].shape[0])/8-(T[1]+np.diag([0]*T[1].shape[0])+ (np.concatenate(R.B[1],1).T*(1/R.r**2))@np.concatenate(R.B[1],1))).max())
    for (a0,a1,r0,pw) in ((.5,.9,2,2),(.3,.9,2,2),(.3,.9,1,2),(.4,.95,1.5,2),(.25,.8,1,1)):
        af=lambda r:a0+(a1-a0)*r**pw/(r**pw+r0**pw);da=lambda r:(a1-a0)*pw*r**(pw-1)*r0**pw/(r**pw+r0**pw)**2
        K=Kbas(R,af,da);P=PairK(R,0,K)
        for t,mu in ((.15,.18),(.2,.2)):
            C1=Cmat(R,1.,t,mu);dq=[round(float(np.linalg.eigvalsh((c-k)[n:,n:])[0]),4) for c,k,n in zip(C1,K,(2,1,0,0,0))]
            m,z,ev,C=optimize(R,[P],1.,t,mu,betas=(100,400,1500))
            print((a0,a1,r0,pw),'t',t,'mu',mu,'R>=0?',round(P.Rmin,4),'min(C-K)_Q by l',dq,'opt min',round(m,4),flush=True)
