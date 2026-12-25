"""finite-element radial basis adapted to y: accurate lowest eigenvalue of T_y = 1/2p^2 + U + tau(.,y) - V_y/2 on Q"""
from ns4 import *
import kq
from unif import ck
from hf import lobatto
from scipy.interpolate import CubicSpline
import scipy.sparse as sp
class FE:
    def __init__(s,k):
        """k: KM2 object"""
        A=k.g.A;S=k.g.S;s.A=A;r=A.r;et=S.x[:6];Ve=sum(e*y for e,y in zip(et,S.Ct.YB));W=np.interp(np.log(r),np.log(KW_),k.g.wz);s.U0=A.V0-A.U-Ve;s.mu=S.x[6]
        # smooth part (without -Z/r): interpolate r*U0
        s.sp=CubicSpline(np.r_[0,r],np.r_[0,r*s.U0]);s.rm=r[-1];s.wz=k.g.wz;s.qinf=(r*s.U0)[-1];s.S=CubicSpline(np.r_[0,r],np.r_[0,A.S[:,0]/A.sw]);s.S2=CubicSpline(np.r_[0,r],np.r_[0,A.S[:,1]/A.sw]);s.p=CubicSpline(np.r_[0,r],np.r_[0,A.p/A.sw]);s.Z=A.Z
    def U(s,x): return -s.Z/x+np.where(x<s.rm,s.sp(np.minimum(x,s.rm)),s.qinf)/x+s.mu-np.interp(np.log(x),np.log(KW_),s.wz)
    def build(s,y,n=6,rmax=70.):
        ed=np.r_[0,np.geomspace(.03,rmax,26)];w=[y*(1+q) for q in (-.6,-.4,-.25,-.15,-.08,-.04,0,.04,.08,.15,.25,.4,.6)];ed=np.unique(np.r_[ed[[np.abs(np.log(max(e,1e-9)/y))>.95 for e in ed]],w,0]);x,ww,D=lobatto(n);ne=len(ed)-1;N=ne*(n-1)+1;r=np.zeros(N);W=np.zeros(N);T=np.zeros((N,N))
        for e in range(ne): a,b=ed[e],ed[e+1];h=(b-a)/2;i=np.arange(n)+e*(n-1);r[i]=a+h*(x+1);W[i]+=h*ww;T[np.ix_(i,i)]+=D.T@np.diag(ww)@D/h
        k=slice(1,N-1);q=np.sqrt(W);T/=np.outer(q,q);s.r=r[k];s.w=W[k];s.T0=.5*T[k,k];s.sw=np.sqrt(s.w)
    def low(s,y,tau,lm,m=0,c=.5,tail=None,vec=False):
        """tau(x) values at s.r"""
        r=s.r;n=len(r);ls=list(range(m,lm+1));H=np.zeros((n*len(ls),)*2);lo=np.minimum(r,y);hi=np.maximum(r,y);u=s.U(r)+tau
        for i,l in enumerate(ls):
            H[i*n:(i+1)*n,i*n:(i+1)*n]+=s.T0+np.diag(u+l*(l+1)/(2*r*r))
            for j,l2 in enumerate(ls):
                v=0
                for k in range(abs(l-l2),l+l2+1,2):
                    a=ck(l,k,l2,m)
                    if a: v=v+a*lo**k/hi**(k+1)
                if np.ndim(v): d=np.arange(n);H[i*n+d,j*n+d]-=c*v
                if tail is not None: d=np.arange(n);H[i*n+d,j*n+d]-=c*c*tail[i,j]
        P=[]
        for i,l in enumerate(ls):
            for f in ([s.S,s.S2] if l==0 else [s.p] if l==1 else []): z=np.zeros(len(H));z[i*n:(i+1)*n]=np.where(r<s.rm,f(np.minimum(r,s.rm)),0)*s.sw;P.append(z)
        if P: P=np.linalg.qr(np.array(P).T)[0];HP=H@P;H=H-HP@P.T-P@HP.T+P@(P.T@HP)@P.T+50*P@P.T
        if vec: e,U=sl.eigh(H,subset_by_index=[0,1]);return e,U,ls
        return sl.eigh(H,eigvals_only=True,subset_by_index=[0,0])[0]
if __name__=='__main__':
    import nf,ns2
    from e1L import Tw
    st=pickle.load(open('tl_6_keep.pkl','rb'));v,T=st['v'],st['T'];kq.LMX[0]=6;s,d=mk(v,.0);f=FE(s);kn=s.ys
    for y in (.45,1.3,2.6,4.,5.25,8.,10.8,15.,22.,40.):
        f.build(y);tv=T@np.array([np.interp(y,kn,np.eye(len(kn))[i]) for i in range(len(kn))]);tau=np.interp(f.r,kn,tv);print('y %.2f'%y,'n',len(f.r),'lm 6: %.4f 10: %.4f'%(f.low(y,tau,6),f.low(y,tau,10)),'with tail L=6 (.3): %.4f'%f.low(y,tau,6,tail=Tw(f.r,y,0,6,.3)),'tau=0, lm10: %.4f'%f.low(y,0*tau,10),flush=True)
