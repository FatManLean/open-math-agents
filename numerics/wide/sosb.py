"""Finite-rank lower bound for K+K-V (square identity V = K_x+K_y - L*L), Schur complement onto B x B."""
import sys,pickle,time
from esch import *
import esch as M0
class KQ:
    """K_a = 1/2 p a p + 1/(8a) and local functions, by quadrature, for all l"""
    def __init__(s,A,step=2):
        from scipy.interpolate import InterpolatedUnivariateSpline as Sp
        x,w=np.polynomial.legendre.leggauss(8);ed=np.unique(np.r_[0,A.r[::step],A.R]);s.r=np.concatenate([(p+q)/2+(q-p)/2*x for p,q in zip(ed[:-1],ed[1:])]);s.w=np.concatenate([(q-p)/2*w for p,q in zip(ed[:-1],ed[1:])]);rg=np.r_[0,A.r,A.R];s.U=[];s.G=[]
        for l,B in enumerate(A.bas):
            U=[];dU=[]
            for j in range(B.shape[1]): f=Sp(rg,np.r_[0,B[:,j]/A.sw,0],k=5);U.append(f(s.r));dU.append(f.derivative()(s.r))
            U=np.array(U);dU=np.array(dU);s.U.append(U);s.G.append(dU-U/s.r)
    def K(s,a,om=0.):
        out=[]
        for l,(U,g) in enumerate(zip(s.U,s.G)): out.append(.5*(g*(a*s.w))@g.T+(U*(s.w*(l*(l+1)*a/(2*s.r**2)+1/(8*a)+om)))@U.T)
        return out
if __name__=='__main__':
    name=sys.argv[1];lm,nb=int(sys.argv[2]),int(sys.argv[3])
    import eschF
    S=(M0 if name=='Cl' else eschF).ES(lm,nb,(0,)*(lm+1));A=S.A;no=A.no;bv=pickle.load(open('e0_%s_v0.pkl'%name,'rb'))['bv'];x=np.r_[bv[:14],0.];x[7]=np.exp(x[7]);x[8]=abs(x[8]) if name=='Cl' else 0.;S.prep(x);C=S.Cm
    P0=S.P0;Sy=S.SyQ;print('exact QQ lowest/2',np.linalg.eigvalsh(Sy.T@(P0.one(C)-S.W0['0'])@Sy)[0]/2,'C lowest',[round(float(np.linalg.eigvalsh(C[l][no[l]:,no[l]:])[0]),3) for l in range(lm+1)])
    Q=KQ(A);kn=np.array([.01,.03,.1,.25,.5,1.,1.8,3.,5.,9.,18.])
    def f(y,full=False):
        a=np.exp(np.interp(np.log(Q.r),np.log(kn),y));K=Q.K(a);e=[float(np.linalg.eigvalsh((C[l]-K[l])[no[l]:,no[l]:])[0]) for l in range(lm+1)];return (min(e),e) if full else min(e)
    # check V <= K+K on the whole pair space
    y=np.log(np.clip(.5*kn,.01,1.));a=np.exp(np.interp(np.log(Q.r),np.log(kn),y));K=Q.K(a);print('min of K+K-V',np.linalg.eigvalsh(P0.one(K)-S.W0['0'])[0])
    best=None
    for c in (.1,.2,.4,.8):
        for m in (.3,.6,1.):
            y=np.log(np.clip(c*kn,.002,m));e=f(y)
            if best is None or e>best[0]: best=(e,y);print(c,m,round(e,4))
    st=cma(lambda y:(f(y),f(y,True)),best[1],np.full(len(kn),.3),60,'/tmp/ka_%s.pkl'%name,1) if False else None
    from scipy.optimize import minimize
    y=best[1]
    rng=np.random.default_rng(0);s_=.3;e=best[0]
    for it in range(3000):
        z=y+s_*rng.normal(size=len(y))*(rng.random(len(y))<.4);q=f(z)
        if q>e: y,e=z,q;s_*=1.1
        else: s_*=.995
    print('max over a of min(C-K_a) on Q:',round(e,4),np.round(f(y,True)[1],3),'a at knots',np.exp(y).round(3).tolist());pickle.dump(y,open('ka_%s.pkl'%name,'wb'))
