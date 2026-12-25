"""Improved kinetic bound: 1/|x-y| <= K_x+K_y with K = 1/2 p a p + 1/(8a), ANY positive a(r) (no derivative term).
Everything one-body: R = C0 - K.  Report best min eig on Q, and R on P (3s,3p), and cost D/2."""
import sys,numpy as np,scipy.optimize as so,time,json
from gen_atom import *
def quad(A,m=12):
    from scipy.interpolate import InterpolatedUnivariateSpline as Sp
    x,w=np.polynomial.legendre.leggauss(m);ed=np.unique(np.r_[0,A.r[::2],A.R]);rr=np.concatenate([(p+q)/2+(q-p)/2*x for p,q in zip(ed[:-1],ed[1:])]);ww=np.concatenate([(q-p)/2*w for p,q in zip(ed[:-1],ed[1:])])
    rg=np.r_[0,A.r,A.R];o=[]
    for l,B in enumerate(A.bas):
        U=[];G=[]
        for j in range(B.shape[1]): f=Sp(rg,np.r_[0,B[:,j]/A.sw,0],k=5);u=f(rr);U.append(u);G.append(f.derivative()(rr)-u/rr)
        o.append((np.array(U),np.array(G)))
    return rr,ww,o
class One:
    def __init__(s,A):
        s.A=A;s.rr,s.ww,s.fn=quad(A);nz=lambda f:f/f.sum();p2=A.p**2;s2=A.S[:,-1]**2;r=A.r
        s.DB=[p2,s2,nz((A.S[:,:-1]**2).sum(1)),nz(p2*r**2),nz(p2/r),nz(p2*r**4),nz(p2*r**8)];s.YB=[A.Y(0,f) for f in s.DB];s.DD=np.array([[f@y for y in s.YB] for f in s.DB])
        b=A.bas;s.Fb=[b[l].T@A.FP[l]@b[l] for l in range(A.lmax+1)];s.Ub=[(b[l]*A.U[:,None]).T@b[l] for l in range(A.lmax+1)];s.Vb=[[(b[l]*y[:,None]).T@b[l] for y in s.YB] for l in range(A.lmax+1)]
        s.kn=np.array([.03,.1,.25,.5,.9,1.5,2.3,3.5,5.5,9.,16.,30.]);from scipy.interpolate import interp1d
        s.H=np.array([interp1d(np.log(s.kn),np.eye(len(s.kn))[i],bounds_error=False,fill_value=(np.eye(len(s.kn))[i][0],np.eye(len(s.kn))[i][-1]))(np.log(s.rr)) for i in range(len(s.kn))])
    def K(s,la):
        a=1/(1+np.exp(-(la@s.H)));o=[]
        for l,(U,G) in enumerate(s.fn): o.append(.5*(G*(a*s.ww))@G.T+(U*(s.ww*(l*(l+1)*a/(2*s.rr**2)+1/(8*a))))@U.T)
        return o,a
    def parts(s,et,mu,kx):
        A=s.A;no=A.no;iv=no[1]-1;p=A.p;Vb=[sum(e*v for e,v in zip(et,s.Vb[l])) for l in range(A.lmax+1)];VV=sum(a*y for a,y in zip(et,s.YB));Fb=s.Fb
        Vpp=Vb[1][iv,iv];cp=A.F0-.2*A.F2-A.eps+Vpp-mu;kap=cp-(A.eps-Vpp+mu)+kx;CQ=[];CP=[]
        for l in range(A.lmax+1):
            q=slice(no[l],None);CQ.append((Fb[l]-s.Ub[l]-Vb[l])[q,q]+mu*np.eye(len(Fb[l])-no[l]))
            if l==0:
                S=A.S;o=slice(0,no[0]);Fsp=(S*A.Y0[:,None]).T@S;Gsp=(S*p[:,None]).T@A.G[1]@(S*p[:,None])/3;CP.append(-Fb[0][o,o]+Fsp-Gsp+Vb[0][o,o]-(mu+kap)*np.eye(no[0]))
            if l==1:
                c=np.zeros((no[1],)*2);o=slice(0,iv);c[o,o]=-Fb[1][o,o]+Vb[1][o,o]-(mu+kap)*np.eye(iv);c[iv,iv]=cp;CP.append(c)
        return CQ,CP,.5*et@s.DD@et,kap,cp
    def ev(s,x):
        et,mu,kx,la=x[:7],x[7],x[8],x[9:];CQ,CP,D,kap,cp=s.parts(et,mu,kx);K,a=s.K(la);no=s.A.no
        q=[np.linalg.eigvalsh(CQ[l]-K[l][no[l]:,no[l]:])[0] for l in range(s.A.lmax+1)];p=[np.linalg.eigvalsh(CP[l]-K[l][:no[l],:no[l]])[0] for l in (0,1)]
        return q,p,D,kap,cp,K,a
if __name__=='__main__':
    nm=sys.argv[1];capD=float(sys.argv[2]);wp=float(sys.argv[3]);A=make(nm,9,3,9);O=One(A);t0=time.time()
    print(nm,'eps',A.eps,'F0',A.F0,'F2',A.F2,'pp L=0 pair',A.F0+.4*A.F2)
    x0=np.r_[.09,.26,-.02,-.02,-.07,.02,0,.25,.05,np.log(np.clip(.3*O.kn,.02,3))]
    def f(x):
        try:q,p,D,kap,cp,K,a=O.ev(x)
        except Exception: return 1e3
        sm=lambda v,b=400:-np.log(np.exp(-b*(np.array(v)-min(v))).sum())/b+min(v)
        return -(sm(q)+wp*sm(p))+30*max(0,D-capD)+10*max(0,.02-x[8])+1e-4*np.sum(x[9:]**2)*0
    x=x0
    for k in range(6):
        x=so.minimize(f,x,method='L-BFGS-B',options=dict(maxiter=60)).x if k%2==0 else so.minimize(f,x,method='Powell',options=dict(maxiter=3)).x
        q,p,D,kap,cp,K,a=O.ev(x);print(round(time.time()-t0),'Q',np.round(q,4),'P(s,p)',np.round(p,4),'D/2 %.4f mu %.3f kap %.3f cp %.3f'%(D,x[7],kap,cp),'a',np.round(1/(1+np.exp(-x[9:])),3),'K3p %.3f'%K[1][A.no[1]-1,A.no[1]-1],flush=True)
    json.dump(x.tolist(),open(f'newk_{nm}_{capD}_{wp}.json','w'))
