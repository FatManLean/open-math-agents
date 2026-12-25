"""joint Newton for (tau, fields) in the scalar scheme: value(M-problem) + barrier"""
from sc2 import *
from rich2 import RJ
import sys
n_=S.n;I_=np.array([i for i in range(n_) for j in range(i)]);J_=np.array([j for i in range(n_) for j in range(i)]);NT=len(I_)
def unp(x): Y=np.zeros((n_,n_));Y[I_,J_]=x;Y[J_,I_]=-x;return Y
import os
JJ=int(os.environ.get('JJ','0'))
QS=[RJ(b,0,JJ) if JJ else RY(b,0,(1,1,1)) for b in S.b]
HT=[np.array([np.interp(b.Q.r,S.kn,np.eye(n_)[i]) for i in range(n_)]) for b in S.b]
LH=6
def blockev(a):
    """per y: value, gradients, hessians.  R: list over l of vectors (nq x k) already weighted"""
    iy,x,t,z,R,mu,ep,der,lms=a;b=S.b[iy];q=QS[iy];w=b.Q.w;r=b.Q.r;o=q.o;nact=o[2];hy=S.Hy[:,iy];tv=(unp(x)@hy)@HT[iy];ar_=z[:nact]
    if ar_.min()<=1e-3 or ar_.max()>=1: return None
    val=mu*(np.log(ar_-1e-3)+np.log(1-ar_)).sum()-1e-8*(z[nact:]**2).sum();cost=0.;O=q.W(z,ep,der);W,L=O[:2];b.ur=S.f.U(np.maximum(b.rq,1e-6));b.ur[0]=0.;nz=len(z)
    if der:
        G,HH=O[2:];Dp=-(np.einsum('ar,ajr->jr',G,q.D)-q.gD);Dk=-.5*q.D[0];gz=np.zeros(nz);gz[:nact]=mu*(1/(ar_-1e-3)-1/(1-ar_));gz[nact:]=-2e-8*z[nact:];Hz=np.zeros((nz,nz));ii=np.arange(nact);Hz[ii,ii]-=mu*(1/(ar_-1e-3)**2+1/(1-ar_)**2);jj=np.arange(nact,nz);Hz[jj,jj]-=2e-8
        Dt=np.zeros((NT+1,len(r)));Dt[:NT]=HT[iy][I_]*hy[J_][:,None]-HT[iy][J_]*hy[I_][:,None];Dt[-1]=-1.;g0=np.zeros(NT+1);H0=np.zeros((NT+1,NT+1));Hc=np.zeros((nz,NT+1));DD=0.;low=[]
    for l in lms:
        U,Gr,kin=S.UG(b,l);T=S.Tl(iy,l,tv,L[0],L[1],W+t)
        try: Lc=np.linalg.cholesky(T)
        except np.linalg.LinAlgError: return None
        val+=mu*2*np.log(np.diag(Lc)).sum();Rl=R[l] if R is not None else None
        if Rl is not None: X=sl.solve_triangular(Lc,Rl,lower=True);cost+=(X*X).sum()
        if der:
            sw=np.sqrt(w);LU=sl.solve_triangular(Lc,U*sw,lower=True);LG=sl.solve_triangular(Lc,Gr*sw,lower=True);S0=LU.T@LU;S1=LU.T@LG;S2=LG.T@LG
            if Rl is not None: A0=LU.T@X;A2=LG.T@X;Q0=A0@A0.T;Q1=A0@A2.T;Q2=A2@A2.T
            else: Q0=Q1=Q2=0.
            d0=np.diag(mu*S0+Q0).copy();d1=np.diag(mu*S2+Q2).copy();B00=S0*(mu*S0+2*Q0);B11=S2*(mu*S2+2*Q2)
            # cross: <U,G> : S1*(mu*S1+2*Q1) symmetrised appropriately
            B01=S1*(mu*S1+2*Q1);ll=l*(l+1)/(2*r*r);Dl=Dp-ll*q.D[1];g0+=Dt@d0;gz+=Dl@d0+Dk@d1;TS=Dt@B00;H0-=TS@Dt.T;ZS=Dl@B00+Dk@B01.T;ZG=Dl@B01+Dk@B11;Hz-=ZS@Dl.T+ZG@Dk.T;Hc-=ZS@Dt.T;DD=DD+d0
    if not der: return val,cost
    HD=np.einsum('abr,bjr->ajr',HH*DD,q.D);Hz-=np.einsum('air,ajr->ij',q.D,HD);return val,cost,g0,H0,gz,Hz,Hc
LAM=[1e-9]
def step(res,g0,H0,fixt):
    k=NT if fixt else NT+1;Sm=-H0[:k,:k]+1e-9*np.eye(k)+LAM[0]*np.diag(np.abs(np.diag(H0[:k,:k])));b=g0[:k].copy();fac=[]
    for _,_,_,_,gz,Hz,Hc in res:
        Hc=Hc[:,:k];sc=1/np.sqrt(np.abs(np.diag(Hz))+1e-14);A=-Hz*np.outer(sc,sc)+(1e-9+LAM[0])*np.eye(len(gz));F=sl.cho_factor(A);K=sc[:,None]*sl.cho_solve(F,sc[:,None]*Hc);kk=sc*sl.cho_solve(F,sc*gz);Sm-=Hc.T@K;b+=Hc.T@kk;fac.append((K,kk))
    s2=1/np.sqrt(np.abs(np.diag(Sm))+1e-14);d=s2*np.linalg.lstsq(Sm*np.outer(s2,s2),s2*b,rcond=1e-11)[0];dz=[kk+K@d for K,kk in fac];dec=g0[:k]@d+sum(r_[4]@q for r_,q in zip(res,dz))
    return (np.r_[d,0.] if fixt else d),dz,dec
def total(P,x,t,Z,R,mu,ep,der,lms): return P.map(blockev,[(iy,x,t,Z[iy],None if R is None else R[iy],mu,ep,der,lms) for iy in range(S.ny)],chunksize=2)
def adapt(h): LAM[0]=min(LAM[0]*5,1e3) if h<.15 else max(LAM[0]/6,1e-9) if h>.9 else LAM[0]
def phase1(P,x,Z,t,target,mus=(1e-4,2e-5,4e-6),ep=.001,maxt=400,rho=0.,x0=None):
    t0=time.time();lms=range(0,4)
    for mu in mus:
        for it in range(25):
            res=total(P,x,t,Z,None,mu,ep,True,lms);v=t+sum(r_[0] for r_ in res);g0=sum(r_[2] for r_ in res);g0[-1]+=1;H0=sum(r_[3] for r_ in res)
            if rho: v-=.5*rho*((x-x0)**2).sum();g0[:-1]-=rho*(x-x0);H0[np.arange(NT),np.arange(NT)]-=rho
            d,dz,dec=step(res,g0,H0,False);h=1.
            while h>1e-7:
                xn,tn,Zn=x+h*d[:-1],t+h*d[-1],[z+h*q for z,q in zip(Z,dz)];rn=total(P,xn,tn,Zn,None,mu,ep,False,lms)
                if all(q is not None for q in rn) and tn+sum(q[0] for q in rn)-(.5*rho*((xn-x0)**2).sum() if rho else 0.)>=v+.05*h*dec: break
                h*=.4
            else:
                if LAM[0]>1e2: break
                LAM[0]*=50;continue
            adapt(h);x,t,Z=xn,tn,Zn;print('lam %.0e'%LAM[0],'  ph1 mu %.0e it %d t %.5f dec/mu %.3g h %.2g %.0fs'%(mu,it,t,dec/mu,h,time.time()-t0),flush=True)
            if t>target or dec<mu*3 or time.time()-t0>maxt: break
        if t>target or time.time()-t0>maxt: break
    return x,t,Z
if __name__=='__main__':
    name=sys.argv[1];T2,o=pickle.load(open(sys.argv[2],'rb'));x=T2[I_,J_];Z=[z.copy() for t,z in o];t=min(q[0] for q in o)-.01
    with Pool(2) as P:
        LAM[0]=1e-2;x,t,Z=phase1(P,x,Z,t,float(sys.argv[3]),rho=float(sys.argv[4]),x0=x.copy(),maxt=250);pickle.dump((x,t,Z),open('sj1_%s.pkl'%name,'wb'));print('t',t)
    fl=[]
    for iy in range(S.ny): W,L=QS[iy].W(Z[iy],.001,False);fl.append((L[0],L[1],W))
    print('scalar cost',S.cost(unp(x),fl,0.,.002));print('exact cost',S.cost(unp(x),None,0.,.002,exact=True))
