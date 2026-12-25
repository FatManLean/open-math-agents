"""FULL FIBRE, scalar K_y (ar,as,W; field order J) in finite elements: joint Newton for tau + fields, max margin t; no sources yet"""
from ff2 import *
from rich2 import RJ
from multiprocessing import Pool
import os
TAG=sys.argv[1] if len(sys.argv)>1 else 'b';JJ=int(os.environ.get('JJ','2'));LSV=(0,1,2,3)
v=pickle.load(open('ofb_%s.pkl'%TAG,'rb'))['bv'];kq.LMX[0]=3
T_,X_,low_,K_=run(v,lm=3,EXT=(.08,60,10),nb=(4,)*4,show=False);cf=CF(K_);kn=K_.ys;N=len(kn);I_=np.array([i for i in range(N) for j in range(i)]);J_=np.array([j for i in range(N) for j in range(i)]);NT=len(I_)
YS=np.array([.012,.02,.03,.045,.065,.09,.12,.16,.21,.27,.35,.45,.56,.7,.85,1.05,1.3,1.6,1.95,2.35,2.8,3.4,4.1,5.,6.2,7.7,9.6,12.,15.,19.,24.,32.])
BB=[cf.basis(y) for y in YS];QS=[RJ(b,0,JJ) for b in BB];HT=[np.array([np.interp(b.Q.r,kn,np.eye(N)[i]) for i in range(N)]) for b in BB];HY=np.array([np.interp(YS,kn,np.eye(N)[i]) for i in range(N)])
def unp(x): Y=np.zeros((N,N));Y[I_,J_]=x;Y[J_,I_]=-x;return Y
def blockev(a):
    iy,x,t,z,mu,ep,der=a;b=BB[iy];q=QS[iy];w=b.Q.w;r=b.Q.r;nact=q.o[2];hy=HY[:,iy];tv=(unp(x)@hy)@HT[iy];ar_=z[:nact]
    if ar_.min()<=1e-3 or ar_.max()>=1.: return None
    val=mu*(np.log(ar_-1e-3)+np.log(1-ar_)).sum()-1e-8*(z[nact:]**2).sum();O=q.W(z,ep,der);W,L=O[:2];nz=len(z);U,Gr=b.FU,b.FG
    if der:
        G,HH=O[2:];Dp=-(np.einsum('ar,ajr->jr',G,q.D)-q.gD);Dk=-.5*q.D[0];gz=np.zeros(nz);gz[:nact]=mu*(1/(ar_-1e-3)-1/(1-ar_));gz[nact:]=-2e-8*z[nact:];Hz=np.zeros((nz,nz));ii=np.arange(nact);Hz[ii,ii]-=mu*(1/(ar_-1e-3)**2+1/(1-ar_)**2);jj=np.arange(nact,nz);Hz[jj,jj]-=2e-8
        Dt=np.zeros((NT+1,len(r)));Dt[:NT]=HT[iy][I_]*hy[J_][:,None]-HT[iy][J_]*hy[I_][:,None];Dt[-1]=-1.;g0=np.zeros(NT+1);H0=np.zeros((NT+1,NT+1));Hc=np.zeros((nz,NT+1));DD=0.
    for l in LSV:
        ll=l*(l+1)/(2*r*r);T=b.Cl[l]-.5*(Gr*(L[0]*w))@Gr.T+(U*((tv-t-W-ll*L[1])*w))@U.T
        try: Lc=np.linalg.cholesky(T)
        except np.linalg.LinAlgError: return None
        val+=mu*2*np.log(np.diag(Lc)).sum()
        if der:
            sw=np.sqrt(w);LU=sl.solve_triangular(Lc,U*sw,lower=True);LG=sl.solve_triangular(Lc,Gr*sw,lower=True);S0=LU.T@LU;S1=LU.T@LG;S2=LG.T@LG;d0=mu*np.diag(S0);d1=mu*np.diag(S2);B00=mu*S0*S0;B01=mu*S1*S1;B11=mu*S2*S2
            Dl=Dp-ll*q.D[1];g0+=Dt@d0;gz+=Dl@d0+Dk@d1;TS=Dt@B00;H0-=TS@Dt.T;ZS=Dl@B00+Dk@B01.T;ZG=Dl@B01+Dk@B11;Hz-=ZS@Dl.T+ZG@Dk.T;Hc-=ZS@Dt.T;DD=DD+d0
    if not der: return val,0.
    HD=np.einsum('abr,bjr->ajr',HH*DD,q.D);Hz-=np.einsum('air,ajr->ij',q.D,HD);return val,0.,g0,H0,gz,Hz,Hc
LAM=[1e-2]
def step(res,g0,H0):
    k=NT+1;Sm=-H0+1e-9*np.eye(k)+LAM[0]*np.diag(np.abs(np.diag(H0)));b=g0.copy();fac=[]
    for _,_,_,_,gz,Hz,Hc in res:
        sc=1/np.sqrt(np.abs(np.diag(Hz))+1e-14);A=-Hz*np.outer(sc,sc)+(1e-9+LAM[0])*np.eye(len(gz));F=sl.cho_factor(A);K=sc[:,None]*sl.cho_solve(F,sc[:,None]*Hc);kk=sc*sl.cho_solve(F,sc*gz);Sm-=Hc.T@K;b+=Hc.T@kk;fac.append((K,kk))
    s2=1/np.sqrt(np.abs(np.diag(Sm))+1e-14);d=s2*np.linalg.lstsq(Sm*np.outer(s2,s2),s2*b,rcond=1e-11)[0];dz=[kk+K@d for K,kk in fac];return d,dz,g0@d+sum(r_[4]@q for r_,q in zip(res,dz))
def total(P,x,t,Z,mu,ep,der): return P.map(blockev,[(iy,x,t,Z[iy],mu,ep,der) for iy in range(len(YS))],chunksize=2)
def start_field(iy,x):
    """per-y start: maximise the margin with tau fixed"""
    q=QS[iy];return q.z0()
if __name__=='__main__':
    print('exact tau start t %.4f'%T_,flush=True);x=X_;Z=[q.z0() for q in QS];t=-2.;t0=time.time();maxt=float(sys.argv[2])
    with Pool(int(os.environ.get('NP','1'))) as P:
        while any(q is None for q in total(P,x,t,Z,1e-3,.02,False)): t*=1.5
        for mu,ep in ((1e-3,.02),(2e-4,.005),(4e-5,.002),(1e-5,.001),(3e-6,.0005),(1e-6,.0003)):
            while any(q is None for q in total(P,x,t,Z,mu,ep,False)): t-=.003
            for it in range(200):
                res=total(P,x,t,Z,mu,ep,True);val=t+sum(r_[0] for r_ in res);g0=sum(r_[2] for r_ in res);g0[-1]+=1;H0=sum(r_[3] for r_ in res);d,dz,dec=step(res,g0,H0);h=1.
                while h>1e-4:
                    xn,tn,Zn=x+h*d[:-1],t+h*d[-1],[z+h*q for z,q in zip(Z,dz)];rn=total(P,xn,tn,Zn,mu,ep,False)
                    if all(q is not None for q in rn) and tn+sum(q[0] for q in rn)>=val+.05*h*dec: break
                    h*=.4
                else:
                    if LAM[0]>1e4: break
                    LAM[0]=max(LAM[0]*20,1e-7);continue
                LAM[0]=min(LAM[0]*4,1e4) if h<.15 else max(LAM[0]/6,1e-9) if h>.9 else LAM[0];x,t,Z=xn,tn,Zn
                if dec<5*mu or time.time()-t0>maxt: break
            print('mu %.0e ep %.0e t %.5f it %d dec/mu %.1f lam %.0e %.0fs'%(mu,ep,t,it,dec/mu,LAM[0],time.time()-t0),flush=True);pickle.dump(dict(v=v,x=x,t=t,Z=Z,ys=YS,kn=kn),open('fs1_%s.pkl'%TAG,'wb'))
            if time.time()-t0>maxt: break
