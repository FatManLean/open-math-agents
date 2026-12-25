"""per y: isotropic field (a(r), al(r)), low channels l<=L exact, tail l>L by a local Schur bound.  margin of T_y on all L2"""
from ff2 import *
import scipy.special as sp_
GT=np.polynomial.legendre.leggauss(60)
class RL:
    def __init__(s,cf,b,y,tv,L,m=0,kn=None):
        s.b=b;s.y=y;s.L=L;s.m=m;r=s.r=b.Q.r;s.w=b.Q.w;s.U=b.FU;s.G=b.FG;s.tv=tv;s.UR=b.UR;k=b.ak[0] if kn is None else kn;s.k=k;nk=len(k);s.H=np.array([np.interp(r,k,np.eye(nk)[i]) for i in range(nk)]);ins=(r>k[0])&(r<k[-1]);ix=np.clip(np.searchsorted(k,r)-1,0,nk-2);dk=np.diff(k);dH=np.zeros((nk,len(r)));j=np.arange(len(r));dH[ix[ins],j[ins]]=-1/dk[ix[ins]];dH[ix[ins]+1,j[ins]]=1/dk[ix[ins]];s.dH=dH;s.i0=int(np.argmin(abs(k-y)));s.nk=nk
        # theta quadrature graded towards 0: c = 1-2*q^2
        x,wx=GT;q=(x+1)/2;s.c=c=1-2*q*q;wc=4*q*wx/2;s.d=np.sqrt((r-y)**2+2*r*y*(1-c[:,None]));s.d=np.maximum(s.d,1e-9);s.nr=(r-y*c[:,None])/s.d
        ls=s.ls=list(range(m,L+1));s.Pl=np.array([sp_.lpmv(m,l,c)*np.sqrt((2*l+1)/2*sp_.factorial(l-m)/sp_.factorial(l+m)) for l in ls]);s.wc=wc;s.lbig=range(m,13);s.Pb=np.array([sp_.lpmv(m,l,c)*np.sqrt((2*l+1)/2*sp_.factorial(l-m)/sp_.factorial(l+m)) for l in s.lbig])
        n=len(s.U);s.n=n;s.T0=np.zeros((n*len(ls),)*2)
        for i,l in enumerate(ls): s.T0[i*n:(i+1)*n,i*n:(i+1)*n]=b.Cl[l]+(s.U*(tv*s.w))@s.U.T
        s.PP=np.einsum('at,bt,t->abt',s.Pl,s.Pl,wc)
    def loc(s,a,al,dal):
        """matrix potential (ls x ls x r) to subtract, incl. tail"""
        r=s.r;V=(1-al)/(2*s.d)-dal*s.nr/4;VV=np.einsum('abt,tr->abr',s.PP,V);V2=np.einsum('abt,tr->abr',s.PP,V*V);G=V2-np.einsum('acr,cbr->abr',VV,VV);L=s.L;W=al**2/(8*a);B=V.max(0);gap=(L+1)*(L+2)/(2*r*r)*(1-a)+s.UR+s.tv-W-B-s.t;ok=gap>1e-3;gap=np.maximum(gap,1e-3);E=G/gap;out=VV+E
        for i,l in enumerate(s.ls): out[i,i]+=W+l*(l+1)*a/(2*r*r)
        s.gap=gap;s.ok=ok.all();return out
    def ev(s,z,be=200.,nv=3,grad=True):
        nk=s.nk;a_=1/(1+np.exp(-z[:nk]));b_=z[nk:].copy();b_=np.insert(b_,s.i0,1.);a=a_@s.H;al=b_@s.H;dal=b_@s.dH;O=s.loc(a,al,dal);n=s.n;H=s.T0.copy();K=.5*(s.G*(a*s.w))@s.G.T
        for i in range(len(s.ls)):
            for j in range(len(s.ls)): H[i*n:(i+1)*n,j*n:(j+1)*n]-=(s.U*(O[i,j]*s.w))@s.U.T
            H[i*n:(i+1)*n,i*n:(i+1)*n]-=K
        e,u=sl.eigh(H,subset_by_index=[0,nv-1])
        if not grad: return e[0]
        wt=np.exp(-be*(e-e[0]));Z=wt.sum();val=e[0]-np.log(Z)/be;wt/=Z;h=1e-5;dO=[(s.loc(a+h,al,dal)-s.loc(a-h,al,dal))/(2*h),(s.loc(a,al+h,dal)-s.loc(a,al-h,dal))/(2*h),(s.loc(a,al,dal+h)-s.loc(a,al,dal-h))/(2*h)];ga=0;gb=0;gd=0
        for q in range(nv):
            f=np.array([u[i*n:(i+1)*n,q]@s.U for i in range(len(s.ls))]);g=np.array([u[i*n:(i+1)*n,q]@s.G for i in range(len(s.ls))]);D=np.einsum('ir,jr->ijr',f,f)*s.w;ga=ga-wt[q]*(np.einsum('ijr,ijr->r',dO[0],D)+.5*(g**2).sum(0)*s.w);gb=gb-wt[q]*np.einsum('ijr,ijr->r',dO[1],D);gd=gd-wt[q]*np.einsum('ijr,ijr->r',dO[2],D)
        gA=(s.H@ga)*a_*(1-a_);gB=np.delete(s.H@gb+s.dH@gd,s.i0);return val,np.r_[gA,gB],e[0]
    def opt(s,t=.0,it=150,z=None,wd=(.5,1.)):
        s.t=t;best=(-9,)
        for w0 in wd if z is None else (0,):
            if z is None: b0=np.exp(-(np.log(s.k/s.y)/w0)**2);a0=np.clip(.45*s.k/1.2,.02,.95)*np.clip(b0+.05,0,1);z0=np.r_[np.log(a0/(1-a0)),np.delete(b0,s.i0)]
            else: z0=z
            for be in (100,600): 
                f=lambda q:tuple((-x*50 if k<1 else -x*50) for k,x in enumerate(s.ev(q,be)[:2]));z0=minimize(f,z0,jac=True,method='L-BFGS-B',bounds=[(-8,6)]*s.nk+[(-.5,2.5)]*(s.nk-1),options=dict(maxiter=it)).x
            e=s.ev(z0,600)[2]
            if e>best[0]: best=(e,z0,s.ok)
        return best
if __name__=='__main__':
    tag='b';v=pickle.load(open('ofb_%s.pkl'%tag,'rb'))['bv'];kq.LMX[0]=4;t,x,lo_,k=run(v,lm=4,EXT=(.08,60,10),nb=(4,)*5,show=False);cf=CF(k);kn=k.ys;N=len(kn);X=np.zeros((N,N));I=[i for i in range(N) for j in range(i)];J=[j for i in range(N) for j in range(i)];X[I,J]=x;X[J,I]=-x
    for y in map(float,sys.argv[1].split(',')):
        t0=time.time();b=cf.basis(y);tv=np.interp(b.Q.r,kn,X@np.array([np.interp(y,kn,np.eye(N)[i]) for i in range(N)]));ex=low(cf,b,y,tv,8,(0,))[0];out=[]
        for L in (2,3,4): o=RL(cf,b,y,tv,L).opt();out.append((L,round(float(o[0]),4),o[2]))
        print('y %.2f'%y,'exact %.4f'%ex,out,'%.0fs'%(time.time()-t0),flush=True)
