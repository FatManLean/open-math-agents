"""per y: whole-u field (a, al) + low block l<=L exact for the rest + cross terms to h>L with gap; tail-tail repulsion by a second field a2 used only on the tail"""
from ff2 import *
CK={}
def ckc(l,q,h,m):
    if (l,q,h,m) not in CK: CK[l,q,h,m]=ck(l,q,h,m)
    return CK[l,q,h,m]
class R3:
    def __init__(s,cf,b,y,tv,L,m=0,NH=10,kn=None):
        s.b=b;s.y=y;s.L=L;s.m=m;r=s.r=b.Q.r;s.w=b.Q.w;s.U=b.FU;s.G=b.FG;s.tv=tv;s.UR=b.UR;k=b.ak[0] if kn is None else kn;s.k=k;nk=s.nk=len(k);s.H=np.array([np.interp(r,k,np.eye(nk)[i]) for i in range(nk)]);ins=(r>k[0])&(r<k[-1]);ix=np.clip(np.searchsorted(k,r)-1,0,nk-2);dk=np.diff(k);dH=np.zeros((nk,len(r)));j=np.arange(len(r));dH[ix[ins],j[ins]]=-1/dk[ix[ins]];dH[ix[ins]+1,j[ins]]=1/dk[ix[ins]];s.dH=dH;s.i0=int(np.argmin(abs(k-y)))
        lo=np.minimum(r,y);hi=np.maximum(r,y);Kx=2*L+NH+3;wk=[lo**q/hi**(q+1) for q in range(Kx+1)];nr=[r*wk[q]-y*((q/(2*q-1)*wk[q-1] if q else 0)+(q+1)/(2*q+3)*wk[q+1]) for q in range(Kx)];ls=s.ls=list(range(m,L+1));hs=s.hs=list(range(L+1,L+1+NH));n=s.n=len(s.U)
        f=lambda A,l,h:sum(ckc(l,q,h,m)*A[q] for q in range(abs(l-h),l+h+1,2));s.Vll=np.array([[f(wk,l,h) for h in ls] for l in ls]);s.Nll=np.array([[f(nr,l,h) for h in ls] for l in ls]);s.Vlh=np.array([[f(wk,l,h) for h in hs] for l in ls]);s.Nlh=np.array([[f(nr,l,h) for h in hs] for l in ls]);s.T0=np.zeros((n*len(ls),)*2)
        for i,l in enumerate(ls): s.T0[i*n:(i+1)*n,i*n:(i+1)*n]=b.Cl[l]+(s.U*(tv*s.w))@s.U.T
    def loc(s,a,al,dal,a2):
        r=s.r;V=(1-al)/2*s.Vll-dal/4*s.Nll;v=(1-al)/2*s.Vlh-dal/4*s.Nlh;Wt=al**2/(8*a)+(1-al)**2/(8*a2);hh=np.array([h*(h+1) for h in s.hs])[:,None]/(2*r*r);gap=hh*(1-a-a2)+s.UR+s.tv-Wt-s.t;s.mg=gap.min();g=.5*(gap+np.sqrt(gap**2+4e-4));out=V+np.einsum('ahr,bhr,hr->abr',v,v,1/g,optimize=True);W=al**2/(8*a)
        for i,l in enumerate(s.ls): out[i,i]+=W+l*(l+1)*a/(2*r*r)
        return out,np.maximum(.004-gap,0)**2
    def par(s,z):
        nk=s.nk;S=lambda q:1/(1+np.exp(-q));a_=.985*S(z[:nk])+.002;b_=np.insert(z[nk:2*nk-1],s.i0,1.) if s.fix else z[nk:2*nk];s2=S(z[-nk:]);return a_,b_,s2
    def ev(s,z,be=200.,nv=3):
        nk=s.nk;a_,b_,s2=s.par(z);a=a_@s.H;al=b_@s.H;dal=b_@s.dH;fr=(s2@s.H)*.97+.01;a2=(1-a)*fr;O,pen=s.loc(a,al,dal,a2);n=s.n;H=s.T0.copy();K=.5*(s.G*(a*s.w))@s.G.T
        for i in range(len(s.ls)):
            for j in range(len(s.ls)): H[i*n:(i+1)*n,j*n:(j+1)*n]-=(s.U*(O[i,j]*s.w))@s.U.T
            H[i*n:(i+1)*n,i*n:(i+1)*n]-=K
        e,u=sl.eigh(H,subset_by_index=[0,nv-1]);wt=np.exp(-be*(e-e[0]));Z=wt.sum();val=e[0]-np.log(Z)/be;wt/=Z;h=1e-6;dO=[];dP=[]
        for q in range(4):
            p=[a,al,dal,a2];m_=[a,al,dal,a2];p[q]=p[q]+h;m_[q]=m_[q]-h;A,P1=s.loc(*p);B,P2=s.loc(*m_);dO.append((A-B)/(2*h));dP.append((P1-P2).sum(0)/(2*h))
        s.loc(a,al,dal,a2);D=0;gk=0
        for q in range(nv): f=np.array([u[i*n:(i+1)*n,q]@s.U for i in range(len(s.ls))]);g=np.array([u[i*n:(i+1)*n,q]@s.G for i in range(len(s.ls))]);D=D+wt[q]*np.einsum('ir,jr->ijr',f,f)*s.w;gk=gk+wt[q]*.5*(g**2).sum(0)*s.w
        RHO=300.;c=[-np.einsum('ijr,ijr->r',x,D)-RHO*p for x,p in zip(dO,dP)];ga=c[0]-gk-c[3]*fr;gA=(s.H@ga)*(a_-.002)*(1-(a_-.002)/.985);gB=s.H@c[1]+s.dH@c[2];gS=(s.H@(c[3]*(1-a)*.97))*s2*(1-s2)
        if s.fix: gB=np.delete(gB,s.i0)
        return val-RHO*pen.sum(),np.r_[gA,gB,gS],e[0]
    def opt(s,t=0.,it=200,z=None,wd=(.4,.9),field=(0,1)):
        s.t=t;best=(-9,);lg=lambda p:np.log(p/(1-p))
        for fx in field:
            s.fix=bool(fx)
            for w0 in wd if fx else (0,):
                    pass
            for w0 in wd if fx else (0,):
                b0=np.exp(-(np.log(s.k/s.y)/w0)**2) if fx else 0*s.k;a0=np.clip(.45*s.k/1.2,.02,.9)*np.clip(b0,0.01,1);z0=np.r_[lg(a0),np.delete(b0,s.i0) if fx else b0,lg(np.clip(.35+.62*s.k**2/(s.k**2+4.),.05,.96))];nb=s.nk-1 if fx else s.nk
                for be in (100,800):
                    f=lambda q:tuple(-x*50 for x in s.ev(q,be)[:2]);z0=minimize(f,z0,jac=True,method='L-BFGS-B',bounds=[(-8,7)]*s.nk+[((-.5,2.5) if fx else (0.,0.9))]*nb+[(-7,7)]*s.nk,options=dict(maxiter=it)).x
                e=s.ev(z0,800)[2]
                if e>best[0] and s.mg>0: best=(e,z0,round(float(s.mg),4),fx,w0)
        return best
if __name__=='__main__':
    tag='b';v=pickle.load(open('ofb_%s.pkl'%tag,'rb'))['bv'];kq.LMX[0]=4;t,x,lo_,k=run(v,lm=4,EXT=(.08,60,10),nb=(4,)*5,show=False);cf=CF(k);kn=k.ys;N=len(kn);X=np.zeros((N,N));I=[i for i in range(N) for j in range(i)];J=[j for i in range(N) for j in range(i)];X[I,J]=x;X[J,I]=-x
    for y in map(float,sys.argv[1].split(',')):
        t0=time.time();b=cf.basis(y);tv=np.interp(b.Q.r,kn,X@np.array([np.interp(y,kn,np.eye(N)[i]) for i in range(N)]));ex=low(cf,b,y,tv,8,(0,))[0];out=[]
        for L in (1,2,3): o=R3(cf,b,y,tv,L).opt();out.append((L,round(float(o[0]),4))+tuple(o[2:]))
        print('y %.2f'%y,'exact(8) %.4f'%ex,out,'%.0fs'%(time.time()-t0),flush=True)
