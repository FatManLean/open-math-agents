"""FULL FIBRE joint optimisation: tau + per-y fields (a, al, a2); channels m=0, l<=L(y) exact, tail l>L local.  max t"""
from ff2 import *
from rl3 import ckc
from multiprocessing import Pool
import os,richfe
TAG=os.environ.get('TAG','c');NP=int(os.environ.get('NP','2'))
YS=np.array([.012,.025,.045,.08,.13,.2,.3,.42,.56,.72,.9,1.12,1.4,1.75,2.15,2.6,3.1,3.7,4.4,5.3,6.4,7.8,9.5,12.,15.5,20.,28.,45.,80.,160.,320.])
LMX_=int(os.environ.get('LMAX','9'))
def LY(y): return min(LMX_,LY0(y))
def LY0(y): return 2 if y<.25 else 3 if y<.35 else 4 if y<2.7 else int(os.environ.get('LB','4'))
v=pickle.load(open('ofb_%s.pkl'%TAG,'rb'))['bv'];kq.LMX[0]=4;T_,X_,low_,K_=run(v,lm=4,EXT=(.08,60,10),nb=(4,)*5,show=False);cf=CF(K_);kn=K_.ys;N=len(kn);I_=np.array([i for i in range(N) for j in range(i)]);J_=np.array([j for i in range(N) for j in range(i)]);NT=len(I_);G_=K_.g
def kpfe(b,l):
    """exact exchange K_P (same spin, closed shell P) in the FE basis"""
    r,w=b.Q.r,b.Q.w;lo=np.minimum(r[:,None],r[None]);hi=np.maximum(r[:,None],r[None]);K=0;Wt=np.outer(w,w)
    for a,ps in ((0,cf.pf[0]),(1,cf.pf[1])):
        for p in ps:
            f=np.interp(r,cf.rg,p)
            for q in range(abs(l-a),l+a+1,2):
                from sympy.physics.wigner import wigner_3j as w3
                c=float(w3(l,q,a,0,0,0)**2)*(2*a+1);K=K+c*np.outer(f,f)*lo**q/hi**(q+1)
    return b.FU@(K*Wt)@b.FU.T
def withKP(b):
    U=b.FU;r,w=b.Q.r,b.Q.w
    if os.environ.get('PHI','')=='loc':
        # C_1sQ, C_2sQ := local operator ; W_x included
        G=b.FG;H=.5*(G*w)@G.T+(U*(b.UR*w))@U.T;P=np.array([U@(w*np.interp(r,cf.rg,p)) for p in cf.pf[0]]);N_=np.linalg.inv(P@P.T);Q_=np.eye(len(H))-P.T@N_@P;old=b.Cl[0];b.Cl[0]=Q_@old@Q_+P.T@N_@P@old@P.T@N_@P+Q_@H@P.T@N_@P+P.T@N_@P@H@Q_
    if os.environ.get('EXCH','')=='loc': return b
    WZ=np.interp(np.log(r),np.log(KW_),cf.f.wz)
    for l in range(2 if os.environ.get('EXCH','')=='l1' else 6):
        D=(U*(WZ*w))@U.T-kpfe(b,l)
        if l<2: P=np.array([U@(w*np.interp(r,cf.rg,p)) for p in cf.pf[l]]);Q_=np.eye(len(D))-P.T@np.linalg.solve(P@P.T,P);D=Q_@D@Q_
        b.Cl[l]=b.Cl[l]+D
    return b
class YP:
    def __init__(s,y,n=4):
        s.y=y;b=s.b=withKP(cf.basis(y,n=n));r=s.r=b.Q.r;s.w=b.Q.w;s.U=b.FU;s.G=b.FG;s.UR=b.UR;L=s.L=LY(y);k=s.k=b.ak[0];nk=s.nk=len(k);H=s.H=np.array([np.interp(r,k,np.eye(nk)[i]) for i in range(nk)]);ins=(r>k[0])&(r<k[-1]);ix=np.clip(np.searchsorted(k,r)-1,0,nk-2);dk=np.diff(k);dH=np.zeros((nk,len(r)));j=np.arange(len(r));dH[ix[ins],j[ins]]=-1/dk[ix[ins]];dH[ix[ins]+1,j[ins]]=1/dk[ix[ins]];NH=10
        lo=np.minimum(r,y);hi=np.maximum(r,y);Kx=2*L+NH+3;wk=[lo**q/hi**(q+1) for q in range(Kx+1)];nr=[r*wk[q]-y*((q/(2*q-1)*wk[q-1] if q else 0)+(q+1)/(2*q+3)*wk[q+1]) for q in range(Kx)];ls=s.ls=list(range(L+1));hs=s.hs=list(range(L+1,L+1+NH));n=s.n=len(s.U);s.nc=len(ls)
        f=lambda A,l,h:sum(ckc(l,q,h,0)*A[q] for q in range(abs(l-h),l+h+1,2));s.Vll=np.array([[f(wk,l,h) for h in ls] for l in ls]);s.Nll=np.array([[f(nr,l,h) for h in ls] for l in ls]);s.Vlh=np.array([[f(wk,l,h) for h in hs] for l in ls]);s.Nlh=np.array([[f(nr,l,h) for h in hs] for l in ls]);CG_=int(os.environ.get('CGAP','0'));s.hh=np.array([(min(h*(h+1),(L+1+CG_-1)*(L+2+CG_-1)) if CG_ else h*(h+1)) for h in hs])[:,None]/(2*r*r);s.cl=np.array([l*(l+1) for l in ls])[:,None]/(2*r*r)
        # variables z=(a, al, a2) at knots; local params (a,al,dal,a2,tau)
        s.nz=3*nk;D=np.zeros((5,s.nz,len(r)));D[0,:nk]=H;D[1,nk:2*nk]=H;D[2,nk:2*nk]=dH;D[3,2*nk:]=H;s.D=D;s.ht=np.array([np.interp(r,kn,np.eye(N)[i]) for i in range(N)]);s.hy=np.array([np.interp(y,kn,np.eye(N)[i]) for i in range(N)]);s.D4=s.ht[I_]*s.hy[J_][:,None]-s.ht[J_]*s.hy[I_][:,None]
    def O(s,p,t,D=None):
        a,al,dal,a2,tv=p;g=s.hh*(1-a-a2)+s.UR+tv-t-al**2/(8*a)-(1-al)**2/(8*a2)
        if g.min()<=1e-4: return None
        v_=(1-al)/2*s.Vlh-dal/4*s.Nlh;out=(1-al)/2*s.Vll-dal/4*s.Nll+np.einsum('ahr,bhr,hr->abr',v_,v_,1/g,optimize=True);i=np.arange(s.nc);out[i,i]+=al**2/(8*a)+s.cl*a;s.g_=g
        if D is None: return out
        z=np.zeros_like(a);v1=np.array([z+0*s.Vlh[0,0]]*1);dv=[None,-s.Vlh/2,-s.Nlh/4,None,None];dg=np.array([-s.hh+al**2/(8*a*a),np.broadcast_to(-al/(4*a)+(1-al)/(4*a2),g.shape),0*g,-s.hh+(1-al)**2/(8*a2**2),0*g+1]);ddg=np.zeros((5,5,len(a)));ddg[0,0]=-al**2/(4*a**3);ddg[0,1]=ddg[1,0]=al/(4*a*a);ddg[1,1]=-1/(4*a)-1/(4*a2);ddg[1,3]=ddg[3,1]=-(1-al)/(4*a2**2);ddg[3,3]=-(1-al)**2/(4*a2**3)
        # first derivative matrices F^alpha_ij(r)
        F=np.zeros((5,s.nc,s.nc,len(a)));vg=v_/g
        for q in range(5): F[q]-=np.einsum('ahr,bhr,hr->abr',vg,vg,dg[q],optimize=True)
        for q in (1,2): X=np.einsum('ahr,bhr->abr',dv[q],vg,optimize=True);F[q]+=X+X.transpose(1,0,2)
        F[1]+=-s.Vll/2;F[2]+=-s.Nll/4;F[0][i,i]+=-al**2/(8*a*a)+s.cl;F[1][i,i]+=al/(4*a)
        # second derivative of sum D_ij O_ij ; D(ch,ch,r)
        Dv=np.einsum('abr,bhr->ahr',D,v_,optimize=True);Nh=(v_*Dv).sum(0);N1=np.zeros((5,)+g.shape);N1[1]=2*(dv[1]*Dv).sum(0);N1[2]=2*(dv[2]*Dv).sum(0);HH=np.zeros((5,5,len(a)))
        for q in (1,2):
            for q2 in (1,2): HH[q,q2]+=(2*np.einsum('ahr,abr,bhr->hr',dv[q],D,dv[q2],optimize=True)/g).sum(0)
        HH-=np.einsum('ahr,bhr,hr->abr',N1,dg,1/g**2,optimize=True)+np.einsum('ahr,bhr,hr->abr',dg,N1,1/g**2,optimize=True);HH+=2*np.einsum('ahr,bhr,hr->abr',dg,dg,Nh/g**3,optimize=True)-ddg*(Nh/g**2).sum(0);tr=np.einsum('aar->r',D);HH[0,0]+=tr*al**2/(4*a**3);HH[0,1]-=tr*al/(4*a*a);HH[1,0]-=tr*al/(4*a*a);HH[1,1]+=tr/(4*a);return out,F,HH
    def ev(s,x,t,z,mu,der=True,Rs=None):
        nk=s.nk;a_,al_,b_=z[:nk],z[nk:2*nk],z[2*nk:];c1,c2,c3=a_-1e-3,b_-1e-3,.995-a_-b_
        if min(c1.min(),c2.min(),c3.min())<=0: return None
        p=np.einsum('ajr,j->ar',s.D,z);p[4]=x@s.D4
        n,nc=s.n,s.nc;w=s.w;val=mu*(np.log(c1).sum()+np.log(c2).sum()+np.log(c3).sum())-1e-8*(z**2).sum();R=s.O(p,t)
        if R is None: return None
        val+=mu*(np.log(s.g_[0])*s.gw).sum();M=np.zeros((n*nc,)*2);K=.5*(s.G*(p[0]*w))@s.G.T;TT=(s.U*((p[4]-t)*w))@s.U.T
        for i in range(nc):
            for j in range(nc): M[i*n:(i+1)*n,j*n:(j+1)*n]=-(s.U*(R[i,j]*w))@s.U.T
            M[i*n:(i+1)*n,i*n:(i+1)*n]+=s.b.Cl[s.ls[i]]+TT-K
        try: Lc=np.linalg.cholesky(M)
        except np.linalg.LinAlgError: return None
        val+=mu*2*np.log(np.diag(Lc)).sum();cost=0.
        if Rs is not None: XR=sl.solve_triangular(Lc,Rs,lower=True,check_finite=False);cost=(XR*XR).sum();val-=cost
        if not der: return (val,cost)
        sw=np.sqrt(w);nr=len(s.r);LUs=[];Bl=np.zeros((n*nc,nc*nr));Bg=np.zeros((n*nc,nc*nr))
        for i in range(nc): Bl[i*n:(i+1)*n,i*nr:(i+1)*nr]=s.U*sw;Bg[i*n:(i+1)*n,i*nr:(i+1)*nr]=s.G*sw
        A=sl.solve_triangular(Lc,Bl,lower=True,check_finite=False);B=sl.solve_triangular(Lc,Bg,lower=True,check_finite=False);S0=(A.T@A).reshape(nc,nr,nc,nr);S1=(A.T@B).reshape(nc,nr,nc,nr);S2=(B.T@B).reshape(nc,nr,nc,nr);T0_,T1_,T2_=mu*S0,mu*S1,mu*S2;D00,D22=T0_,T2_
        if Rs is not None: q0=A.T@XR;q2=B.T@XR;Q0=(q0@q0.T).reshape(nc,nr,nc,nr);Q1=(q0@q2.T).reshape(nc,nr,nc,nr);Q2=(q2@q2.T).reshape(nc,nr,nc,nr);D00=mu*S0+Q0;D22=mu*S2+Q2;T0_=mu*S0+2*Q0;T1_=mu*S1+2*Q1;T2_=mu*S2+2*Q2
        rr=np.arange(nr);D=D00[:,rr,:,rr].transpose(1,2,0);g2=np.einsum('irir->r',D22);_,F,HH=s.O(p,t,D)
        # gradient of value wrt local params: -sum D_ij F^a_ij ; tau: + tr D
        gl=-np.einsum('aijr,ijr->ar',F,D);tr=np.einsum('iir->r',D);gl[4]+=tr;gl[0]-=.5*g2
        # potential derivative matrices P^a_ij = -F^a_ij (+delta for tau) ; kinetic -1/2 for a
        PM=-F;i=np.arange(nc);PM[4][i,i]+=1.
        # Hess: -mu sum P^a_ij(r) S0_jk(r,r') P^b_kl(r') S0_li(r',r) ...
        Hl=np.zeros((5,5,nr,nr));Y=np.einsum('aijr,jrkR->airkR',PM,S0,optimize=True)   # (a,i,r,k,R)
        Y2=np.einsum('bklR,lRir->bkRir',PM,T0_,optimize=True)
        HX=np.einsum('airkR,bkRir->abrR',Y,Y2,optimize=True);Hl-=.5*(HX+HX.transpose(1,0,3,2))
        Z1=.5*(np.einsum('aijr,jrkR,irkR->arR',PM,S1,T1_,optimize=True)+np.einsum('aijr,jrkR,irkR->arR',PM,T1_,S1,optimize=True));Hl[:,0]-=-.5*Z1;Hl[0,:]-=-.5*Z1.transpose(0,2,1);Hl[0,0]-=.25*np.einsum('irkR,irkR->rR',S2,T2_,optimize=True)
        gz=np.einsum('ajr,ar->j',s.D,gl);gt=s.D4@gl[4];gT=-gl[4].sum()
        # barrier for the first gap
        g0=s.g_[0];wg=mu*s.gw;a,al,dal,a2,tv=p;dg=np.array([-s.hh[0]+al**2/(8*a*a),-al/(4*a)+(1-al)/(4*a2),0*a,-s.hh[0]+(1-al)**2/(8*a2**2),0*a+1]);gb=dg*wg/g0;Hb=-np.einsum('ar,br->abr',dg,dg)*wg/g0**2;c=wg/g0;Hb[0,0]-=c*al**2/(4*a**3);Hb[0,1]+=c*al/(4*a*a);Hb[1,0]+=c*al/(4*a*a);Hb[1,1]-=c*(1/(4*a)+1/(4*a2));Hb[1,3]-=c*(1-al)/(4*a2**2);Hb[3,1]-=c*(1-al)/(4*a2**2);Hb[3,3]-=c*(1-al)**2/(4*a2**3)
        gz+=np.einsum('ajr,ar->j',s.D,gb);gt+=s.D4@gb[4];gT-=gb[4].sum();HD=-HH+Hb
        Hz=np.zeros((s.nz,s.nz));Ht=np.zeros((s.nz,NT+1));DD=s.D
        E=np.concatenate([s.D4,-np.ones((1,nr))])
        for q in range(5):
            Hl[q][:,rr,rr]+=HD[q]
        L1=np.einsum('ajr,abrR->jbR',DD[:4],Hl[:4],optimize=True);Hz=np.einsum('jbR,bkR->jk',L1[:,:4],DD[:4],optimize=True);Ht=L1[:,4]@E.T;H0=E@Hl[4,4]@E.T;g_0=np.r_[gt,gT]
        for q,(cc,sg) in enumerate(((c1,None),(c2,None))): o=q*2*nk;ii=np.arange(nk)+o;gz[ii]+=mu/cc;Hz[ii,ii]-=mu/cc**2
        ia=np.arange(nk);ib=ia+2*nk;gz[ia]-=mu/c3;gz[ib]-=mu/c3;Hz[ia,ia]-=mu/c3**2;Hz[ib,ib]-=mu/c3**2;Hz[ia,ib]-=mu/c3**2;Hz[ib,ia]-=mu/c3**2;gz-=2e-8*z;ii=np.arange(s.nz);Hz[ii,ii]-=2e-8
        return val,cost,g_0,H0,gz,Hz,Ht
    def z0(s):
        k,y=s.k,s.y;a2=np.clip(.25+.66*k**2/(k**2+3.),.05,.92)
        if y>2.7: b0=.6*np.exp(-(np.log(k/y)/.6)**2);a=np.clip(.6*a2*b0/(.4+b0),.003,.6);a2=np.clip(a2-a,.02,.95)
        else: b0=0*k;a=0*k+.004;a2=np.clip(.2+.6*k**2/(k**2+2.),.05,.9)
        return np.r_[a,b0,a2]
PS=[YP(y,int(os.environ.get('NN','6'))) for y in YS]
for s in PS: s.gw=np.minimum(s.w/(s.r+.1),1.)*.3
def work(a): iy,x,t,z,mu,der=a;return PS[iy].ev(x,t,z,mu,der)
LAM=[1e-3]
from fs_step import step
def total(P,x,t,Z,mu,der): return P.map(work,[(iy,x,t,Z[iy],mu,der) for iy in range(len(YS))],chunksize=1)
def loop(P,x,t,Z,mus,maxt,out,tol=5.):
    t0=time.time()
    for mu in mus:
        LAM[0]=min(LAM[0],1e-3)
        while any(q is None for q in total(P,x,t,Z,mu,False)): t-=.01
        for it in range(150):
            res=total(P,x,t,Z,mu,True);val=t+sum(r_[0] for r_ in res)-1e-7*(x*x).sum();g0=sum(r_[2] for r_ in res);g0[-1]+=1;g0[:-1]-=2e-7*x;H0=sum(r_[3] for r_ in res);H0[np.arange(NT),np.arange(NT)]-=2e-7
            while True:
                d,dz,dec=step(res,g0,H0,LAM[0]);h=1.
                while h>2e-3:
                    xn,tn,Zn=x+h*d[:-1],t+h*d[-1],[z+h*q for z,q in zip(Z,dz)];rn=total(P,xn,tn,Zn,mu,False)
                    if all(q is not None for q in rn) and tn+sum(q[0] for q in rn)-1e-7*(xn*xn).sum()>=val+.05*h*dec: break
                    h*=.35
                else:
                    if LAM[0]>1e4: break
                    LAM[0]=max(LAM[0]*15,1e-7);continue
                break
            if h<=2e-3: break
            LAM[0]=min(LAM[0]*3,1e4) if h<.13 else max(LAM[0]/5,1e-9) if h>.9 else LAM[0];x,t,Z=xn,tn,Zn
            if it%5==0: print('  mu %.0e it %d t %.5f dec/mu %.1f h %.2f lam %.0e %.0fs'%(mu,it,t,dec/mu,h,LAM[0],time.time()-t0),flush=True);pickle.dump(dict(v=v,x=x,t=t,Z=Z,ys=YS,kn=kn),open(out,'wb'))
            if (dec<tol*mu and LAM[0]<.05) or time.time()-t0>maxt: break
        print('mu %.0e t %.5f it %d dec/mu %.1f %.0fs'%(mu,t,it,dec/mu,time.time()-t0),flush=True);pickle.dump(dict(v=v,x=x,t=t,Z=Z,ys=YS,kn=kn),open(out,'wb'))
        if time.time()-t0>maxt: break
    return x,t,Z
if __name__=='__main__':
    x=X_.copy();Z=[s.z0() for s in PS];t=-.3
    if len(sys.argv)>3: q=pickle.load(open(sys.argv[3],'rb'));x,t,Z=q['x'],q['t']-.002,q['Z']
    print('global-basis t %.4f'%T_,flush=True)
    if len(sys.argv)<=3:
        while any(PS[i].ev(x,t,Z[i],1e-3,False) is None for i in range(len(YS))): t*=1.4
        print('start t',t,flush=True)
    with Pool(NP) as P: loop(P,x,t,Z,(1e-3,2e-4,5e-5,1.2e-5,3e-6,1e-6) if len(sys.argv)<=3 else (3e-5,1e-5,3e-6,1e-6),float(sys.argv[2]),sys.argv[1])
