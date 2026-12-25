"""per-y Levenberg-Newton: maximise -Tr(T^-1 R) + mu logdet T (t0 fixed), fields RJ order J"""
from sj2 import *
import sj2
from rich2 import RJ
def lmopt(iy,q,tv,z,R,t0,mus,eps,itmax=60,show=False,lams=1e-6):
    b=S.b[iy];r=b.Q.r;w=b.Q.w;o=q.o;nact=o[2];lam=lams;UR=S.f.U(np.maximum(b.rq,1e-6));UR[0]=0.;nl=LMAX+1;info=None
    def ev(z,mu,ep,der=True):
        a=z[:nact]
        if a.min()<=1e-3 or a.max()>=1: return (-np.inf,0)
        val=mu*(np.log(a-1e-3)+np.log(1-a)).sum()-1e-8*(z[nact:]**2).sum();O=q.W(z,ep,der);W,L=O[:2];cost=0.
        if der:
            G,HH=O[2:];Dp=-(np.einsum('ar,ajr->jr',G,q.D)-q.gD);Dk=-.5*q.D[0];g=np.zeros(len(z));Hh=np.zeros((len(z),)*2);g[:nact]+=mu*(1/(a-1e-3)-1/(1-a));g[nact:]-=2e-8*z[nact:];ii=np.arange(nact);Hh[ii,ii]-=mu*(1/(a-1e-3)**2+1/(1-a)**2);jj=np.arange(nact,len(z));Hh[jj,jj]-=2e-8;D0=0
        for l in range(nl):
            U,Gr=b.Q.U[min(l,2)],b.Q.G[min(l,2)];ll=l*(l+1)/(2*r*r);M=.5*(Gr*((1-L[0])*w))@Gr.T+(U*((UR+tv-t0-W+ll*(1-L[1]))*w))@U.T
            try: Lc=np.linalg.cholesky(M)
            except np.linalg.LinAlgError: return (-np.inf,0)
            val+=mu*2*np.log(np.diag(Lc)).sum();Rl=R[l] if R is not None else None
            if Rl is not None: X=sl.solve_triangular(Lc,Rl,lower=True);cost+=(X*X).sum()
            if der:
                LU=sl.solve_triangular(Lc,U*np.sqrt(w),lower=True);LG=sl.solve_triangular(Lc,Gr*np.sqrt(w),lower=True);S0=LU.T@LU;S1=LU.T@LG;S2=LG.T@LG
                if Rl is not None: A0=LU.T@X;A2=LG.T@X;Q0=A0@A0.T;Q1=A0@A2.T;Q2=A2@A2.T
                else: Q0=Q1=Q2=0.
                d0=np.diag(mu*S0+Q0).copy();d1=np.diag(mu*S2+Q2).copy();B0=S0*(mu*S0+2*Q0);B1=S1*(mu*S1)+Q1*S1*2;B2=S2*(mu*S2+2*Q2);Xp=Dp-ll*q.D[1];g+=Xp@d0+Dk@d1;XS=Xp@B0+Dk@B1.T;XG=Xp@B1+Dk@B2;Hh-=XS@Xp.T+XG@Dk.T;D0=D0+d0
        val-=cost
        if der: HD=np.einsum('abr,bjr->ajr',HH*D0,q.D);Hh-=np.einsum('air,ajr->ij',q.D,HD);return val,cost,g,Hh
        return (val,cost)
    for mu,ep in zip(mus,eps):
        if ev(z,mu,ep,False)[0]==-np.inf: return None
        for it in range(itmax):
            v,cost,g,Hh=ev(z,mu,ep);sc=1/np.sqrt(np.abs(np.diag(Hh))+1e-14);A=-Hh*np.outer(sc,sc);h=1.
            while True:
                try: d=sc*sl.cho_solve(sl.cho_factor(A+lam*np.eye(len(A))),sc*g);break
                except np.linalg.LinAlgError: lam=max(lam*10,1e-9)
            dec=g@d
            while h>1e-6:
                vn,cn=ev(z+h*d,mu,ep,False)
                if vn>=v+.1*h*dec: break
                h*=.5
            else:
                lam=max(lam*30,1e-8)
                if lam>1e4: break
                continue
            lam=min(lam*4,1e4) if h<.2 else max(lam/6,1e-11) if h>.9 else lam;z=z+h*d
            if dec<max(.3*mu,1e-3*cost): break
        if show: print('   mu %.0e it %d cost %.5f dec/cost %.1e'%(mu,it,cn,dec/max(cn,1e-12)),flush=True)
    return z,cn
def up(q1,q2,z):
    """prolong z from order J1 to J2"""
    J1,J2=q1.J,q2.J;y=np.zeros(q2.nz);a,b=q1.o,q2.o;y[:a[3]]=z[:a[3]]
    for j in range(J1+1): y[b[3+j]:b[4+j]]=z[a[3+j]:a[4+j]]
    for j in range(J1): y[b[4+J2+j]:b[5+J2+j]]=z[a[4+J1+j]:a[5+J1+j]]
    return y
def from1(q,z):
    """from the old RY layout (ar,as,al,be,de,ga) to RJ(1): de0=ga, de1=de, be1=-be"""
    n=len(q.k);o=np.cumsum([0,n,n,n-1,n,n,n]);y=np.zeros(q.nz);b=q.o;y[:o[3]]=z[:o[3]];y[b[3]:b[4]]=z[o[5]:o[6]];y[b[4]:b[5]]=z[o[4]:o[5]];y[b[4+q.J]:b[5+q.J]]=-z[o[3]:o[4]];return y
def exactZ(iy,tau,t0,Ycache=True):
    """exact Z blocks (coupled channels) and factor, grouped by M"""
    b=S.b[iy];r=b.Q.r;w=b.Q.w;y=S.y[iy];hy=S.Hy[:,iy];tv=(tau@hy)@HT[iy];b.ur=S.f.U(np.maximum(b.rq,1e-6));b.ur[0]=0.;out={};lo=np.minimum(r,y);hi=np.maximum(r,y);FM={}
    for M in range(3):
        ls=list(range(M,LMAX+1));ns=[S.UG(b,l)[0].shape[0] for l in ls];o=np.cumsum([0]+ns);H=np.zeros((o[-1],)*2)
        for i,l in enumerate(ls):
            H[o[i]:o[i+1],o[i]:o[i+1]]+=S.Tl(iy,l,tv,0*r,0*r,0*r)-t0*np.eye(ns[i])
            for j,l2 in enumerate(ls):
                v=sum(ck(l,kk,l2,M)*lo**kk/hi**(kk+1) for kk in range(abs(l-l2),l+l2+1,2));H[o[i]:o[i+1],o[j]:o[j+1]]-=.5*(S.UG(b,l)[0]*(v*w))@S.UG(b,l2)[0].T
        FM[M]=(o,sl.cho_factor(H))
    return FM
def groups(iy):
    """YYc grouped: list of (si,M,wt,[(l,nz,Y)])"""
    g=[];cur=None
    for si,wt,l,nz,Y in YYc[iy]:
        if cur is None or cur[0]!=si or l<=cur[3][-1][0]: cur=[si,None,wt,[]];g.append(cur)
        cur[3].append((l,nz,Y))
    return g
