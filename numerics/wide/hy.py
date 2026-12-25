"""sharp half in Hylleraas coordinates, sector L=0.  F: functions F(r1,r2,s)/(4 pi)."""
import sys
from math import comb
from e1n import *
from scipy.interpolate import CubicSpline
from scipy.optimize import nnls
class RAD:
    """radial functions on a dense grid (value, first, second derivative), cumulative integrals"""
    def __init__(s,n=5000,a=1e-5,b=45.): s.x=np.linspace(np.log(a),np.log(b),n);s.r=np.exp(s.x);s.h=s.x[1]-s.x[0]
    def cum(s,f):
        g=f*s.r;c=CubicSpline(s.x,g).antiderivative()(s.x);return c   # int_a^r f dr
G=RAD();rg=G.r
def avg(sig,u=0):
    """angular average of s^sig (times u^u) as list (coef, power of r>, power of r<)"""
    if u==0: m=sig+2;return [(comb(m,j)/m,m-j-1,j-1) for j in range(1,m+1,2)]
    out={}
    for c,p,q in avg(sig,u-1): out[p+1,q-1]=out.get((p+1,q-1),0)+c/2;out[p-1,q+1]=out.get((p-1,q+1),0)+c/2
    for c,p,q in avg(sig+2,u-1): out[p-1,q-1]=out.get((p-1,q-1),0)-c/2
    return [(c,p,q) for (p,q),c in out.items() if abs(c)>1e-14]
def conv(g,sig,u=0):
    """r2 -> int g(r1) <s^sig u^u> r1^2 dr1"""
    o=0
    for c,p,q in avg(sig,u):
        a=G.cum(g*rg**(q+2));b=G.cum(g*rg**(p+2));o=o+c*(rg**p*a+rg**q*(b[-1]-b))
    return o
class SYS:
    def __init__(s,fn,nR=36,nq=14,ns=10):
        v=pickle.load(open(fn,'rb'))['bv'];w=np.zeros(14);w[:6]=v[:6];w[6]=v[6];w[7]=np.log(2e-4);w[9:14]=v[7:12];g=NF(4,(4,)*5,(.25,40),ext=(.12,60,8));g.fitW();g.mix={(1,0):'m0',(0,0):'zero'};g.S.prep(getx('F',w));s.g=g;s.C=g.S.Cm;A=g.A;s.A=A
        # STO fits of the orbitals
        def fit(y,n,zs):
            f=y/(A.r*A.sw);M=np.array([A.r**(n)*np.exp(-z*A.r) for z in zs]).T;W=(A.r*A.sw)[:,None];c=np.linalg.lstsq(M*W,f*W[:,0],rcond=1e-13)[0];return c,np.abs(M@c-f).max()
        zs=np.array([.9,1.4,2.1,3.2,4.8,7.5,9.2,14.,25.]);zp=np.array([.7,1.05,1.6,2.4,3.6,5.5,9.,16.]);s.P=[]
        for j,(y,n,z) in enumerate(((A.S[:,0],0,zs),(A.S[:,1],0,zs),(A.p,1,zp))):
            c,e=fit(y,n,z);f=sum(a*rg**n*np.exp(-b*rg) for a,b in zip(c,z));N=1/np.sqrt(G.cum(f*f*rg**2)[-1]);c=c*N
            f0=sum(a*rg**n*np.exp(-b*rg) for a,b in zip(c,z));f1=sum(a*(n*rg**(n-1.)-b*rg**n)*np.exp(-b*rg) for a,b in zip(c,z));f2=sum(a*(n*(n-1)*rg**(n-2.)-2*b*n*rg**(n-1.)+b*b*rg**n)*np.exp(-b*rg) for a,b in zip(c,z));s.P.append((f0,f1,f2,n));print('orbital',j,'fit err %.1e'%e)
        a,b=s.P[0],s.P[1];o=G.cum(a[0]*b[0]*rg**2)[-1];s.P[1]=tuple([b[i]-o*a[i] for i in range(3)])+(0,);N=1/np.sqrt(G.cum(s.P[1][0]**2*rg**2)[-1]);s.P[1]=tuple(N*q for q in s.P[1][:3])+(0,)
        R=[q[0] for q in s.P];Y0=lambda f:conv(f,-1)
        J=2*Y0(R[0]**2)+2*Y0(R[1]**2)+6*Y0(R[2]**2);y0=Y0(R[2]**2)
        t2=G.cum(R[2]**2*rg**4);t3=G.cum(R[2]**2/rg);Y2=t2/rg**3+rg**2*(t3[-1]-t3)
        nz=lambda f:f/G.cum(f*rg**2)[-1];D=[R[2]**2,R[1]**2,R[0]**2,nz(R[2]**2*rg**2),nz(R[2]**2/rg),nz(R[2]**2*rg**4)];Ve=sum(e*Y0(d) for e,d in zip(w[:6],D))
        KWl=np.log(KW_);Wx=np.interp(np.log(rg),KWl,g.wz);s.U=-A.Z/rg+J-(y0+.4*Y2)-Ve+w[6]-Wx
        D5=[R[2]**2,R[1]**2,nz(R[2]**2*rg**2),nz(R[2]**2/rg),nz(R[2]**2*rg**4)];ph=sum(e*Y0(d) for e,d in zip(w[9:14],D5))
        ls=[0,0,1];hp=[-.5*(q[2]+2*q[1]/rg)+(l*(l+1)/(2*rg**2)+s.U)*q[0] for q,l in zip(s.P,ls)];s.ls=ls;I=lambda f,g_:G.cum(f*g_*rg**2)[-1]
        # c_i : from the matrices (coefficients of C_PQ in the channel basis) -> functions on the grid
        A_=[];s.Bm=np.zeros((3,3))
        cf=[0*rg,ph*R[1],None]
        # c_2p = Q(F_P - V_eta)2p : F_P 2p with exchange
        K=lambda f,l:0
        def exch(f,l):
            o=0
            for j,(q,lj) in enumerate(zip(s.P,ls)):
                for k in range(abs(l-lj),l+lj+1,2):
                    d=q[0]*f;a=G.cum(d*rg**(k+2));b_=G.cum(d*rg**(1-k));o=o+(2*lj+1)*c3(l,k,lj)*q[0]*(a/rg**(k+1)+rg**k*(b_[-1]-b_))
            return o
        FP=-.5*(s.P[2][2]+2*s.P[2][1]/rg)+(1/rg**2-A.Z/rg+J)*R[2]-exch(R[2],1);cf[2]=FP-Ve*R[2]
        for i in range(3):
            c=cf[i]
            for j in range(3):
                if ls[j]==ls[i]: c=c-I(c,R[j])*R[j]
            cf[i]=c
        s.cf=cf
        CP=np.zeros((3,3));CP[:2,:2]=s.C[0][:2,:2];CP[2,2]=s.C[1][0,0];hm=np.array([[I(R[i],hp[j]) if ls[i]==ls[j] else 0 for j in range(3)] for i in range(3)]);s.B=hm+CP;s.A_=[cf[i]-hp[i] for i in range(3)];print('C_P',CP.round(3).tolist(),'<p_i|h|p_j>',hm.round(3).tolist())
        print('check c_2s norm',I(cf[1],cf[1]),np.sum(s.C[0][1,2:]**2),'c_2p',I(cf[2],cf[2]),np.sum(s.C[1][0,1:]**2))
        # quadrature
        x,wx=np.polynomial.legendre.leggauss(nR);ed=np.log(np.array([1e-3,.05,.3,1.2,4.,40.]));m=max(6,nR//(len(ed)-1));x,wx=np.polynomial.legendre.leggauss(m);RR=np.concatenate([(p+q)/2+(q-p)/2*x for p,q in zip(ed[:-1],ed[1:])]);WR=np.concatenate([(q-p)/2*wx for p,q in zip(ed[:-1],ed[1:])]);RR=np.exp(RR);WR=WR*RR
        x,wx=np.polynomial.legendre.leggauss(nq);qq=((x+1)/2);wq=wx/2;y,wy=np.polynomial.legendre.leggauss(ns)
        r1=[];r2=[];ss=[];ww=[]
        for o in (0,1):
            a=RR[:,None,None];b=a*qq[None,:,None];lo=a-b;hi=a+b;S=(lo+hi)/2+(hi-lo)/2*y[None,None,:];W=.5*WR[:,None,None]*wq[None,:,None]*a*(hi-lo)/2*wy*a*b*S;f=lambda z:np.broadcast_to(z,S.shape).ravel()
            r1.append(f(a if o==0 else b));r2.append(f(b if o==0 else a));ss.append(S.ravel());ww.append(W.ravel())
        s.r1,s.r2,s.s,s.w=[np.concatenate(z) for z in (r1,r2,ss,ww)];s.u=(s.r1**2+s.r2**2-s.s**2)/(2*s.r1*s.r2);s.npt=len(s.w);s.l1,s.l2=np.log(s.r1),np.log(s.r2);print('points',s.npt)
        s.at=lambda f,k:CubicSpline(G.x,f)(s.l1 if k==1 else s.l2);s.U1,s.U2=s.at(s.U,1),s.at(s.U,2);s.Rp=[(s.at(R[i],1),s.at(R[i],2)) for i in range(3)];s.Ap=[(s.at(s.A_[i],1),s.at(s.A_[i],2)) for i in range(3)]
    def apply(s,fa,fb,sig,um=0):
        """value and (C1+C2) of fa(r1) fb(r2) s^sig u^um (um in 0,1); fa,fb=(f,f',f'') on the dense grid"""
        r1,r2,S=s.r1,s.r2,s.s;a=[s.at(q,1) for q in fa[:3]];b=[s.at(q,2) for q in fb[:3]]
        if um: # u = (r1^2+r2^2-s^2)/(2 r1 r2): expand
            div=lambda f:(f[0]/rg,f[1]/rg-f[0]/rg**2,f[2]/rg-2*f[1]/rg**2+2*f[0]/rg**3);mul=lambda f:(f[0]*rg,f[1]*rg+f[0],f[2]*rg+2*f[1]);A,B=div(fa),div(fb);m2=lambda f:mul(mul(f))
            o=[.5*(x+y-z) for x,y,z in zip(s.apply(m2(A),B,sig),s.apply(A,m2(B),sig),s.apply(A,B,sig+2))];return o
        ps=S**sig;val=a[0]*b[0]*ps
        def lap(f,g,ra,rb): return -.5*g*((f[2]+2*f[1]/ra)*ps+(f[0]*sig*(sig+1)*S**(sig-2.) if sig else 0)+(2*f[1]*sig*S**(sig-1.)*(ra**2+S**2-rb**2)/(2*ra*S) if sig else 0))
        out=lap(a,b[0],r1,r2)+lap(b,a[0],r2,r1)+(s.U1+s.U2)*val
        for i,l in enumerate(s.ls):
            fac=1. if l==0 else 3.*s.u
            for k,(f,g) in enumerate(((fa,fb),(fb,fa))):   # projection of electron k+1
                X=[conv(s.P[j][0]*f[0],sig,l)*g[0] if s.ls[j]==l else None for j in range(3)];Y=conv(s.A_[i]*f[0],sig,l)*g[0];o2=2-k;Pi=s.Rp[i][k];Ai=s.Ap[i][k]
                t=Pi*s.at(Y,o2)+Ai*s.at(X[i],o2)+sum(s.B[i,j]*Pi*s.at(X[j],o2) for j in range(3) if X[j] is not None);out=out+fac*t
        return val,out
def sources(S,CC,PP):
    out=[]
    for n,(j,k) in enumerate(PP):
        a,b=S.P[j][0],S.P[k][0];us=1 if j==2 else 0;c=np.sqrt(3) if us else 1.;o=-CC[n]
        for f,h,e in ((a,b,0),(b,a,1)):        # projection of electron e+1 (f its factor)
            for i,l in enumerate(S.ls):
                y=conv(S.P[i][0]*f,-1,l+us)*h;o=o+c*(1. if l==0 else 3*S.u)*S.Rp[i][e]*S.at(y,2-e)
        out.append(o)
    return np.array(out)
def sto(n,z): return (rg**n*np.exp(-z*rg),(n*rg**(n-1.)-z*rg**n)*np.exp(-z*rg),(n*(n-1)*rg**(n-2.)-2*n*z*rg**(n-1.)+z*z*rg**n)*np.exp(-z*rg))
def solve2(S,rad,terms,eps=.01,t=.008,tau=None,info=False):
    """rad: list of radial functions (f,f',f''); terms: (i,j,sig,um) products rad[i](r1) rad[j](r2) s^sig u^um, both orders"""
    w=S.w;PP=[(0,0),(0,1),(1,0),(1,1),(2,2)];F=[];H=[]
    for i,j in PP:
        um=1 if i==2 else 0;v,h=S.apply(S.P[i],S.P[j],0,um);c=np.sqrt(3) if um else 1.;F.append(c*v);H.append(c*h)
    nP=len(PP)
    for i,j,sig,um in terms:
        v,h=S.apply(rad[i],rad[j],sig,um);v2,h2=(v,h) if i==j else S.apply(rad[j],rad[i],sig,um)
        for sy in ((1,) if i==j else (1,-1)):
            a,b=v+sy*v2,h+sy*h2;N=1/np.sqrt((w*a*a).sum());F.append(N*a);H.append(N*b)
    F=np.array(F);CC=np.array(H);Vi=1/S.s;ta=2*t if tau is None else tau(S.r1)+tau(S.r2);H0=CC-(1+eps)*Vi*F-ta*F;src=sources(S,CC[:nP],PP);rw=np.sqrt(w/(eps*Vi+ta));n=len(F)
    A=(F*w)@H0.T;asy=np.abs(A-A.T).max();A=(A+A.T)/2;Rm=np.r_[H0,F[:nP]]*rw;M=Rm@Rm.T;M[:n,:n]+=A;rh=Rm@(src*rw).T;con=np.c_[(F[:nP]*w)@F.T,np.zeros((nP,nP))];u,sv,vt=np.linalg.svd(con);N=vt[nP:].T
    Mn=N.T@M@N;rn=N.T@rh;d=np.sqrt(np.diag(Mn));Mn=Mn/np.outer(d,d);rn=rn/d[:,None];e,U=np.linalg.eigh(Mn);k=e>1e-10;x=U[:,k]@((U[:,k].T@rn)/e[k][:,None]);Gd=(src*rw)@(src*rw).T-rn.T@x;HP=(F[:nP]*w)@(CC[:nP]-Vi*F[:nP]).T
    if info:
        X=N@(x/d[:,None]);g=X[:n].T@F;r=src-X[:n].T@H0+0;r=src-(X.T@np.r_[H0,F[:nP]]);R_=(r*rw)**2;rb=[0,.1,.3,.7,1.5,3,6,50];hi=np.maximum(S.r1,S.r2);lo=np.minimum(S.r1,S.r2);print('asym %.1e'%asy,'|g|^2',((g*w)@g.T).diagonal().round(3),'gH0g',((X[:n].T@A@X[:n]).diagonal()).round(4),'res',R_.sum(1).round(4))
        for q in (0,4): print('  residual of source',q,'by r> (rows) and r< (cols)');print(np.array([[R_[q][(hi>=a)&(hi<b)&(lo>=c)&(lo<dd)].sum() for c,dd in zip(rb[:-1],rb[1:])] for a,b in zip(rb[:-1],rb[1:])]).round(4))
    return Gd,HP,(n-nP,int(k.sum()))
def solve(S,terms,eps=.01,t=.008,show=True):
    """terms: list of (na,za,nb,zb,sig,um) (symmetrised in 1<->2)"""
    w=S.w;PP=[(0,0),(0,1),(1,0),(1,1),(2,2)];F=[];H=[]
    for i,j in PP:
        um=1 if i==2 else 0;v,h=S.apply(S.P[i],S.P[j],0,um);c=np.sqrt(3) if um else 1.;F.append(c*v);H.append(c*h)
    nP=len(PP)
    for na,za,nb,zb,sig,um in terms:
        for sy in ((1,) if (na,za)==(nb,zb) else (1,-1)):
            v,h=S.apply(sto(na,za),sto(nb,zb),sig,um)
            if (na,za)!=(nb,zb): v2,h2=S.apply(sto(nb,zb),sto(na,za),sig,um);v=v+sy*v2;h=h+sy*h2
            N=1/np.sqrt((w*v*v).sum());F.append(N*v);H.append(N*h)
    F=np.array(F);CC=np.array(H);Vi=1/S.s;H0=CC-(1+eps)*Vi*F-2*t*F;src=sources(S,CC[:nP],PP);rw=np.sqrt(w/(eps*Vi+2*t));n=len(F)
    A=(F*w)@H0.T;A=(A+A.T)/2;Rm=np.r_[H0,F[:nP]]*rw       # residual functions: H0 g and free PP part
    M=Rm@Rm.T;M[:n,:n]+=A;rh=Rm@(src*rw).T;con=np.c_[(F[:nP]*w)@F.T,np.zeros((nP,nP))];u,sv,vt=np.linalg.svd(con);N=vt[nP:].T
    Mn=N.T@M@N;rn=N.T@rh;d=np.sqrt(np.diag(Mn));Mn=Mn/np.outer(d,d);rn=rn/d[:,None];e,U=np.linalg.eigh(Mn);k=e>1e-11;x=U[:,k]@((U[:,k].T@rn)/e[k][:,None]);Gd=(src*rw)@(src*rw).T-rn.T@x;HP=(F[:nP]*w)@(CC[:nP]-Vi*F[:nP]).T;return Gd,HP,(n-nP,int(k.sum()))
if __name__=='__main__':
    S=SYS(sys.argv[1],nR=60,nq=18,ns=10);g=S.g;P=g.S.Ct.P['0'];W=g.S.W0['0'];Hx=P.one(S.C)-W;pp=P.pp;R=~pp;L=-Hx[np.ix_(R,pp)];L[P.qq[R]]=0;Gex=L.T@np.linalg.solve(Hx[np.ix_(R,R)],L);print('exact G diag',np.diag(Gex).round(4),'sec 0 exact',np.linalg.eigvalsh(Hx[np.ix_(pp,pp)]-Gex).round(4))
    for zs,zp in (([(0,.6),(0,1.2),(0,2.4),(0,4.8),(0,9.),(1,1.),(1,2.2)],[(1,.6),(1,1.2),(1,2.4),(1,4.8),(2,1.2)]),([(0,.6),(0,1.),(0,1.7),(0,3.),(0,5.),(0,9.),(0,15.),(1,1.),(1,2.2)],[(1,.6),(1,1.),(1,1.7),(1,3.),(1,5.),(1,9.),(2,1.2)])):
        rad=S.P+[sto(*z) for z in zs]+[sto(*z) for z in zp];iS=[0,1]+list(range(3,3+len(zs)));iP=[2]+list(range(3+len(zs),len(rad)))
        for eps,t in ((.01,.008),(.02,.008)):
          for sg in ((0,),(0,1),(0,1,2)):
            T=[(i,j,x,0) for x in sg for a,i in enumerate(iS) for j in iS[a:] if not (x==0 and i<2 and j<2)]+[(i,j,x,1) for x in sg for a,i in enumerate(iP) for j in iP[a:] if not (x==0 and i==2 and j==2)]
            t0=time.time();Gd,HP,k=solve2(S,rad,T,eps=eps,t=t);print(len(zs),len(zp),'eps',eps,'sig',sg,'functions',k,round(time.time()-t0),'s','G diag',np.diag(Gd).round(4),'sec 0',np.linalg.eigvalsh(HP-Gd).round(4)[:2],flush=True)
