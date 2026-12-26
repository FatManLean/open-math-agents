"""cell matrices from the closed-form models (prototype of the integer check): D polynomials with error bounds"""
import sys,time,pickle,numpy as np,rx,cz,cc
from mdl import *
from rx import CT,ckc
from ck2 import pm,sc,addp,edges,margins
LAM0=1e-4;A_,B_=10,6          # degrees kept in the matrix M
def rnd(a,s=None): return a
class Cell:
    def __init__(c,F,yc,d,tc,h):
        c.F=F;c.yc,c.d,c.tc,c.h=yc,d,tc,h;c.rc=yc*tc;c.V=h+d+h*d;v=np.array([[0,d],[h,h*d]]);c.vp=[np.ones((1,1))]
        for k in range(NV): c.vp.append(mul(c.vp[-1],v))
        c.r=c.rc*np.array([[1,d],[h,h*d]]);c.r2=mul(c.r,c.r)
    def fn(c,terms,extra=0):
        """function sum of r^n e^{-zr} as polynomial in xi,eta and error"""
        o,e=sumexp(terms,c.rc,c.V);p,x=cut(add(*[o[k]*c.vp[k] for k in range(NV+1)]),A_,B_);return p,e+x
    def pw(c,n):
        """t^n for integer n (binomial series)"""
        a=np.array([c.tc**n*np.prod([(n-i)/(i+1) for i in range(k)])*c.h**k for k in range(60)]);return a[:A_+1,None],np.abs(a[A_+1:]).sum()
    def rad(c):
        """r^2 W0 (without tau), couplings r f, squares"""
        F=c.F;R={};S=lambda T,k:[(a,n+k,z) for a,n,z in T]
        rp=c.fn(S(F.rpot,1));y2,C=F.y2r(F.y2);yy=c.fn(y2);iv=np.array([(-1)**k for k in range(NV+1)])/c.rc;ir,ei=cut(add(*[iv[k]*c.vp[k] for k in range(NV+1)]),A_,B_);ei+=c.V**(NV+1)/(1-c.V)/c.rc
        q=add(yy[0],np.array([[C]]));qe=yy[1];t,x=cut(mul(q,ir),A_,B_);te=x+qe*np.abs(ir).sum()+ei*np.abs(q).sum()
        R['r2W']=(add(F.Z*c.r,rp[0],F.mu*c.r2,-.4*t),rp[1]+.4*te)
        R['rp']=[c.fn(S(p,1)) for p in F.p];R['rg']=[c.fn(S(g,1)) for g in F.g];R['r2pp']=[c.fn(S(p,2)) for p in F.sq]
        # r g_p = U r p , U = Y0(p^2)+.4 Y2(p^2)
        u0,C0=F.y0(F.sq[2]);a=c.fn([(x*y,n+m,z+w) for x,n,z in u0 for y,m,w in F.p[2]]);b=c.fn(S(F.p[2],0));bp=c.fn(S(F.p[2],1));t2,x2=cut(mul(mul(q,ir),mul(ir,b[0])),A_,B_)
        R['rg'].append((add(a[0],C0*b[0],.4*t2,-F.g3c*bp[0]),abs(F.g3c)*bp[1]+a[1]+C0*b[1]+.4*(x2+te*np.abs(mul(ir,b[0])).sum()+np.abs(t).sum()*(ei*np.abs(b[0]).sum()+b[1]*np.abs(ir).sum()))));return R
    def tau(c):
        """r^2 tau"""
        z=c.F.z;X=c.F.X;y=c.yc;ej=[np.array([math.exp(-w*y)*(-w*y*c.d)**k/F_(k) for k in range(14)]) for w in z];ci=X@np.array(ej);o=np.zeros((1,1));e=0.
        for i,w in enumerate(z):
            x,xe=sumexp([(1.,2,w)],c.rc,c.V);p=add(*[x[k]*c.vp[k] for k in range(NV+1)]);q=mul(p,ci[i][None,:9]);e+=xe*np.abs(ci[i]).sum()+np.abs(p).sum()*np.abs(ci[i][9:]).sum();o=add(o,q)
        p,x=cut(o,A_,B_);return p,e+x
    def pot(c,TK):
        """r^2 mu_k /2 for k<=TK : for t<1 y t^(k+2)/2, else y t^(1-k)/2"""
        o=[]
        for k in range(TK+1):
            a,e=c.pw(k+2 if c.tc<1 else 1-k);o.append((c.yc/2*np.concatenate([a,c.d*a],1),c.yc/2*e*(1+c.d)))
        return o
def tail_tab(tc,h,L,nq=2):
    """for l=0..L polynomials q_l(xi) (degree 1) and numbers e_l with t^2 tail_l(t) <= e_l q_l^2; tail_l=(2l+1) sum_{k>L-l} (t^2k or t^(-2k-2))/(2k+1)"""
    out=[];xs=np.linspace(-1,1,17)
    for l in range(L+1):
        k=np.arange(L-l+1,4000);t=tc*(1+h*xs);u=np.minimum(t,1/t)[:,None];f=(2*l+1)*((u**(2*k)/(2*k+1)).sum(1))*(t**2 if tc<1 else 1.);f=np.maximum(f,1e-14);g=np.sqrt(f);b=(g[-1]-g[0])/2;a=(g[-1]+g[0])/2;s=np.clip(b/a,-.95,.95);m=(g/(1+s*xs)).max();out.append((m*m*1.0001,s))
    return out
def cellmats(F,yc,d,tc,h,L,m,th=0.,rho=None):
    """M (r^2 scaled) etc. for al=0"""
    c=Cell(F,yc,d,tc,h);R=c.rad();ta=c.tau();W=add(R['r2W'][0],ta[0]);We=R['r2W'][1]+ta[1];ls=list(range(m,L+1));nc=len(ls);P=c.pot(2*L);N=(L+1)*(L+2)
    M=np.zeros((A_+1,B_+1,nc,nc));E=np.zeros((nc,nc));pp=R['r2pp'];sg=add(pp[0][0],pp[1][0]);
    def put(i,j,a,e): M[:a.shape[0],:a.shape[1],i,j]+=a;E[i,j]+=e
    for i,l in enumerate(ls):
        put(i,i,np.array([[l*(l+1)/2]]),0.);put(i,i,W,We)
        if l>1: q=.9 if l==2 else .5;put(i,i,-add(sg/6,q*pp[2][0]),(pp[0][1]+pp[1][1])/6+q*pp[2][1])
        for j,l2 in enumerate(ls):
            for k in range(abs(l-l2),l+l2+1,2):
                a=-ckc(l,k,l2,m)*(1+th);put(i,j,a*P[k][0],abs(a)*P[k][1])
    # high degrees: G r^2
    nu=np.sqrt(N);h_=add(sg/6,.5*pp[2][0]);G1=add(np.array([[N/2]]),W,-h_,-(N/(2*nu)+nu/2+1)*c.r)
    if th: 
        x=1+1/th;G=add(np.array([[N/2]]),W,-h_,-(x*nu+x)*c.r);return c,R,M,E,(G,)
    q=[];
    tt=np.linspace(-1,1,33);t=tc*(1+h*tt);f=t/(2*abs(t-1));cf=np.polynomial.polynomial.polyfit(tt,f,4);cf[0]+=(f-np.polynomial.polynomial.polyval(tt,cf)).max()*1.02;fr=mul(c.r,cf[:,None]);G2=add(np.array([[N/2]]),W,-h_,-fr);low=lambda G:2*G[0,0]-np.abs(G).sum();G=G1 if low(G1)>low(G2) else G2
    ta_=tail_tab(tc,h,L)[m:];r2=np.abs(c.r2).sum();g=low(G);sq=np.sqrt([max(e,0)*(1+abs(s)) for e,s in ta_]);lam=np.array([.01*c.rc**2+.1*l*(l+1)/2+LAM0 for l in ls])**.5
    # b_l r^2 = rho_l q_l ;  sum r^2 e_l q_l/(4 rho_l) <= G r^2 ; choose rho_l ~ sqrt(e_l) lam_l
    e=np.array([a for a,_ in ta_]);s=np.array([b for _,b in ta_]);rh=np.sqrt(e)*lam;S=(np.sqrt(e)/lam*(1+np.abs(s))).sum()*r2/4;rh=rh*S/g
    if g<=0: return None
    for i in range(nc): put(i,i,-rh[i]*np.array([[1.],[s[i]*1.]]),0.)
    return c,R,M,E,(G,rh)
def full(F,b,cm,dims,ls,m):
    """add exchange fields and accumulators: returns M_ww.. blocks, rF, k diag"""
    c,R,M,E=cm[:4];nc,ne,ns=dims;n=nc+ne;o=np.zeros((A_+1,B_+1,n,n));o[:,:,:nc,:nc]=M;eo=np.zeros((n,n));eo[:nc,:nc]=E;rF=np.zeros((A_+1,B_+1,ns,n));eF=np.zeros((ns,n));ex=[];st=[]
    for l in ls:
        if l>1: continue
        i=ls.index(l)
        for f in (0,1): ex.append((i,l,f,1.))
        if l==0: ex.append((i,1,2,3**.5))
        else: ex+=[(i,0,2,1.),(i,2,2,2**.5)]
    for l,ix in ((0,(0,1)),(1,(2,))):
        if l in ls: st+=[(ls.index(l),R['rp'][i]) for i in ix]+[(ls.index(l),R['rg'][i]) for i in ix]
    for e,(i,k,f,w) in enumerate(ex):
        a,x=R['rp'][f];o[0,0,nc+e,nc+e]=k*(k+1);o[:a.shape[0],:a.shape[1],i,nc+e]-=w*a;o[:a.shape[0],:a.shape[1],nc+e,i]-=w*a;eo[i,nc+e]=eo[nc+e,i]=w*x
    for a,(i,(p,x)) in enumerate(st): rF[:p.shape[0],:p.shape[1],a,i]=p;eF[a,i]=x
    return o,eo,rF,eF
