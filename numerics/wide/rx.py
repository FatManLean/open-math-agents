"""independent evaluation of the closed-form certificate: Riccati integration in ln r for one y.  needs only dat (plain numbers), sto.py, fx0.py"""
import os,sys,pickle,numpy as np
from fx0 import *;import sto
from sympy.physics.wigner import wigner_3j as w3j
@lru_cache(None)
def ckc(l,k,l2,m): return float((-1)**m*np.sqrt((2*l+1)*(2*l2+1))*w3j(l,k,l2,-m,0,m)*w3j(l,k,l2,0,0,0))
@lru_cache(None)
def C3f(l,k,a): return float(w3j(l,k,a,0,0,0)**2)
class CT:
    def __init__(s,D):
        s.D=D;s1,s2,p=sto.orb(RG);s.P=[s1,s2,p];q=lambda a,b:(a*b*WG).sum();s.J=2*Y(0,s1**2)+2*Y(0,s2**2)+6*Y(0,p**2);s.U=Y(0,p**2)+.4*Y(2,p**2);s.Ve=0
        for c,(n,z) in zip(D['et'],D['ez']): f=RG**n*np.exp(-2*z*RG);s.Ve=s.Ve+c*Y(0,f/(f*WG).sum())
        _l=itp((-9./RG+s.J-s.U-s.Ve)*RG);s.pot=lambda r:_l(np.minimum(r,59.9))+D['mu']*r               # r * local potential (Coulomb tail beyond 60)
        s.gf=[(lambda r,c=c:sum(ci*r**m*np.exp(-z*r) for ci,(m,z) in zip(c,D['cb']))) for c in D['g']];Ui=itp(s.U);s.gf.append(lambda r:Ui(r)*s.orb(r)[2])
        # C on P without b, by quadrature
        c1,c2,cp=sto.coeffs();S=[[(a,n,z) for a,(n,z) in zip(c,B)] for c,B in ((c1,sto.SB),(c2,sto.SB),(cp,sto.PB))];F=[sto_(t) for t in S];v=[f[0](RG) for f in F];dv=[f[1](RG) for f in F];n1=np.sqrt(q(v[0],v[0]));al=q(v[0],v[1])/n1**2;n2=np.sqrt(q(v[1]-al*v[0],v[1]-al*v[0]));n3=np.sqrt(q(v[2],v[2]));dp=[dv[0]/n1,(dv[1]-al*dv[0])/n2,dv[2]/n3];s.dp=dp
        loc=-9./RG+s.J-s.U-s.Ve+D['mu']
        def Kf(l,f): return sum((2*a+1)*C3f(l,k,a)*pa*Y(k,pa*f) for a,pa in ((0,s1),(0,s2),(1,p)) for k in range(abs(l-a),l+a+1,2))
        s.b={}
        for l,ix in ((0,(0,1)),(1,(2,))):
            M=np.array([[.5*q(dp[i],dp[j])+q(s.P[i]*(loc+l*(l+1)/(2*RG**2)),s.P[j])-q(s.P[i],Kf(l,s.P[j]))+q(s.P[i],s.gf[j](RG))+q(s.P[j],s.gf[i](RG)) for j in ix] for i in ix]);s.b[l]=D['PP%d'%l]-M
    def orb(s,r): return sto.orb(r)
    def tau(s,r,y): z=s.D['z'];return (np.exp(-np.outer(r,z))@s.D['tau'])@np.exp(-z*y)
sto_=sto_local=__import__('fx0').sto
def field(par,r):
    if par is None: return 1e-12+0*r,0*r,0*r
    r1,wd,a0,am=par[:4];u=np.clip((r-r1)/wd,0,1);al=u*u*(3-2*u);dal=6*u*(1-u)/wd
    if len(par)>6: q=np.clip((r-par[6])/par[7],0,1);f=1-q*q*(3-2*q);df=-6*q*(1-q)/par[7];dal=dal*f+al*df;al=al*f
    a=1e-4+a0*np.maximum(al,0)**am
    if len(par)>4: v=np.clip((r-par[4])/par[5],0,1);a=a+(.985-a0)*v*v*(3-2*v)*al
    return a,al,dal
def ric(T,y,L,m=0,shift=0.,par=None,nst=2400,EXL=1,TK=160,R=None,r0=2e-5,src=None,tail=1.,vs=1.,ls_=None):
    """True if the Riccati solution stays finite down to r0.  returns ok, cost list"""
    Rm=R or max(45.,2.2*y+20);h=(np.log(Rm)-np.log(r0))/nst;of=((np.log(Rm)-np.log(y))/h)%1.;tg=np.log(Rm)-h*(np.arange(nst+1)+of-.25);nst=len(tg)-1;rf=np.exp(np.r_[tg,(tg[1:]+tg[:-1])/2]);ls=ls_ or list(range(m,L+1));nc=len(ls);po=T.orb(rf);pot=T.pot(rf)/rf;tau=T.tau(rf,y);aa,al,dal=field(par,rf)
    lo=np.minimum(rf,y);hi=np.maximum(rf,y);qq=lo/hi;k_=np.arange(TK+1)[:,None];wk=np.exp(k_*np.log(qq))/hi;nr=np.array([rf*wk[k]-y*((k/(2*k-1)*wk[k-1] if k else 0)+(k+1)/(2*k+3)*wk[k+1]) for k in range(TK)]);res=((1-al)/2*wk[:TK]-dal/4*nr)*vs;sq=res**2/(2*np.arange(TK)[:,None]+1);cum=np.cumsum(sq,0);tot=cum[-1]+((1-al)/2/hi)**2*qq**(2*TK)*np.minimum(1/((2*TK+1)*np.maximum(1-qq**2,1e-12)),.5*np.log(1/np.maximum(TK*(1-qq),1e-9)+1))
    pa=[(0,po[0]),(0,po[1]),(1,po[2])];A=(L+1)*(L+2)/(2*rf**2);Wb=al**2/(8*aa)*(al>0);one=1-al;a2=np.minimum(np.clip(one/np.sqrt((8 if not SPH else 2)*A),1e-4,None),.99-aa);gap=(1-aa-a2)*A+pot+tau-(sum((2*a+1)*1.5*2/(L+.5)/(2*L+1)*rf*p**2 for a,p in pa) if CRU==0 else sum((p**2/6. if a==0 else p**2/2.) for a,p in pa) if CRU==2 else sum((p**2/((L+1)*(L+2)) if a==0 else 3*p**2/(L*(L+1.))) for a,p in pa))-Wb-(one**2/(8*a2) if not SPH else np.minimum(one**2/(2*a2)+one/rf,one/(2*np.maximum(np.abs(rf-y),1e-12))-a2*A)+np.abs(dal)/4)-shift
    if tail==0: gap=np.maximum(gap,1.)
    if gap.min()<=1e-5: return False,None
    el=np.array([np.sqrt((2*l+1)*np.maximum(tot-cum[L-l],0)) for l in range(L+1)])*tail;bl=np.array([.01+.1*l*(l+1)/(2*rf**2) for l in range(L+1)]);SS=(el/np.sqrt(bl)).sum(0);ML=np.zeros((len(rf),nc,nc))
    for i,l in enumerate(ls):
        ML[:,i,i]=pot+tau-shift+(1-aa)*l*(l+1)/(2*rf**2)-Wb-el[l]*np.sqrt(bl[l])*SS/gap-(0 if l<=EXL else sum(p**2*(1/6. if a==0 else (.9 if l==2 else .5)) for a,p in pa) if CRU==2 else sum(CR(l,k,a)*(rf*p**2*2/(k+.5) if CRU==0 else p**2*(2*k+1)/(k*(k+1))) for a,p in pa for k in range(abs(l-a),l+a+1,2)))
        for j,l2 in enumerate(ls): ML[:,i,j]-=sum(ckc(l,k,l2,m)*res[k] for k in range(abs(l-l2),l+l2+1,2))
    st=[];Bp=[]          # states s_i=int_r^R p_i w , int g_i w
    for l,ix in ((0,(0,1)),(1,(2,))):
        if l not in ls: continue
        c=ls.index(l);n0=len(st)
        for i in ix: st.append((c,po[i]))
        for i in ix: st.append((c,T.gf[i](rf)))
        Bp.append((n0,len(ix),T.b[l]))
    exs=[(ls.index(l),k,(2*a+1)*C3f(l,k,a),p) for l in ls if l<=EXL for a,p in pa for k in range(abs(l-a),l+a+1,2)]
    ns,ne=len(st),len(exs);n=nc+ns+ne;B=np.zeros((n,n))
    for n0,q,b in Bp:
        o=nc+n0;B[o:o+q,o:o+q]=b
        for i in range(q): B[o+i,o+q+i]=B[o+q+i,o+i]=1.
    qx=np.array([q_ for _,q_ in st]).reshape(ns,len(rf));ch=np.array([c for c,_ in st],int);qe=np.array([p for *_,p in exs]).reshape(ne,len(rf));che=np.array([c for c,*_ in exs],int);ke=np.array([k for _,k,_,_ in exs],float);ce=np.array([c for _,_,c,_ in exs]);AI=np.arange(nc);es=np.arange(ns);ee=np.arange(ne)
    keys=src(rf,ls) if src else [];nS=len(keys);Sg=np.array(keys) if nS else np.zeros((0,nc,len(rf)))
    def rhs(X,sg,g):
        r=rf[g];kap=1-aa[g];M=np.zeros((n,n));M[:nc,:nc]=ML[g];Am=np.zeros((n,n));Am[AI,AI]=1/r;v=ce*qe[:,g]/r;M[che,nc+ns+ee]-=v;M[nc+ns+ee,che]-=v;Am[nc+ns+ee,che]=qe[:,g];Am[nc+ns+ee,nc+ns+ee]=-ke/r;Am[nc+es,ch]=qx[:,g];SA=X@Am;Sw=X[:,:nc];s0=np.zeros((nS,n));s0[:,:nc]=Sg[:,:,g];sw=sg[:,:nc];return -(M+SA+SA.T-(2/kap)*Sw@Sw.T),-(s0+sg@Am-(2/kap)*sw@Sw.T),(2/kap)*(sw**2).sum(1)
    X=B.copy();sg=np.zeros((nS,n));e=np.zeros(nS);h=tg[1]-tg[0]
    for t in range(nst):
        g=(t,nst+1+t,t+1);k1=[rf[g[0]]*u for u in rhs(X,sg,g[0])];k2=[rf[g[1]]*u for u in rhs(X+h/2*k1[0],sg+h/2*k1[1],g[1])];k3=[rf[g[1]]*u for u in rhs(X+h/2*k2[0],sg+h/2*k2[1],g[1])];k4=[rf[g[2]]*u for u in rhs(X+h*k3[0],sg+h*k3[1],g[2])];X=X+h/6*(k1[0]+2*k2[0]+2*k3[0]+k4[0]);sg=sg+h/6*(k1[1]+2*k2[1]+2*k3[1]+k4[1]);e=e+h/6*(k1[2]+2*k2[2]+2*k3[2]+k4[2])
        if not np.isfinite(X).all() or np.abs(X[:nc,:nc]).max()*rf[t+1]>1e4: return False,rf[t+1]
    return True,-e
CRU=1;SPH=0
def CR(l,k,a): return (2*a+1)*C3f(l,k,a)
def tmax(T,y,L,m=0,par=None,lo=-.05,hi=.05,it=8,**k):
    if not ric(T,y,L,m,lo,par,**k)[0]: return -9.
    for _ in range(it):
        t=(lo+hi)/2;lo,hi=(t,hi) if ric(T,y,L,m,t,par,**k)[0] else (lo,t)
    return lo
if __name__=='__main__':
    import time;D=pickle.load(open(sys.argv[1],'rb'));T=CT(D);print('b',T.b)
    from fyl import LYF,YS
    for i in [int(a) for a in sys.argv[2].split(',')]: y=YS[i];t0=time.time();print('y %.3f L %d t_max %+.4f'%(y,LYF(y),tmax(T,y,LYF(y),0,D['FLD'].get(y))),'%.0fs'%(time.time()-t0),flush=True)
