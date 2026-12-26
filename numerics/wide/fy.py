"""FINAL SCHEME, explicit functions: P = Slater orbitals (sto.py); eta = Slater shells; C_iQ corrections = Slater functions; L(y) exact channels, crude tail, fixed simple field for y>5.
global variables only: tau (antisymmetric on knots), xi=(eta, mu, shift, chi's).  Omega alternates."""
import os,sys
os.environ['PHI']='x';os.environ['EXCH']='x';NEWP=int(os.environ.get('NEWP','1'))
_a=sys.argv;sys.argv=['x'];import sto,gaeta,gen_atom4
if NEWP: gen_atom4.STO=sto.hook
from gwo import *
import gw,gwo;from fx0 import C3
sys.argv=_a
LBIG=int(os.environ.get('LBIG','13'));BUD=(.01,.1);TK=160
FLD={6.4: (2.633, 5.613, 0.734, 0.611, 11.285, 15.32, 8.959999999999999, 7.68), 7.8: (5.329, 3.378, 0.736, 0.69, 9.215, 6.781, 10.92, 9.36), 9.5: (5.948, 4.524, 0.766, 0.653, 9.567, 8.0, 13.299999999999999, 11.4), 12.0: (7.098, 5.466, 0.84, 0.817, 11.471, 8.0, 16.799999999999997, 14.399999999999999), 15.5: (5.993, 8.723, 0.876, 0.897, 11.963, 5.945, 21.7, 18.599999999999998), 20.0: (6.025, 12.409, 0.889, 1.116, 20.317, 12.727, 28.0, 24.0), 28.0: (4.829, 17.54, 0.885, 1.276, 26.271, 11.168, 39.199999999999996, 33.6), 5.3: (3.646, 2.481, 0.733, 0.774, 4.846, 15.405, 7.419999999999999, 6.359999999999999), 45.0: (13.5, 22.5, 0.978, 1.0, 27.0, 13.5, 62.99999999999999, 54.0), 80.0: (24.0, 40.0, 0.978, 1.0, 48.0, 24.0, 112.0, 96.0), 160.0: (48.0, 80.0, 0.978, 1.0, 96.0, 48.0, 224.0, 192.0), 320.0: (96.0, 160.0, 0.978, 1.0, 192.0, 96.0, 448.0, 384.0)}
SPHF=int(os.environ.get('SPHF','0'))
def LYF(y): return 6 if y<.1 else 8 if y<.6 else LBIG if y<5.5 else (14 if SPHF else 12) if y<40 else (8 if SPHF else 6)
SM=int(os.environ.get('SM','0'));ZT=np.array([0,1/32,1/16,1/8,1/4,1/2,3/4,1,1.5,2,3,4,6,8,12,16,24,32.])
def _psi():
    g=np.geomspace(.004,120,3000);w_=np.gradient(np.log(g))*1.;F=np.exp(-np.outer(ZT,g));e,u=np.linalg.eigh((F*w_)@F.T);k=u/np.sqrt(np.maximum(e,1e-13*e.max()));return k.T[::-1]
_PC=_psi()
def PSI(r):
    """basis functions of r for tau and Omega: hats on the knots, or (SM=1) orthonormal combinations of exponentials"""
    r=np.asarray(r,float);return _PC@np.exp(-np.outer(ZT,r)) if SM else np.array([np.interp(r,kn,np.eye(N)[i]) for i in range(N)])
ACCQ=int(os.environ.get('ACCQ','0'));CRUF=int(os.environ.get('CRUF','1'));EXLF=int(os.environ.get('EXLF','1'))
def schf(l,r,ash,pf):
    if CRUF==2: return sum(p*p*(1/6. if a==0 else (.9 if l==2 else .5)) for a,p in zip(ash,pf))
    return sum((2*a+1)*C3(l,k,a)*(2/(k+.5)*r*p*p if not CRUF else (2*k+1)/(k*(k+1.))*p*p) for a,p in zip(ash,pf) for k in range(abs(l-a),l+a+1,2))
def fieldf(r,par):
    """field al (up-ramp r1..r1+wd, down-ramp r4..r4+w4) and weight a"""
    r1,wd,a0,am=par[:4];u=np.clip((r-r1)/wd,0,1);al=u*u*(3-2*u);dal=6*u*(1-u)/wd
    if len(par)>6: q=np.clip((r-par[6])/par[7],0,1);f=1-q*q*(3-2*q);df=-6*q*(1-q)/par[7];dal=dal*f+al*df;al=al*f
    a=1e-4+a0*np.maximum(al,0)**am
    if len(par)>4: v=np.clip((r-par[4])/par[5],0,1);a=a+(.985-a0)*v*v*(3-2*v)*al
    return al,dal,a
BW=.15
class YS_:
    def __init__(s,y,n=6):
        cf=jf.cf;s.y=y;b=s.b=cf.basis(y,n=n);r=s.r=b.Q.r;w=s.w=b.Q.w;U=s.U=b.FU;G=s.G=b.FG;s.UR=b.UR.copy();L=s.L=LYF(y);s.nk=0;s.k=b.ak[0];s.n=len(U);s.ls=list(range(L+1));s.nc=L+1;s.nz=0
        WZ=np.interp(np.log(r),np.log(KW_),cf.f.wz);s.sch={};pf=[np.interp(r,cf.rg,c) for a in (0,1) for c in cf.pf[a]];ash=[0,0,1]
        s.UK=s.UR+WZ                     # without any exchange
        C=[]
        for l in range(L+1):
            if l<2:
                D=(U*(WZ*w))@U.T-jf.kpfe(b,l);P=np.array([U@(w*np.interp(r,cf.rg,p)) for p in cf.pf[l]]);Q_=np.eye(len(D))-P.T@np.linalg.solve(P@P.T,P);C.append(b.Cl[l]+Q_@D@Q_)
            else:
                H=.5*(G*w)@G.T+(U*((s.UK+l*(l+1)/(2*r*r))*w))@U.T
                if l==2: H-=jf.kpfe(b,2)
                else: s.sch[l]=schf(l,r,ash,pf);H-=(U*(s.sch[l]*w))@U.T
                C.append(H)
        s.b.Cl=C;s.schT=sum((2*a+1)*1.5*2/(L+.5)/(2*L+1)*r*p*p for a,p in zip(ash,pf)) if not CRUF else sum((p*p/((L+1)*(L+2)) if a==0 else 3*p*p/(L*(L+1.))) for a,p in zip(ash,pf)) if CRUF==1 else sum((p*p/6. if a==0 else p*p/2.) for a,p in zip(ash,pf))
        s.setfield(FLD.get(y))
        s.V={}
        def V(m):
            ls=[l for l in s.ls if l>=m]
            if m not in s.V: s.V[m]=(ls,np.array([[sum(jf.ckc(l,k,l2,m)*s.res[k] for k in range(abs(l-l2),l+l2+1,2)) for l2 in ls] for l in ls]))
            return s.V[m]
        s.Vm=V
        s.ht=PSI(r);s.hy=PSI(np.array([y]))[:,0];s.D4=s.ht[I_]*s.hy[J_][:,None]-s.ht[J_]*s.hy[I_][:,None];s.extra=0*r
    def setfield(s,par=None):
        y,r,L=s.y,s.r,s.L;G,U,w=s.G,s.U,s.w
        # field
        s.aa=0*r;al=0*r;dal=0*r
        if par is not None:
            al,dal,s.aa=fieldf(r,par)
        lo=np.minimum(r,y);hi=np.maximum(r,y);qq=lo/hi;kk=np.arange(TK+1)[:,None];wk=np.exp(kk*np.log(qq))/hi;nr=np.array([r*wk[k]-y*((k/(2*k-1)*wk[k-1] if k else 0)+(k+1)/(2*k+3)*wk[k+1]) for k in range(TK)]);res=(1-al)/2*wk[:TK]-dal/4*nr;s.res=res
        s.par=par;s.el,s.E=s.pen(r,al,dal)
        if ACCQ:                       # product integration of the (logarithmically singular) penalty
            if not hasattr(s,'fine'): s.fine=fineU(s)
            rf,wf=s.fine[0],s.fine[1];alf,dalf=(fieldf(rf,par)[:2] if par is not None else (0*rf,0*rf));Ef=s.pen(rf,alf,dalf)[1];Ee=np.zeros_like(s.E)
            for e,(a_,b_,T_) in enumerate(s.FT): q=slice(16*e,16*e+16);Ee[:,a_:b_]=(Ef[:,q]*wf[q])@T_/w[a_:b_]
            s.E=np.maximum(Ee,0.)
        A=(L+1)*(L+2)/(2*r*r);one=1-al;a2=np.minimum(np.clip(one/np.sqrt((2 if SPHF else 8)*A),1e-4,None),.99-s.aa);tl_=one**2/(8*a2) if not SPHF else np.minimum(one**2/(2*a2)+one/r,one/(2*np.maximum(np.abs(r-y),1e-12))-a2*A)+np.abs(dal)/4;s.g0=(1-s.aa-a2)*A-al**2/np.maximum(8*s.aa,1e-9)*(al>0)-tl_+s.UK-s.schT
        s.V={};s.Wb=al**2/np.maximum(8*s.aa,1e-9)*(al>0);s.kinE=[.5*(G*((1-s.aa)*w))@G.T-.5*(G*w)@G.T+(U*((-s.aa*l*(l+1)/(2*r*r)-s.Wb)*w))@U.T for l in s.ls] if par is not None else None
    def pen(s,r,al,dal):
        y,L=s.y,s.L;lo=np.minimum(r,y);hi=np.maximum(r,y);qq=lo/hi;kk=np.arange(TK+1)[:,None];wk=np.exp(kk*np.log(qq))/hi;nr=np.array([r*wk[k]-y*((k/(2*k-1)*wk[k-1] if k else 0)+(k+1)/(2*k+3)*wk[k+1]) for k in range(TK)]);res=(1-al)/2*wk[:TK]-dal/4*nr
        sq=res**2/(2*np.arange(TK)[:,None]+1);cum=np.cumsum(sq,0);tot=cum[-1]+((1-al)/2/hi)**2*qq**(2*TK)*np.minimum(1/((2*TK+1)*np.maximum(1-qq**2,1e-12)),.5*np.log(1/np.maximum(TK*(1-qq),1e-9)+1));el=np.array([np.sqrt((2*l+1)*np.maximum(tot-cum[L-l],0)) for l in s.ls]);bl=np.array([BUD[0]+BUD[1]*l*(l+1)/(2*r*r) for l in s.ls]);return el,el*np.sqrt(bl)*(el/np.sqrt(bl)).sum(0)
    def T(s,m,tv,t,Clx=None):
        """matrix on channels l>=m at tau tv, shift t ; returns M, gap"""
        U,w,n=s.U,s.w,s.n;ls,V=s.Vm(m);nl=len(ls);g=s.g0+s.extra+tv-t
        if g.min()<=1e-4: return None,g
        M=np.zeros((nl*n,nl*n));TT=(U*((tv-t)*w))@U.T
        for q,l in enumerate(ls):
            o=slice(q*n,(q+1)*n);M[o,o]+=s.b.Cl[l]+TT-(U*(s.E[l]/g*w))@U.T
            if s.kinE is not None: M[o,o]+=s.kinE[l]
            for q2 in range(q,nl):
                X=(U*(V[q,q2]*w))@U.T;M[o,q2*n:(q2+1)*n]-=X
                if q2>q: M[q2*n:(q2+1)*n,o]-=X.T
        return M,g
def mkworld(v,et=None):
    """STO bases for eta and chi"""
    v=np.array(v)[:20].copy();v[14]=1.;v[15]=-14.;v[:6]=0.;v[7:12]=0.;setworld_old=wd.setworld
    jf.YP=YS_;B=wd.setworld(v);k=jg.K_;S=jg.S;A=k.g.A;r=A.r;nz=lambda f:f/f.sum();W=WW;W.v=v;W.k=k
    W.ez=[.75,1.25,2.,3.25,5.,8.,13.,20.];dens=[nz(r**2*np.exp(-2*z*r)*A.sw**2) for z in W.ez]+[nz(r**4*np.exp(-2*z*r)*A.sw**2) for z in (1.,2.,4.)];pot=[A.Y(0,f) for f in dens];DD=np.array([[f@y for y in pot] for f in dens]);W.ne=len(dens);W.DD=.5*(DD+DD.T);W.et0=np.zeros(W.ne);W.gap0=float(S.gap0);e,u=np.linalg.eigh(W.DD);kp=e>1e-7*e.max();W.E=u[:,kp]/np.sqrt(e[kp]);W.nx=W.E.shape[1];W.VE=[sum(c*p_ for c,p_ in zip(col,pot)) for col in W.E.T]
    rg=np.r_[0,r];from scipy.interpolate import CubicSpline
    W.sp=[CubicSpline(rg,np.r_[y[0]+(y[0]-y[1])*r[0]/(r[1]-r[0]),y]) for y in W.VE];W.rm=r[-1]
    W.cb=[(3,11.5),(2,2.25),(3,3.5),(2,1.),(3,.5),(1,1.5),(1,11.5),(1,.75),(2,16.),(3,2.25),(2,5.),(3,1.5)];rq=np.linspace(0,1,6001)[1:]**3*70;wq=np.gradient(rq);Fq=np.array([rq**m_*np.exp(-z*rq) for m_,z in W.cb]);Fd=np.array([(m_*rq**(m_-1)-z*rq**m_)*np.exp(-z*rq) for m_,z in W.cb]);Gm=(Fq*wq)@Fq.T;Gk=.5*(Fd*wq)@Fd.T+Gm;nr_=1/np.sqrt(np.diag(Gm));e_,u_=np.linalg.eigh((Gm*nr_).T*nr_);W.cc=(u_/np.sqrt(e_)).T*nr_;W.cc=W.cc[e_>1e-9]
    W.chi=[(lambda rr,c=c:sum(ci*rr**m_*np.exp(-z*rr) for ci,(m_,z) in zip(c,W.cb))) for c in W.cc];gw.NPHI=gwo.NPHI=len(W.chi);W.nl=W.nx+2;W.ng=W.nx+2+2*len(W.chi);W.G=NT+W.ng;cf_=jf.cf;b=A.bas;iv=S.jp;PS_=A.S;pp=A.p;W.Voo=[(PS_*y[:,None]).T@PS_ for y in W.VE];W.Vpp=[float((pp*pp)@y) for y in W.VE];W.dsrc=[];Vb0=[x_.copy() for x_ in S.Vb];m00=S.m0.copy();base=k.sources();lm=len(S.Vb)
    for y in W.VE:
        dV=[(b[l]*y[:,None]).T@b[l] for l in range(lm)];S.Vb=[a_+d_ for a_,d_ in zip(Vb0,dV)];S.m0=m00-dV[1][k.no[1]:,iv];s2=k.sources();W.dsrc.append({key:(ty,y2-y1) for kk in base for (key,ty,y1),(_,_,y2) in zip(base[kk],s2[kk])})
    S.Vb=Vb0;S.m0=m00;W.ys=[None]*len(YS);W.src0=k.src
    explicit(v[6])
    for i,s in enumerate(jf.PS):
        prep_y(i,s);Y=W.ys[i];U,w,r=s.U,s.w,s.r;P=np.array([U@(w*np.interp(r,jf.cf.rg,p)) for p in jf.cf.pf[0]]);N_=np.linalg.inv(P@P.T);Q_=np.eye(len(U))-P.T@N_@P
        for g_ in range(W.nx):            # the potential of eta also acts between 1s,2s and the rest
            X=(U*(-Y.dT[g_][2]*w))@U.T;c=Q_@X@P.T@N_;d0,d1,v2=Y.dT[g_];Y.dT[g_]=(d0-c@P-P.T@c.T,d1,v2)
    return W
def PPB(s):
    out=[]
    for l in (0,1): P=np.array([s.U@(s.w*np.interp(s.r,jf.cf.rg,p)) for p in jf.cf.pf[l]]);N_=sl.sqrtm(np.linalg.inv(P@P.T)).real;P=N_@P;out.append(P@s.b.Cl[l]@P.T)
    return out
def fineU(s):
    """finite-element functions on 16 Gauss points per element (exact polynomials), and the cumulative-integration matrix"""
    r=s.r.copy();r[0]=0.;U=s.U;br=np.r_[0,np.where(np.diff(r)<=1e-13*r[1:])[0]+1,len(r)]
    if len(br)==2: raise ValueError('elements')
    X,Wg=np.polynomial.legendre.leggauss(16);V=np.polynomial.legendre.legvander(X,15);iV=np.linalg.inv(V);I=np.array([(lambda p:p(X)-p(-1.))(np.polynomial.legendre.Legendre.basis(n_).integ()) for n_ in range(16)]).T@iV      # I[x,node] = int_-1^x
    rf=[];wf=[];Uf=[];Cs=[];s.FT=[]
    for a,b in zip(br[:-1],br[1:]):
        x=r[a:b];c=(x[0]+x[-1])/2;h=(x[-1]-x[0])/2;z=(x-c)/h;Vn=np.polynomial.legendre.legvander(z,len(z)-1);T_=np.polynomial.legendre.legvander(X,len(z)-1)@np.linalg.inv(Vn);s.FT.append((a,b,T_));rf.append(c+h*X);wf.append(h*Wg);Uf.append(U[:,a:b]@T_.T);Cs.append(h*I)
    return np.concatenate(rf),np.concatenate(wf),np.concatenate(Uf,1),Cs
def kacc(s,l,orb):
    """exact exchange matrix with exact radial integrals"""
    if not hasattr(s,'fine'): s.fine=fineU(s)
    rf,wf,Uf,Cs=s.fine;K=0;po=orb(rf)
    for a,p in ((0,po[0]),(0,po[1]),(1,po[2])):
        F=Uf*p
        for k in range(abs(l-a),l+a+1,2):
            G_=F*rf**k;cu=np.zeros_like(G_);tot=np.zeros(len(F))
            for e,C_ in enumerate(Cs): q=slice(16*e,16*e+16);cu[:,q]=tot[:,None]+G_[:,q]@C_.T;tot=tot+G_[:,q]@wf[q]
            L_=(F*rf**(-k-1.)*wf)@cu.T;K=K+(2*a+1)*C3(l,k,a)*(L_+L_.T)
    return K
def explicit(mu0):
    """replace the operator by the closed form  h + J - K - U + mu + sum (|p_i><g_i| + h.c.) + b_ij |p_i><p_j|  (eta = 0; the P-P block keeps its value)"""
    import ex;W=WW;E=ex.local(np.zeros(1),[(2,1.)]);W.EX=E;L0=-9./ex.RG+E.J-E.U;cf=jf.cf;PP_=[PPB(s) for s in jf.PS]
    cf.rg=np.r_[0,np.geomspace(1e-5,200.,60000)];o_=ex.sto.orb(cf.rg);cf.pf=[[o_[0],o_[1]],[o_[2]]]
    if not hasattr(W,'g0'):
        import gfit_;W.g0=gfit_.g0(W.cb)
    for i,s in enumerate(jf.PS):
        r,w,U,G=s.r,s.w,s.U,s.G;rr=np.minimum(r,59.9);lo=np.where(r<59.9,ex.itp(L0+9./ex.RG)(rr)-9./r,-0./r)+mu0;s.UK=lo;Up=ex.itp(E.U)(rr)
        for l in range(s.L+1):
            H=.5*(G*w)@G.T+(U*((lo+l*(l+1)/(2*r*r))*w))@U.T
            if l<=EXLF: H-=kacc(s,l,ex.sto.orb)
            else: s.sch[l]=schf(l,r,[0,0,1],ex.sto.orb(rr));H-=(U*(s.sch[l]*w))@U.T
            if l<2:
                P=np.array([U@(w*np.interp(r,cf.rg,p)) for p in cf.pf[l]]);N_=sl.sqrtm(np.linalg.inv(P@P.T)).real;P=N_@P;PP=PP_[17][l]
                fs=[W.g0[a](r) for a in (0,1)] if l==0 else [Up*np.interp(r,cf.rg,cf.pf[1][-1])]
                g=np.array([U@(w*f) for f in fs]);X=P.T@g;H=H+X+X.T;H=H+P.T@(PP-P@H@P.T)@P
            s.b.Cl[l]=H
        s.setfield(FLD.get(s.y))
def absorbF(xi,tot):
    W=WW
    if np.abs(xi).max()==0: return
    for i,s in enumerate(jf.PS):
        Y=W.ys[i];v=sum(xi[g]*Y.dT[g][2] for g in range(W.nl));s.extra=s.extra+v
        for l in s.ls:
            if l==0: s.b.Cl[0]=s.b.Cl[0]+sum(xi[g]*Y.dT[g][0] for g in range(W.ng))
            elif l==1: s.b.Cl[1]=s.b.Cl[1]+sum(xi[g]*Y.dT[g][1] for g in range(W.nl))
            else: s.b.Cl[l]=s.b.Cl[l]+(s.U*(v*s.w))@s.U.T
        new=[]
        for key,M,wt,c,J in jg.SRC[i]:
            dc=sum(xi[g]*Y.dS[g][key,M][0] for g in range(W.nx) if (key,M) in Y.dS[g]);dJ=J
            for g in range(W.nx):
                if (key,M) in Y.dS[g] and xi[g]!=0: dJ=dJ+Y.dS[g][key,M][1].scale(xi[g])
            new.append((key,M,wt,c+dc,dJ))
        jg.SRC[i]=new
    W.et0=W.et0+W.E@xi[:W.nx];tot+=xi
def lsM(s,M): return s.ls if M==0 else list(range(M,5))
def solveT(s,Lm,M,c):
    """pad a source given on channels M..4 (or all) to the channels of the sector"""
    ls=[l for l in s.ls if l>=M];out=np.zeros((len(ls)*s.n,)+c.shape[1:]);out[:min(len(c),len(out))]=c[:len(out)];return out
def ev(a):
    i,xg,om,lamb,mu,t,der=a;W=WW;s=jf.PS[i];Y=W.ys[i];n=s.n;w=s.w;x=xg[:NT];xi=xg[NT:];ng=W.ng;nG=NT+ng;tv=x@s.D4;vl=sum(xi[g]*Y.dT[g][2] for g in range(W.nl))
    ex0=s.extra;Cl0=s.b.Cl;s.extra=ex0+vl;U=s.U
    s.b.Cl=[Cl0[0]+sum(xi[g]*Y.dT[g][0] for g in range(ng)),Cl0[1]+sum(xi[g]*Y.dT[g][1] for g in range(W.nl))]+[c+(U*(vl*w))@U.T for c in Cl0[2:]]
    try:
        Ls={};gp=None
        Sv={0:[],1:[],2:[]};dSv={0:[],1:[],2:[]}
        for key,M_,wt,c,J in jg.SRC[i]:
            f=sum(l_*jg.wfac(ww,key) for l_,ww in zip(lamb,jg.WS))
            if f<=0: continue
            f=np.sqrt(f*wt);dl=f*np.array([(d[key,M_][0]+d[key,M_][1]@om) if (key,M_) in d else np.zeros(len(c)) for d in Y.dS]).T;Sv[M_].append(solveT(s,None,M_,f*(c+J@om)+dl@xi[:W.nx]));dSv[M_].append(solveT(s,None,M_,dl))
        for m in (0,1,2):
            if m and not Sv[m]: continue
            M,g=s.T(m,tv,t)
            if M is None: return None
            try: Ls[m]=np.linalg.cholesky(M)
            except np.linalg.LinAlgError: return None
    finally: s.extra=ex0;s.b.Cl=Cl0
    L0=Ls[0];nc=s.nc;val=mu*2*np.log(np.diag(L0)).sum()+mu*(np.log(g)*BW).sum();us={};cost=0
    for m in Ls:
        if Sv[m]: X=np.array(Sv[m]).T;u=sl.cho_solve((Ls[m],True),X,check_finite=False);us[m]=u;cost+=(X*u).sum()
    val-=cost
    if not der: return val,cost
    gG=np.zeros(nG);HG=np.zeros((nG,nG));nr=len(s.r);j,qv=Y.j,Y.q;Mi=sl.cho_solve((L0,True),np.eye(n*nc),check_finite=False);jj=(np.arange(nc)[:,None]*n+j[None]);qs=qv*np.sqrt(w)
    d1=1+s.E/g**2;d2=-2*s.E/g**3           # d/dtau of (tau - E/g) and second derivative, per channel
    dg_=np.zeros((nc,nr));H4=np.zeros((nr,nr))
    for c in range(nc):
        for c2 in range(c,nc):
            B=Mi[c*n:(c+1)*n,c2*n:(c2+1)*n][np.ix_(j,j)]
            if c==c2: dg_[c]=np.diag(B)*qs**2
            B=B*B;B*=d1[c][:,None];B*=d1[c2][None];H4+=B
            if c2>c: H4+=B.T
    H4*=-mu*np.outer(qs**2,qs**2)
    gb=mu*BW/g;Hb=-gb/g
    E=s.D4;gl=mu*(d1*dg_).sum(0)+gb;rr=np.arange(nr);H4[rr,rr]+=mu*(d2*dg_).sum(0)+Hb;gG[:NT]+=E@gl;HG[:NT,:NT]+=E@H4@E.T
    # generators
    Wm=[];dB=[]
    for g_ in range(ng):
        d0,d1_,v2=Y.dT[g_];B={}
        if d0 is not None: B[0]=d0.copy()
        if d1_ is not None: B[1]=d1_.copy()
        if v2 is not None:
            for c in range(nc):
                X=(U*(v2*(s.E[c]/g**2)*w))@U.T
                if c>=2: X=X+(U*(v2*w))@U.T
                B[c]=B[c]+X if c in B else X
        dB.append(B);kc=max(B)+1;Q=np.zeros((n*nc,n*kc))
        for c,X in B.items(): Q[:,c*n:(c+1)*n]=Mi[:,c*n:(c+1)*n]@X
        Wm.append(Q)
    V2=np.array([Y.dT[g_][2] if Y.dT[g_][2] is not None else 0*s.r for g_ in range(ng)]);dE=(d2*dg_).sum(0)*mu
    gx=np.array([mu*np.trace(X) for X in Wm])+V2@gb;TX=np.zeros((ng,ng))
    for a1 in range(ng):
        ka=Wm[a1].shape[1]
        for a2_ in range(a1,ng):
            kb=Wm[a2_].shape[1];TX[a1,a2_]=TX[a2_,a1]=np.einsum('ij,ji->',Wm[a1][:kb],Wm[a2_][:ka])
    HG[NT:,NT:]+=-mu*TX+np.einsum('gr,hr,r->gh',V2,V2,dE+Hb);gG[NT:]+=gx
    Hx=np.zeros((ng,nr))
    for g_ in range(ng):
        X=Wm[g_]
        dd=np.zeros(nr)
        kc=X.shape[1]
        for c in range(nc): dd+=d1[c]*np.einsum('kr,kr->r',X[c*n+j,:].T,Mi[:kc,c*n+j])*qs**2
        Hx[g_]=-mu*dd+(dE+Hb)*V2[g_]
    c_=E@Hx.T;HG[:NT,NT:]+=c_;HG[NT:,:NT]+=c_.T
    for m in us:
        ls=[l for l in s.ls if l>=m];nl=len(ls)
        for v_ in range(us[m].shape[1]):
            uu=us[m][:,v_];ub=uu.reshape(nl,n);ug=ub[:,j]*qv;dm=d1[ls];d2m=d2[ls];den=(d2m*ug**2).sum(0)*w;X=np.zeros((n*nl,nG));gG[:NT]+=E@((dm*ug**2).sum(0)*w)
            f=dm*ug*qv*w                                     # nl x nr
            for q in range(nl):
                Z_=E*f[q];o=np.zeros((NT,n));np.add.at(o.T,j,Z_.T);X[q*n:(q+1)*n,:NT]-=o.T
            HG[:NT,:NT]+=(E*den)@E.T
            for g_ in range(ng):
                d_=np.zeros(n*nl)
                for q,l in enumerate(ls):
                    if l in dB[g_]: d_[q*n:(q+1)*n]=dB[g_][l]@ub[q]
                X[:,NT+g_]-=d_;gG[NT+g_]+=uu@d_
            HG[NT:,NT:]+=(V2*den)@V2.T;cc=(E*den)@V2.T;HG[:NT,NT:]+=cc;HG[NT:,:NT]+=cc.T
            X[:,NT:NT+W.nx]+=dSv[m][v_];gG[NT:NT+W.nx]-=2*dSv[m][v_].T@uu;q_=sl.solve_triangular(Ls[m],X,lower=True,check_finite=False);HG-=2*q_.T@q_
    return val,cost,gG,HG
if __name__=='__main__':
    # derivative test
    q=pickle.load(open('gwo_a.pkl','rb'));t0=time.time();mkworld(q['v']);print('setup %.0fs'%(time.time()-t0),'gap0 %.4f'%WW.gap0,'nx',WW.nx,'ng',WW.ng);xg=np.r_[q['x'],np.zeros(WW.ng)];lamb=np.ones(len(jg.WS))/len(jg.WS);rng=np.random.default_rng(0)
    i=9;t=.002
    while ev((i,xg,q['om'],lamb,1e-5,t,False)) is None: t-=.05
    t-=.05;t0=time.time();o=ev((i,xg,q['om'],lamb,1e-5,t,True));print('y',YS[i],'t',t,'time %.1f'%(time.time()-t0),'cost',o[1]);f=lambda d:ev((i,xg+d,q['om'],lamb,1e-5,t,False))[0]
    for nm,sl_ in (('tau',slice(0,NT)),('eta',slice(NT,NT+WW.nx)),('mu',slice(NT+WW.nx,NT+WW.nx+1)),('chi',slice(NT+WW.nl,None))):
        d=np.zeros(NT+WW.ng);d[sl_]=rng.normal(size=len(d[sl_]))*1e-4;print(nm,'g %.6e %.6e'%(o[2]@d,(f(d)-f(-d))/2),'H %.6e %.6e'%(d@o[3]@d,f(d)+f(-d)-2*o[0]))
    d=rng.normal(size=NT+WW.ng)*1e-4;print('all g %.6e %.6e'%(o[2]@d,(f(d)-f(-d))/2),'H %.6e %.6e'%(d@o[3]@d,f(d)+f(-d)-2*o[0]))
