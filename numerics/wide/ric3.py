"""ric2 + whole-u field (a, al) given as functions of r ; tail from the residual multipoles"""
import sys
_ar3=sys.argv[1:];sys.argv=['x',_ar3[0],'0'];from ric2 import *
BUD=[.01,.1]
def ricF(s,L,a_f,al_f,dal_f,nst=1200,r0=2e-3,EXL=1,shift=0.,M_=0,tailK=150,theta=None,want=False):
    S_=s.S;b=S_.b;U=S_.U;n=S_.n;w=S_.w;y=s.y;Rm=min(S_.r[-1],45.);WZ=np.interp(np.log(S_.r),np.log(KW_),jf.cf.f.wz);h_=(np.log(Rm)-np.log(r0))/nst;of=((np.log(Rm)-np.log(y))/h_)%1.;tg=np.log(Rm)-h_*(np.arange(nst+1)+of-.25);rf=np.exp(np.r_[tg,(tg[1:]+tg[:-1])/2]);fn=s.fn.setup(np.minimum(rf,S_.r[-1]));val=lambda c:fn((c[s.j]*s.qv)[None])[0];UR=fn((S_.UR*S_.r)[None])[0]/rf;WF=np.interp(np.log(rf),np.log(KW_),jf.cf.f.wz);tau=np.interp(rf,kn,unp(x)@S_.hy)
    ls=list(range(M_,L+1));nc=len(ls);fin={};aa,al,dal=a_f(rf),al_f(rf),dal_f(rf)
    for l in (0,1):
        if l not in ls: continue
        if l not in s.__dict__.setdefault('fin',{}):
            Hl=.5*(S_.G*w)@S_.G.T+(U*((S_.UR+l*(l+1)/(2*S_.r**2))*w))@U.T;Hl=Hl+(U*(WZ*w))@U.T-jf.kpfe(b,l);D=b.Cl[l]-Hl;P=np.array([U@(w*np.interp(S_.r,jf.cf.rg,p_)) for p_ in jf.cf.pf[l]]);P=np.linalg.qr(P.T)[0];G=D@P-.5*P@(P.T@D@P);s.fin[l]=(P.T,G.T)
        fin[l]=s.fin[l]
    st=[]
    for l in fin:
        for q_ in (0,1):
            for c in fin[l][q_]: st.append((ls.index(l),val(c)))
    ex=[]
    for l in ls:
        if l>EXL: continue
        for a in (0,1):
            for c in jf.cf.pf[a]:
                pf_=np.interp(rf,jf.cf.rg,c)
                for kq_ in range(abs(l-a),l+a+1,2): ex.append((ls.index(l),kq_,C3[l,kq_,a]*(2*a+1),pf_))
    ns,ne=len(st),len(ex);Nn=nc+ns+ne;B=np.zeros((Nn,Nn));o=nc
    for l in fin:
        m=len(fin[l][0])
        for c in range(m): B[o+c,o+m+c]=B[o+m+c,o+c]=1.
        o+=2*m
    lo=np.minimum(rf,y);hi=np.maximum(rf,y);qq=lo/hi;Kx=tailK;k_=np.arange(Kx+1)[:,None];wk=np.exp(k_*np.log(qq))/hi
    nr=np.zeros((Kx,len(rf)))
    for k in range(Kx): nr[k]=rf*wk[k]-y*((k/(2*k-1)*wk[k-1] if k else 0)+(k+1)/(2*k+3)*wk[k+1])
    res=(1-al)/2*wk[:Kx]-dal/4*nr;sq=res**2/(2*np.arange(Kx)[:,None]+1);cum=np.cumsum(sq,0);tot=cum[-1]
    # analytic rest of the sum for the singular part (1-al)/2 w_k, k>=Kx
    tot=tot+((1-al)/2/hi)**2*qq**(2*Kx)*np.minimum(1/((2*Kx+1)*np.maximum(1-qq**2,1e-12)),.5*np.log(1/np.maximum(Kx*(1-qq),1e-9)+1)+0.)
    A=(L+1)*(L+2)/(2*rf**2);Wb=al**2/(8*aa);one=np.abs(1-al);a2=np.clip(one/np.sqrt(8*A),1e-4,None);a2=np.minimum(a2,.995-aa);gap=(1-aa-a2)*A+UR+tau+(0 if not SCH else WF-sum((2*a+1)*2/(L+.5)/(2*L+1)*rf*np.interp(rf,jf.cf.rg,c)**2*1.5 for a in (0,1) for c in jf.cf.pf[a]))-Wb-one**2/(8*a2)-shift;gapm=gap.min()
    if gapm<=1e-3: return False,9.,Nn,{},gapm
    th=np.array([1.,1.,.7,.5,.35,.25,.18,.13,.1,.08,.06,.05,.04])[:nc] if theta is None else theta;th=th/th.sum();el=np.array([np.sqrt((2*l+1)*np.maximum(tot-cum[L-l],0)) for l in ls]);bl=np.array([BUD[0]+BUD[1]*l*(l+1)/(2*rf**2) for l in ls]);SSS=(el/np.sqrt(bl)).sum(0);ML=np.zeros((len(rf),nc,nc))
    for q_,l in enumerate(ls):
        ML[:,q_,q_]=UR+tau+l*(l+1)/(2*rf**2)*(1-aa)+(WF if l<=EXL or SCH else 0)-shift-Wb-(0 if l<=EXL or not SCH else sum((2*a+1)*C3[l,kq,a]*(2/(kq+.5))*rf*np.interp(rf,jf.cf.rg,c)**2 for a in (0,1) for c in jf.cf.pf[a] for kq in range(abs(l-a),l+a+1,2)))
        for q2,l2 in enumerate(ls): ML[:,q_,q2]-=sum(ckc(l,k,l2,M_)*res[k] for k in range(abs(l-l2),l+l2+1,2))
        ML[:,q_,q_]-=el[q_]*np.sqrt(bl[q_])*SSS/gap
    keys=[(key,wt,c+J@om) for key,M,wt,c,J in jg.SRC[s.i] if M==M_] if M_==0 else [];nc0=S_.nc;Sg=np.array([[val(c[l*n:(l+1)*n]) if l<nc0 else 0*rf for l in ls] for _,_,c in keys]) if keys else np.zeros((0,nc,len(rf)));nS=len(keys)
    qx=np.array([q_ for _,q_ in st]) if ns else np.zeros((0,len(rf)));ch=np.array([l for l,_ in st],int);qe=np.array([p_ for *_,p_ in ex]) if ne else np.zeros((0,len(rf)));che=np.array([l for l,*_ in ex],int);ke=np.array([k_ for _,k_,_,_ in ex],float);ce=np.array([c for _,_,c,_ in ex],float);AI=np.arange(nc);es=np.arange(ns);ee=np.arange(ne)
    def rhs(Sig,sg,g):
        r=rf[g];kap=1-aa[g];M=np.zeros((Nn,Nn));M[:nc,:nc]=ML[g];A=np.zeros((Nn,Nn));A[AI,AI]=1/r
        if ne: v_=ce*qe[:,g]/r;M[che,nc+ns+ee]-=v_;M[nc+ns+ee,che]-=v_;A[nc+ns+ee,che]=qe[:,g];A[nc+ns+ee,nc+ns+ee]=-ke/r
        if ns: A[nc+es,ch]=qx[:,g]
        SA=Sig@A;Sw=Sig[:,:nc];dS=-(M+SA+SA.T-(2/kap)*Sw@Sw.T);sw=sg[:,:nc];src=np.zeros((nS,Nn));src[:,:nc]=Sg[:,:,g];return dS,-(src+sg@A-(2/kap)*sw@Sw.T),(2/kap)*(sw**2).sum(1)
    Sig=B.copy();sg=np.zeros((nS,Nn));e=np.zeros(nS);h=(tg[1]-tg[0]);ok=True
    for t in range(nst):
        g0,gm,g1=t,nst+1+t,t+1;r1,rm_,r2=rf[g0],rf[gm],rf[g1];k1=[r1*u for u in rhs(Sig,sg,g0)];k2=[rm_*u for u in rhs(Sig+h/2*k1[0],sg+h/2*k1[1],gm)];k3=[rm_*u for u in rhs(Sig+h/2*k2[0],sg+h/2*k2[1],gm)];k4=[r2*u for u in rhs(Sig+h*k3[0],sg+h*k3[1],g1)]
        Sig=Sig+h/6*(k1[0]+2*k2[0]+2*k3[0]+k4[0]);sg=sg+h/6*(k1[1]+2*k2[1]+2*k3[1]+k4[1]);e=e+h/6*(k1[2]+2*k2[2]+2*k3[2]+k4[2])
        if not np.isfinite(Sig).all() or np.abs(Sig[:nc,:nc]).max()*r2>1e4: ok=False;break
    return ok,rf[t+1],Nn,{k_:wt*(-e_) for (k_,wt,_),e_ in zip(keys,e)},gapm
from sympy.physics.wigner import wigner_3j as w3
C3={(l,k,a):float(w3(l,k,a,0,0,0)**2) for l in range(24) for a in (0,1) for k in range(abs(l-a),l+a+1,2)}
SCH=int(os.environ.get('SCH','0'))
BUD=[.01,.1]
def shape(y,p):
    """bump in s=ln(r/y): al = (1-(s/b)^2)_+^2 with b=bl (r<y), br (r>y); a = a0*al*(r/y)^g"""
    bl,br,a0,g,am=p
    def al(r): s_=np.log(r/y);b=np.where(s_<0,bl,br);return np.maximum(1-(s_/b)**2,0)**2
    def dal(r): s_=np.log(r/y);b=np.where(s_<0,bl,br);return -4*s_/b**2*np.maximum(1-(s_/b)**2,0)/r
    def a(r): return np.minimum(a0*al(r)**am*np.minimum(r/y,1.)**g+1e-3,.97)
    return a,al,dal
def tm(s,L,p,lo=-.06,hi=.06,it=7,nst=500,**k):
    f=shape(s.y,p)
    if not ricF(s,L,*f,shift=lo,nst=nst,**k)[0]: return -9.
    for _ in range(it):
        m=(lo+hi)/2
        if ricF(s,L,*f,shift=m,nst=nst,**k)[0]: lo=m
        else: hi=m
    return lo
if __name__=='__main__':
    from scipy.optimize import minimize as mz
    for i in [int(a) for a in _ar3[1].split(',')]:
        C=RC(i);t0=time.time();best=(-9,);L=int(os.environ.get('L','8'))
        for p0 in ((.7,.7,.5,.5,1.),(1.1,.9,.6,.5,1.),(.4,.5,.4,.3,1.)):
            f=lambda v:-tm(C,L,np.abs(v)) if (np.abs(v)[:2]>.05).all() else 9.
            o=mz(f,p0,method='Nelder-Mead',options=dict(maxfev=45,xatol=.02,fatol=2e-4,initial_simplex=np.array([p0]+[np.array(p0)*(1+.35*np.eye(5)[j]) for j in range(5)])))
            if -o.fun>best[0]: best=(-o.fun,np.abs(o.x).round(3))
        print('y %.2f'%C.y,'L',L,'t_max with field %.4f'%best[0],best[1],'%.0fs'%(time.time()-t0),flush=True)
