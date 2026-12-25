"""prototype of the Riccati certificate for one distance y (m=0): third, independent check of T_y >= 0 and of the source cost"""
import sys;IY=[int(a) for a in sys.argv[2].split(',')];SRCF=sys.argv[1];sys.argv=['x']
from gwo import *
q=pickle.load(open(SRCF,'rb'));setup(q['v']);xo=q['xi'];xi0=np.zeros(WW.ng);xi0[:WW.nx+1]=xo[:WW.nx+1]
if len(xo)==WW.ng: xi0=xo
else: xi0[WW.nx+2:]=xo[-2*NPHI:]
absorb(xi0,np.zeros(WW.ng));x,Z,om=q['x'],q['Z'],q['om']
def unp(v): X=np.zeros((N,N));X[I_,J_]=v;X[J_,I_]=-v;return X
EXL=int(os.environ.get('EXL','5'))        # exchange exact for l<=EXL, W local above
class Fn:
    """piecewise polynomial through the element nodes"""
    def __init__(s,r,n=6): s.r=r.reshape(-1,n);s.n=n;s.ed=np.r_[0,s.r[:,-1]];xx=np.linspace(0,1,2);s.lag=None
    def setup(s,rf):
        e=np.clip(np.searchsorted(s.ed,rf,side='left')-1,0,len(s.r)-1);X=s.r[e].copy();X[e==0,0]=0.;L=np.ones((len(rf),s.n))
        for i in range(s.n):
            for j in range(s.n):
                if i!=j: L[:,i]*=(rf-X[:,j])/(X[:,i]-X[:,j])
        s.e,s.L=e,L;return s
    def __call__(s,vals): v=np.asarray(vals).reshape(vals.shape[:-1]+s.r.shape);return np.einsum('...ri,ri->...r',v[...,s.e,:],s.L)
def riccati(i,nst=3000,r0=2e-3,delta=0.,ret=False):
    s=jf.PS[i];z=Z[i];b=s.b;n,nc=s.n,s.nc;w=s.w;p=np.einsum('ajr,j->ar',s.D,z);p[4]=x@s.D4;R=s.O(p,0.);U=s.U;NNn=int(os.environ.get('NN','6'))
    fr=s.b.rq if hasattr(s.b,'rq') else s.r;fn=Fn(s.r,NNn);Rm=min(s.r[-1],45.)
    # finite rank parts and exchange
    chan=[];st=[]     # st: list of dict(l,kind,k,qf)
    WZ=np.interp(np.log(s.r),np.log(KW_),jf.cf.f.wz);UK=s.UR+WZ   # local part without W
    j=np.argmax(np.abs(U),0);qv=U[j,np.arange(len(s.r))]
    fin={}
    for l in range(nc):
        Hl=.5*(s.G*w)@s.G.T+(U*((s.UR+l*(l+1)/(2*s.r**2))*w))@U.T
        if l<=EXL: Hl=Hl+(U*(WZ*w))@U.T-jf.kpfe(b,l)
        D=b.Cl[l]-Hl
        if l<2:
            P=np.array([U@(w*np.interp(s.r,jf.cf.rg,p_)) for p_ in jf.cf.pf[l]]);P=np.linalg.qr(P.T)[0];G=D@P-.5*P@(P.T@D@P);res=np.abs(D-P@G.T-G@P.T).max();fin[l]=(P.T,G.T,res)
    # grid functions on integration grid (log), from R to r0
    tg=np.linspace(np.log(Rm),np.log(r0),nst+1);rf=np.exp(np.r_[tg,(tg[1:]+tg[:-1])/2]);fn.setup(np.minimum(rf,s.r[-1]));val=lambda c:fn(((c[j]*qv)[None])/s.r[None])[0]*rf if False else fn((c[j]*qv)[None])[0]
    k=s.k;ip_=lambda zz:np.interp(rf,k,zz);nk=s.nk
    pr=np.array([ip_(z[:nk]),ip_(z[nk:2*nk]),0*rf,ip_(z[2*nk:]),np.interp(rf,kn,unp(x)@s.hy)]);kk=np.clip(np.searchsorted(k,rf)-1,0,nk-2);dal=np.diff(z[nk:2*nk])/np.diff(k);pr[2]=np.where((rf>k[0])&(rf<k[-1]),dal[kk],0.)
    # recompute the local matrix O on the fine grid
    s2=World();y=s.y;L=s.L;NH=10;lo=np.minimum(rf,y);hi=np.maximum(rf,y);Kx=2*L+NH+3;wk=[lo**q_/hi**(q_+1) for q_ in range(Kx+1)];nr=[rf*wk[q_]-y*((q_/(2*q_-1)*wk[q_-1] if q_ else 0)+(q_+1)/(2*q_+3)*wk[q_+1]) for q_ in range(Kx)];f=lambda A,l,h:sum(ckc(l,q_,h,0)*A[q_] for q_ in range(abs(l-h),l+h+1,2));sv={a:getattr(s,a) for a in ('Vll','Nll','Vlh','Nlh','hh','cl','UR')}
    s.Vll=np.array([[f(wk,l,h) for h in s.ls] for l in s.ls]);s.Nll=np.array([[f(nr,l,h) for h in s.ls] for l in s.ls]);s.Vlh=np.array([[f(wk,l,h) for h in s.hs] for l in s.ls]);s.Nlh=np.array([[f(nr,l,h) for h in s.hs] for l in s.ls]);s.hh=np.array([h*(h+1) for h in s.hs])[:,None]/(2*rf*rf);s.cl=np.array([l*(l+1) for l in s.ls])[:,None]/(2*rf*rf);UR=fn((s.UR*s.r)[None])[0]/rf;s.UR=UR
    O=s.O(pr,0.)
    for a in sv: setattr(s,a,sv[a])
    WF=np.interp(np.log(rf),np.log(KW_),jf.cf.f.wz);a_=pr[0];tau=pr[4]
    # states
    st=[]
    for l in range(min(2,nc)):
        P,G,res=fin[l]
        for c in P: st.append((l,'p',0,val(c)))
        for c in G: st.append((l,'g',0,val(c)))
    ex=[]
    for l in range(min(nc,EXL+1)):
        for a in (0,1):
            for c in jf.cf.pf[a]:
                pf_=np.interp(rf,jf.cf.rg,c)
                for kq_ in range(abs(l-a),l+a+1,2):
                    from sympy.physics.wigner import wigner_3j as w3
                    ex.append((l,kq_,float(w3(l,kq_,a,0,0,0)**2)*(2*a+1),pf_))
    ns=len(st);ne=len(ex);Nn=nc+ns+ne;B=np.zeros((Nn,Nn));o=nc
    for l in range(min(2,nc)):
        m=len(fin[l][0])
        for c in range(m): B[o+c,o+m+c]=B[o+m+c,o+c]=1.
        o+=2*m
    ML=np.zeros((len(rf),nc,nc))
    for l in range(nc):
        ML[:,l,l]=UR+tau+l*(l+1)/(2*rf**2)+(WF if l<=EXL else 0)
        for l2 in range(nc): ML[:,l,l2]-=O[l,l2]
    # sources
    keys=[(key,wt,c+J@om) for key,M,wt,c,J in jg.SRC[i] if M==0];Sg=np.array([[val(c[q_*n:(q_+1)*n]) for q_ in range(nc)] for _,_,c in keys]) if keys else np.zeros((0,nc,len(rf)));nS=len(keys)
    qx=np.array([q_ for *_,q_ in st]) if ns else np.zeros((0,len(rf)));ch=[l for l,*_ in st];qe=np.array([p_ for *_,p_ in ex]);che=[l for l,*_ in ex];ke=np.array([k_ for _,k_,_,_ in ex]);ce=np.array([c for _,_,c,_ in ex])
    AI=np.arange(Nn)
    def rhs(Sig,sg,g):
        r=rf[g];kap=1-a_[g];M=np.zeros((Nn,Nn));M[:nc,:nc]=ML[g]
        for e in range(ne): M[che[e],nc+ns+e]-=ce[e]*qe[e,g]/r;M[nc+ns+e,che[e]]-=ce[e]*qe[e,g]/r
        # M contains the full l(l+1)/2r^2 and O the subtracted a-part ; w'=v+w/r  -> kinetic kap/2 v^2
        A=np.zeros((Nn,Nn));A[AI[:nc],AI[:nc]]=1/r
        for e in range(ns): A[nc+e,ch[e]]=qx[e,g]
        for e in range(ne): A[nc+ns+e,che[e]]=qe[e,g];A[nc+ns+e,nc+ns+e]=-ke[e]/r
        SA=Sig@A;Sw=Sig[:,:nc];dS=-(M+SA+SA.T-(2/kap)*Sw@Sw.T)
        sw=sg[:,:nc];src=np.zeros((nS,Nn));src[:,:nc]=Sg[:,:,g];ds=-(src+sg@A-(2/kap)*sw@Sw.T);de=(2/kap)*(sw**2).sum(1);return dS,ds,de
    Sig=B.copy();sg=np.zeros((nS,Nn));e=np.zeros(nS);h=(tg[1]-tg[0]);ok=True;mx=[]
    for t in range(nst):
        g0,gm,g1=t,nst+1+t,t+1;r1,rm_,r2=rf[g0],rf[gm],rf[g1]
        k1=[r1*u for u in rhs(Sig,sg,g0)];k2=[rm_*u for u in rhs(Sig+h/2*k1[0],sg+h/2*k1[1],gm)];k3=[rm_*u for u in rhs(Sig+h/2*k2[0],sg+h/2*k2[1],gm)];k4=[r2*u for u in rhs(Sig+h*k3[0],sg+h*k3[1],g1)]
        Sig=Sig+h/6*(k1[0]+2*k2[0]+2*k3[0]+k4[0]);sg=sg+h/6*(k1[1]+2*k2[1]+2*k3[1]+k4[1]);e=e+h/6*(k1[2]+2*k2[2]+2*k3[2]+k4[2])
        if not np.isfinite(Sig).all() or np.abs(Sig[:nc,:nc]).max()*r2>1e4: ok=False;break
    cost={k_:wt*(-e_) for (k_,wt,_),e_ in zip(keys,e)}
    return ok,rf[t+1],Nn,cost,np.linalg.eigvalsh(Sig[:nc,:nc]*r2)[[0,-1]] if ok else None,[fin[l][2] for l in fin]
if __name__=='__main__':
    for i in IY:
        t0=time.time();F=jg.facs((i,x,Z[i]));c0={key:wt*(c+J@om)@sl.cho_solve(F[M],c+J@om) for key,M,wt,c,J in jg.SRC[i] if M==0}
        for nst in (1500,4000):
            o=riccati(i,nst);print('y %.3f'%YS[i],'steps',nst,'positive',o[0],'r_end %.4f'%o[1],'N',o[2],'cost Riccati',{k_:round(float(v_),6) for k_,v_ in o[3].items()},'FE',{k_:round(float(v_),6) for k_,v_ in c0.items()},'S_ww r',o[4],'fin',[f'{f:.0e}' for f in o[5]],'%.0fs'%(time.time()-t0),flush=True)
