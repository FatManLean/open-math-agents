"""P exact / Q radial field:  -V_y/2 on Q x Q replaced by  -K_y = 1/2 div a grad - [(1-al)/(2|r-y|)+|al'|/4+al^2/(8a)]  (al(y)=1), P-P and P-Q couplings exact.
per y: maximise t (C and tau from a saved solution)"""
from gwo import *
LQ=9;DBG=[0]
def prob(i):
    """returns block data"""
    s=jf.PS[i];b=s.b;y=s.y;r,w=s.r,s.w;U,G=s.U,s.G;n=s.n;cf_=jf.cf
    P={l:np.array([U@(w*np.interp(r,cf_.rg,p)) for p in cf_.pf[l]]) for l in (0,1)};PO=[]
    for l in (0,1): q=np.linalg.qr(P[l].T)[0];PO.append(q)            # orthonormal columns
    lo=np.minimum(r,y);hi=np.maximum(r,y)
    return s,PO,lo,hi
def setf(s,nk=9):
    """field variables: al = 1 - int_r^y d (r<y), d>=0 hats in r on (0,y); beyond y: al=1-int_y^r e, e>=0; a: hats in log r"""
    y=s.y;r=s.r;kn_=y*np.r_[0,.12,.25,.4,.55,.7,.82,.92,1.];hat=lambda K:np.array([np.interp(r,K,np.eye(len(K))[j],left=np.eye(len(K))[j][0],right=np.eye(len(K))[j][-1]) for j in range(len(K))])
    H=hat(kn_)*(r<y);fr=np.linspace(0,y,2001);Hf=np.array([np.interp(fr,kn_,np.eye(9)[j]) for j in range(9)]);c=np.array([np.r_[0,np.cumsum((h[1:]+h[:-1])/2)*(fr[1]-fr[0])] for h in Hf]);I=np.array([np.where(r<y,q[-1]-np.interp(r,fr,q),0) for q in c]) # int_r^y
    k2=y+np.r_[0,1.,2.5,5,10,20,40];H2=np.array([np.interp(r,k2,np.eye(7)[j],right=0) for j in range(7)])*(r>y);f2=np.linspace(y,y+40,4001);Hf2=np.array([np.interp(f2,k2,np.eye(7)[j]) for j in range(7)]);c2=np.array([np.r_[0,np.cumsum((h[1:]+h[:-1])/2)*(f2[1]-f2[0])] for h in Hf2]);I2=np.array([np.where(r>y,np.interp(r,f2,q),0) for q in c2])
    ka=np.unique(np.r_[y*np.array([.05,.2,.4,.6,.8,1.,1.3]),y+np.array([1.,3,8,20])]);A=np.array([np.interp(np.log(r),np.log(ka),np.eye(len(ka))[j]) for j in range(len(ka))]);return np.r_[I,I2],np.r_[H,H2],A,c[:,-1],c2[:,-1],ka
def solve(i,x,mm=0,show=False,t0=None):
    s,PO,lo,hi=prob(i);r,w,U,G,n,y=s.r,s.w,s.U,s.G,s.n,s.y;ls=list(range(mm,LQ+1));nl=len(ls);tv=x@s.D4;I,H,A,tot,tot2,ka=setf(s);nd=len(I);na=len(A)
    # Q-block in every channel, P coefficients
    Bq=[];off=[0];Pc=[]
    for l in ls:
        if l<2: q=PO[l];F=np.linalg.svd(np.eye(n)-q@q.T)[0][:,:n-q.shape[1]];Pc.append(q)
        else: F=np.eye(n);Pc.append(None)
        Bq.append(F)
    npp=sum(p.shape[1] for p in Pc if p is not None);sz=[f.shape[1] for f in Bq]
    # constant part : full operator C+tau with exact V on P-P and P-Q
    ord_=[];cols=[]
    Cl=lambda l:(s.b.Cl[l] if l<6 else s.b.Cl[5]+(U*((l*(l+1)-30)/(2*r*r)*w))@U.T)+(U*(tv*w))@U.T
    vm=lambda l,l2:(U*(.5*sum(ckc(l,k,l2,mm)*lo**k/hi**(k+1) for k in range(abs(l-l2),l+l2+1,2))*w))@U.T
    plist=[(q,l,j) for q,l in enumerate(ls) if Pc[q] is not None for j in range(Pc[q].shape[1])]
    off=np.r_[npp,npp+np.cumsum(sz)];N=off[-1];M0=np.zeros((N,N));C_=[Cl(l) for l in ls]
    for a,(q,l,j) in enumerate(plist):
        v=Pc[q][:,j]
        for a2,(q2,l2,j2) in enumerate(plist): M0[a,a2]=(v@C_[q]@Pc[q2][:,j2] if q==q2 else 0)-v@vm(l,l2)@Pc[q2][:,j2]
        for q2,l2 in enumerate(ls):
            e=-v@vm(l,l2)@Bq[q2]
            if q2==q: e=e+v@C_[q]@Bq[q2]
            M0[a,off[q2]:off[q2+1]]=e;M0[off[q2]:off[q2+1],a]=e
    for q in range(nl): o=slice(off[q],off[q+1]);M0[o,o]=Bq[q].T@C_[q]@Bq[q]
    UB=[f.T@U for f in Bq];GB=[f.T@G for f in Bq];iv=1/(2*np.maximum(np.abs(r-y),1e-9));B0=[M0[off[q]:off[q+1],off[q]:off[q+1]] for q in range(nl)];R0=[M0[off[q]:off[q+1],:npp] for q in range(nl)];PP=M0[:npp,:npp]
    def fld(z):
        d,a=z[:nd],np.clip(z[nd:]@A,1e-9,None);om=d@I;al=1-om;return al,a,om*iv+d@np.abs(H)/4+al*al/(8*a)
    def fac(z,t):
        al,a,Wf=fld(z);Ls=[];K=PP-t*np.eye(npp);X=[];ld=0
        for q,l in enumerate(ls):
            S_=B0[q]-t*np.eye(sz[q])-.5*(GB[q]*(a*w))@GB[q].T-(UB[q]*((a*l*(l+1)/(2*r*r)+Wf)*w))@UB[q].T
            try: L=np.linalg.cholesky(S_)
            except np.linalg.LinAlgError: return None
            Ls.append(L);x_=sl.cho_solve((L,True),R0[q],check_finite=False);X.append(x_);K=K-R0[q].T@x_;ld+=2*np.log(np.diag(L)).sum()
        try: LK=np.linalg.cholesky(K)
        except np.linalg.LinAlgError: return None
        return Ls,X,LK,ld+2*np.log(np.diag(LK)).sum()
    z=np.r_[np.full(9,.9/y),np.zeros(7)+1e-4,np.clip(.6*ka/(ka+1.),.03,.6)];NZ=nd+na+1
    def bar(z): d,a=z[:nd],z[nd:];return np.r_[d,a,1-a,1-tot@d[:9],1-tot2@d[9:]]
    z[:9]*=.85/(tot@z[:9]);z[9:16]=.01/tot2.sum()
    J=np.zeros((len(bar(z)),nd+na));J[:nd,:nd]=np.eye(nd);J[nd:nd+na,nd:]=np.eye(na);J[nd+na:nd+2*na,nd:]=-np.eye(na);J[-2,:9]=-tot;J[-1,9:nd]=-tot2
    t=0.
    while fac(z,t) is None: t-=.1
    def f(z,t,mu):
        b=bar(z)
        if b.min()<=0: return None
        F=fac(z,t);return None if F is None else t+mu*(F[3]+np.log(b).sum())
    sgn=np.abs(H)/4
    for mu in (3e-4,1e-4,3e-5,1e-5):
        for it in range(30):
            al,a,Wf=fld(z);Ls,X,LK,_=fac(z,t);b=bar(z);g=np.zeros(NZ);Hs=np.zeros((NZ,NZ));Ki=sl.cho_solve((LK,True),np.eye(npp))
            PW=np.zeros((NZ,len(r)));PA=np.zeros((NZ,len(r)))
            for j in range(nd): PW[j]=I[j]*iv+sgn[j]-al*I[j]/(4*a)
            for j in range(na): PA[nd+j]=A[j];PW[nd+j]=-al*al/(8*a*a)*A[j]
            rho=0*r;XDX=np.zeros((NZ,npp,npp));DXs=[]
            g[-1]+=mu*(-np.trace(Ki))
            for q,l in enumerate(ls):
                Si=sl.cho_solve((Ls[q],True),np.eye(sz[q]),check_finite=False);Ds=np.array([-(UB[q]*((PW[j]+PA[j]*l*(l+1)/(2*r*r))*w))@UB[q].T-(.5*(GB[q]*(PA[j]*w))@GB[q].T if nd<=j<NZ-1 else 0) for j in range(NZ-1)]+[-np.eye(sz[q])])
                Y=Si@Ds;g+=mu*np.einsum('jii->j',Y);Yt=Y.transpose(0,2,1).reshape(NZ,-1);Hs-=mu*Y.reshape(NZ,-1)@Yt.T
                DX=Ds@X[q];XDX+=np.einsum('ia,jib->jab',X[q],DX);SX=Si@DX;Hs-=2*mu*np.einsum('jia,kib,ba->jk',DX,SX,Ki,optimize=True)
                ux=UB[q].T@X[q];rho+=(np.einsum('ir,ij,jr->r',UB[q],Si,UB[q],optimize=True)+np.einsum('ra,ab,rb->r',ux,Ki,ux))*w*mu
            XDX[-1]-=np.eye(npp);g+=mu*np.einsum('jab,ba->j',XDX,Ki);g[-1]+=mu*np.trace(Ki);T_=Ki@XDX;Hs-=mu*np.einsum('jab,kba->jk',T_,T_)
            dA=np.r_[-I,np.zeros((na,len(r)))];da_=np.r_[np.zeros((nd,len(r))),A];e=(dA/np.sqrt(a)-al*da_/a**1.5);Hs[:-1,:-1]-=(e*rho/4)@e.T
            g[-1]+=1;g[:-1]+=mu*J.T@(1/b);Hs[:-1,:-1]-=mu*(J.T/b**2)@J
            if DBG[0]:
                DBG[0]=0;rng=np.random.default_rng(1)
                for nm,sl_ in (('d',slice(0,9)),('e',slice(9,nd)),('a',slice(nd,nd+na)),('t',slice(NZ-1,NZ))):
                    v_=np.zeros(NZ);v_[sl_]=rng.normal(size=len(v_[sl_]))*1e-5;F_=lambda c:f(z+c*v_[:-1],t+c*v_[-1],mu);print(nm,'g %.5e %.5e H %.5e %.5e'%(g@v_,(F_(1)-F_(-1))/2,v_@Hs@v_,F_(1)+F_(-1)-2*F_(0)))
            dz=np.linalg.solve(-Hs+1e-12*np.eye(NZ),g);dec=g@dz;h=1.;f0=f(z,t,mu)
            while h>1e-6:
                fn=f(z+h*dz[:-1],t+h*dz[-1],mu)
                if fn is not None and fn>=f0+.1*h*dec: break
                h*=.4
            while dec>mu:
                f2_=f(z+.6*h*dz[:-1],t+.6*h*dz[-1],mu)
                if f2_ is None or f2_<=fn: break
                h*=.6;fn=f2_
            z=z+h*dz[:-1];t=t+h*dz[-1]
            if DBG[0]==0 and show and it in(5,20): 0 and print('    dbg',it,'t',t,'g',(g/mu).round(2),'dz/z',(dz[:-1]/z).round(3),dz[-1],'eigH/mu',np.linalg.eigvalsh(-Hs/mu)[:4])
            if dec<mu*.5: break
        if show: print('  mu %.0e t %.5f it %d dec/mu %.1e h %.1e'%(mu,t,it,dec/mu,h),z.round(3)[[0,3,8]],z[nd:].round(3),flush=True)
    hi_=t+.1;lo_=t
    for _ in range(14):
        m_=(lo_+hi_)/2
        if fac(z,m_) is None: hi_=m_
        else: lo_=m_
    return lo_,z,(ls,fld)
if __name__=='__main__':
    from ldq import loadq;q=loadq("gwo_a.pkl")
    for i in [int(a) for a in sys.argv[1].split(',')]:
        t0=time.time();r_=solve(i,q['x'],show='v' in sys.argv);print('y %.3f t_max %+.5f'%(YS[i],r_[0]),'%.0fs'%(time.time()-t0),flush=True)
