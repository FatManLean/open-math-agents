"""P exact / Q radial field:  -V_y/2 on Q x Q replaced by  -K_y = 1/2 div a grad - [(1-al)/(2|r-y|)+|al'|/4+al^2/(8a)]  (al(y)=1), P-P and P-Q couplings exact.
per y: maximise t (C and tau from a saved solution)"""
from gwo import *
LQ=9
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
    ka=np.unique(np.r_[y*np.array([.05,.2,.4,.6,.8,1.,1.3]),y+np.array([1.,3,8,20])]);A=np.array([np.interp(np.log(r),np.log(ka),np.eye(len(ka))[j]) for j in range(len(ka))]);return np.r_[I,I2],np.r_[H,H2],A,c[:,-1],c2[:,-1]
def solve(i,x,mm=0,show=False,t0=None):
    s,PO,lo,hi=prob(i);r,w,U,G,n,y=s.r,s.w,s.U,s.G,s.n,s.y;ls=list(range(mm,LQ+1));nl=len(ls);tv=x@s.D4;I,H,A,tot,tot2=setf(s);nd=len(I);na=len(A)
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
    # derivative matrices of variables z=(d (nd), a (na)) : diag blocks on Q
    UB=[f.T@U for f in Bq];GB=[f.T@G for f in Bq]
    iv=1/(2*np.maximum(np.abs(r-y),1e-9))
    def fld(z):
        d,a=z[:nd],np.clip(z[nd:]@A,1e-9,None);om=d@I;al=1-om;Wf=om*iv+d@np.abs(H)/4+al*al/(8*a);return al,a,Wf
    def mat(z,t):
        al,a,Wf=fld(z);M=M0-t*np.eye(N)
        for q,l in enumerate(ls):
            o=slice(off[q],off[q+1]);M[o,o]-=.5*(GB[q]*(a*w))@GB[q].T+(UB[q]*((a*l*(l+1)/(2*r*r)+Wf)*w))@UB[q].T
        return M
    z=np.r_[np.full(9,.9/y),np.zeros(7)+1e-3/ y,np.full(na,.6)];c3=(tot[None],tot2[None]);NZ=nd+na+1;mu=1e-2
    def bar(z): 
        d,a=z[:nd],z[nd:];return np.r_[d,a,1-a,1-tot@d[:9],1-tot2@d[9:]]
    z[:9]*=.9/(tot@z[:9]*1.0)*.9;z[9:16]=.1/tot2.sum()
    J=np.zeros((len(bar(z)),nd+na));J[:nd,:nd]=np.eye(nd);J[nd:nd+na,nd:]=np.eye(na);J[nd+na:nd+2*na,nd:]=-np.eye(na);J[-2,:9]=-tot;J[-1,9:nd]=-tot2
    t=np.linalg.eigvalsh(mat(z,0))[0]-.05
    f=lambda z,t,mu:(lambda b:None if b.min()<=0 else (lambda M:(lambda L:None if L is None else t+mu*(2*np.log(np.diag(L)).sum()+np.log(b).sum()))(ch(M)))(mat(z,t)))(bar(z))
    def ch(M):
        try: return np.linalg.cholesky(M)
        except np.linalg.LinAlgError: return None
    # fix lambda order
    for mu in (1e-2,2e-3,4e-4,1e-4,3e-5):
        for it in range(25):
            al,a,Wf=fld(z);M=mat(z,t);Mi=np.linalg.inv(M);b=bar(z);g=np.zeros(NZ);Hs=np.zeros((NZ,NZ));X=[]
            Dg=[]
            for j in range(nd+na):
                if j<nd: dW=I[j]*iv+np.abs(H[j])/4-al*I[j]/(4*a);da=0*r
                else: da=A[j-nd];dW=-al*al/(8*a*a)*da
                D=np.zeros((N,N))
                for q,l in enumerate(ls): o=slice(off[q],off[q+1]);D[o,o]=-(UB[q]*((da*l*(l+1)/(2*r*r)+dW)*w))@UB[q].T-(.5*(GB[q]*(da*w))@GB[q].T if j>=nd else 0)
                Dg.append(D)
            Dg.append(-np.eye(N));Y=[Mi@D for D in Dg]
            for j in range(NZ):
                g[j]=mu*np.trace(Y[j])
                for j2 in range(j,NZ): Hs[j,j2]=Hs[j2,j]=-mu*np.einsum('ij,ji->',Y[j],Y[j2])
            # second derivative of -Wf : -(dal)^2/(4a)+..., concave
            rho=sum(np.einsum('ir,ij,jr->r',UB[q],Mi[off[q]:off[q+1],off[q]:off[q+1]],UB[q],optimize=True) for q in range(nl))*w*mu
            dA=np.r_[-I,np.zeros((na,len(r)))];da_=np.r_[np.zeros((nd,len(r))),A];e=(dA/np.sqrt(a)-al*da_/a**1.5);Hs[:-1,:-1]-=(e*rho/4)@e.T
            g[-1]+=1;g[:-1]+=mu*J.T@(1/b);Hs[:-1,:-1]-=mu*(J.T/b**2)@J
            dz=np.linalg.solve(-Hs+1e-12*np.eye(NZ),g);dec=g@dz;h=1.;f0=f(z,t,mu)
            while h>1e-6:
                fn=f(z+h*dz[:-1],t+h*dz[-1],mu)
                if fn is not None and fn>=f0+.1*h*dec: break
                h*=.4
            z=z+h*dz[:-1];t=t+h*dz[-1]
            if dec<mu*.5: break
        if show: print('  mu %.0e t %.5f lam_min %.5f it %d'%(mu,t,np.linalg.eigvalsh(mat(z,0))[0],it),flush=True)
        if N*mu<2e-3: break
    return np.linalg.eigvalsh(mat(z,0))[0],z,mat
if __name__=='__main__':
    from ldq import loadq;q=loadq("gwo_a.pkl")
    for i in [int(a) for a in sys.argv[1].split(',')]:
        t0=time.time();r_=solve(i,q['x']);print('y %.3f t_max %+.5f'%(YS[i],r_[0]),'%.0fs'%(time.time()-t0),flush=True)
