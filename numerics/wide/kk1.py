"""SEPARABLE bound V <= K_x + K_y, K = 1/2 p ar p + as l(l+1)/2r^2 + W(r); maximise t with C-K>=t on Q.  LP cutting planes; two-body check in a spline basis, L=0 symmetric"""
from sc2 import *
from scipy.interpolate import BSpline
import scipy.sparse as sp,sys
class TB:
    def __init__(s,kn,nb_edges,lmax,deg=3):
        ed=np.r_[0,nb_edges];t=np.r_[[0]*deg,ed,[ed[-1]]*deg];n=len(t)-deg-1;x,w=np.polynomial.legendre.leggauss(6);r=np.concatenate([(p+q)/2+(q-p)/2*x for p,q in zip(ed[:-1],ed[1:])]);wr=np.concatenate([(q-p)/2*w for p,q in zip(ed[:-1],ed[1:])]);B=[];D=[]
        for i in range(1,n-1): b=BSpline(t,np.eye(n)[i],deg);B.append(b(r));D.append(b.derivative()(r))
        B=np.array(B);D=np.array(D);G=D-B/r;S=(B*wr)@B.T;e,u=np.linalg.eigh(S);X=(u/np.sqrt(e)).T;s.U=X@B;s.G=X@G;s.r=r;s.w=wr;s.n=len(s.U);s.lm=lmax;n=s.n
        s.I,s.J=np.triu_indices(n);m=len(s.I);s.m=m;s.H=np.array([np.interp(r,kn,np.eye(len(kn))[i]) for i in range(len(kn))]);nr=len(r);lo=np.minimum(r[:,None],r[None]);hi=np.maximum(r[:,None],r[None])
        # V_k radial two-body matrices in symmetric product basis
        nm=np.where(s.I==s.J,1/np.sqrt(2),1.);UU=(s.U[:,None,:]*s.U[None,:,:]*s.w).reshape(n*n,nr);UU0=(s.U[:,None,:]*s.U[None,:,:]).reshape(n*n,nr);s.V=[]
        # <ij|k|i'j'> sym: (R_{ii',jj'}+R_{ij',ji'})*nm*nm'
        for k in range(2*lmax+1):
            KK=lo**k/hi**(k+1)*(wr[None]*wr[:,None]);KK=KK+(s.corr(ed,x,k,r,wr)*wr[:,None]-0);KK=.5*(KK+KK.T);R=(UU0@KK)@UU0.T
            R=R.reshape(n,n,n,n);A=R[s.I[:,None],s.I[None],s.J[:,None],s.J[None]]+R[s.I[:,None],s.J[None],s.J[:,None],s.I[None]];s.V.append((A*np.outer(nm,nm)).astype(np.float64))
        s.nm=nm
        # angular: L=0 states |ll;0>, <l|P_k|l'> = (-1)^.. sqrt((2l+1)(2l'+1)) (l k l';000)^2 ; sign absorbed
        from sympy.physics.wigner import wigner_3j as w3
        N=m*(lmax+1);s.VV=np.zeros((N,N))
        for l in range(lmax+1):
            for l2 in range(lmax+1):
                for k in range(abs(l-l2),l+l2+1,2):
                    s.VV[l*m:(l+1)*m,l2*m:(l2+1)*m]+=float(w3(l,k,l2,0,0,0)**2)*np.sqrt((2*l+1)*(2*l2+1))*s.V[k]
        del s.V
    def corr(s,ed,x,k,r,wr):
        """correction inside each element: exact split integration minus naive"""
        q=len(x);C=np.zeros((len(r),)*2);xg,wg=np.polynomial.legendre.leggauss(12);Vx=np.polynomial.legendre.legvander(x,q-1);iV=np.linalg.inv(Vx)
        for e in range(len(ed)-1):
            a,b=ed[e],ed[e+1];j=np.arange(q)+e*q
            for i in j:
                ri=r[i];row=np.zeros(q)
                for p,o in ((a,ri),(ri,b)):
                    t=(p+o)/2+(o-p)/2*xg;wt=(o-p)/2*wg;g=np.minimum(t,ri)**k/np.maximum(t,ri)**(k+1);row+=(wt*g)@(np.polynomial.legendre.legvander((2*t-a-b)/(b-a),q-1)@iV)
                C[i,j]=row-wr[j]*np.minimum(r[j],ri)**k/np.maximum(r[j],ri)**(k+1)
        return C
    def one(s,l,A,B,W):
        ar,as_,w=A@s.H,B@s.H,W@s.H;return .5*(s.G*(ar*s.w))@s.G.T+(s.U*((w+as_*l*(l+1)/(2*s.r**2))*s.w))@s.U.T
    def sym(s,K):
        n=s.n;d=np.eye(n);I,J=s.I,s.J;A=(K[I[:,None],I[None]]*d[J[:,None],J[None]]+d[I[:,None],I[None]]*K[J[:,None],J[None]]+K[I[:,None],J[None]]*d[J[:,None],I[None]]+d[I[:,None],J[None]]*K[J[:,None],I[None]]);return A*np.outer(s.nm,s.nm)
    def low(s,A,B,W,ne=4):
        H=-s.VV.copy();m=s.m
        for l in range(s.lm+1): H[l*m:(l+1)*m,l*m:(l+1)*m]+=s.sym(s.one(l,A,B,W))
        e,v=sl.eigh(H,subset_by_index=[0,ne-1]);return e,v
    def grad(s,v):
        """gradients of <v,(K+K)v> wrt (A,B,W)"""
        m=s.m;n=s.n;gA=0;gB=0;gW=0
        for l in range(s.lm+1):
            c=np.zeros((n,n));c[s.I,s.J]+=v[l*m:(l+1)*m]*s.nm;c[s.J,s.I]+=v[l*m:(l+1)*m]*s.nm   # psi=sum c_ij u_i u_j /..., norm sum c^2/2*... 
            rho=c@c.T;d0=np.einsum('ir,ij,jr->r',s.U,rho,s.U)*s.w;d1=np.einsum('ir,ij,jr->r',s.G,rho,s.G)*s.w;gA=gA+.5*s.H@d1;gB=gB+s.H@(d0*l*(l+1)/(2*s.r**2));gW=gW+s.H@d0
        return np.r_[gA,gB,gW]
if __name__=='__main__':
    kn=np.array([.02,.06,.12,.2,.32,.5,.75,1.05,1.45,1.95,2.6,3.5,4.7,6.3,8.5,11.5,16.,24.]);nk=len(kn);t0=time.time();tb=TB(kn,np.array([.06,.15,.3,.55,.9,1.35,1.9,2.6,3.5,4.6,6.,8.,11.,15.,21.,30.]),int(sys.argv[1]));print('dims',tb.n,tb.m*(tb.lm+1),'%.0fs'%(time.time()-t0),flush=True)
    b=YB(S.f,3.,lm=3,n=5,split=1);r=b.Q.r;w=b.Q.w;H=np.array([np.interp(r,kn,np.eye(nk)[i]) for i in range(nk)])
    def oneb(z):
        A,B,W=z[:nk],z[nk:2*nk],z[2*nk:];out=[]
        for l in range(4):
            ll=l*(l+1)/(2*r*r);M=b.g.S.Cm[l]-.5*(b.Q.G[l]*((A@H)*w))@b.Q.G[l].T-(b.Q.U[l]*(((W@H)+(B@H)*ll)*w))@b.Q.U[l].T;e,u=np.linalg.eigh(M)
            for j in range(3): fu=(u[:,j]@b.Q.U[l])**2*w;gu=(u[:,j]@b.Q.G[l])**2*w;out.append((e[j],np.r_[-.5*H@gu,-H@(ll*fu),-H@fu]))
        return out
    # check of gradient
    z=np.r_[np.clip(.3*kn,.02,.9),np.clip(.4*kn,.02,.95),.5/kn+.08];e,v=tb.low(z[:nk],z[nk:2*nk],z[2*nk:]);g=tb.grad(v[:,0]);dz=np.random.default_rng(0).normal(size=3*nk)*1e-4*z;print('grad check',g@dz,(tb.low(*np.split(z+dz,3))[0][0]-tb.low(*np.split(z-dz,3))[0][0])/2,'e',e[:2],'%.1fs'%(time.time()-t0),flush=True)
    rows=[];rhs=[];best=(-9,None);tr=.5;zb=z.copy();lo=np.r_[np.full(2*nk,1e-3),np.full(nk,-5.)];hi=np.r_[np.ones(2*nk),np.full(nk,60.)];scale=np.r_[np.ones(2*nk)*.3,.3/kn+.05];it=0
    while time.time()-t0<float(sys.argv[2]):
        # feasible shift: W += -e/2 makes two-body >=0
        e,v=tb.low(*np.split(z,3));o=oneb(z);t1=min(q[0] for q in o);t=t1+min(e[0],0)/2 if e[0]<0 else t1+e[0]/2;it+=1
        if t>best[0]: best=(t,z.copy(),e[0]);zb=z.copy();zb[2*nk:]-=e[0]/2;tr=min(tr*1.4,2.)
        else: tr=max(tr*.75,.01)
        for ee,g in o:
            if ee<t1+.3: rows.append(np.r_[g,-1.]);rhs.append(ee-g@z)          # ee + g(z'-z) >= t
        for j in range(4):
            if e[j]<e[0]+.3: g=tb.grad(v[:,j]);rows.append(np.r_[g,0.]);rhs.append(e[j]-g@z)
        G=np.array(rows);h=np.array(rhs);l_=np.maximum(lo,zb-tr*scale);h_=np.minimum(hi,zb+tr*scale);res=linprog(np.r_[np.zeros(3*nk),-1.],A_ub=-G,b_ub=h,bounds=[*zip(l_,h_),(None,None)],method='highs')
        if res.x is None: tr*=2;continue
        z=res.x[:-1]
        if it%10==0: print('it',it,'best %.4f'%best[0],'lp %.4f'%res.x[-1],'tr %.2f'%tr,'%.0fs'%(time.time()-t0),flush=True)
        if res.x[-1]-best[0]<2e-4 and tr>.3: break
    print('BEST',best[0]);z=best[1];np.set_printoptions(precision=3,suppress=True,linewidth=200);print('ar',z[:nk]);print('as',z[nk:2*nk]);print('W*r',z[2*nk:]*kn);pickle.dump((kn,best),open('kk1_%s.pkl'%sys.argv[1],'wb'))
