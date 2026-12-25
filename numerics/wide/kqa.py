"""add the antisymmetric weight on the interaction:  T_y = C_Q - V_y/2 (1 + alpha(|x|) - alpha(|y|)) + tau(x,y)"""
from ns2 import *
class KA(KM2):
    def prep(s):
        """V_y H_i matrices on Q (m=0,1)"""
        F=s.g.F;Q=s.Q;no=s.no;s.VH=[]
        for iy in range(s.n):
            row=[]
            for m in (0,1):
                ls=list(range(m,5));sz=[Q.U[l].shape[0] for l in ls];off=np.cumsum([0]+sz);q=np.concatenate([np.arange(off[j]+no[l],off[j+1]) for j,l in enumerate(ls)]);w0=Q.w;L=[]
                for h in s.k.H:
                    Q.w=w0*h;L.append(Vy(F,s.ys[iy],m)[np.ix_(q,q)])
                Q.w=w0;row.append(np.array(L))
            s.VH.append(row)
    def Kc2(s,tv,al):
        no=s.no;C=s.g.S.Cm;out=np.zeros((s.n,7));sol=[]
        for iy in range(s.n):
            row=[]
            for m in (0,1):
                ls=list(range(m,5));V=s.k.V[iy][m];sz=[len(C[l]) for l in ls];off=np.cumsum([0]+sz);q=np.concatenate([np.arange(off[j]+no[l],off[j+1]) for j,l in enumerate(ls)]);p=np.concatenate([np.arange(off[j],off[j]+no[l]) for j,l in enumerate(ls)]).astype(int);T=sl.block_diag(*[C[l][no[l]:,no[l]:]+np.tensordot(tv[:,iy],s.k.HU[l],1) for l in ls])-.5*(1-al[iy])*V[np.ix_(q,q)]-.5*np.tensordot(al,s.VH[iy][m],1)
                try: cf=sl.cho_factor(T-s.t0*np.eye(len(T)))
                except Exception: return None,None
                S=V[np.ix_(q,p)]-sl.block_diag(*[C[l][no[l]:,:no[l]] for l in ls]);X=sl.cho_solve(cf,S);KK=S.T@X;row.append((X,ls,[len(C[l])-no[l] for l in ls],V[np.ix_(q,q)]))
                if m==0: out[iy,:6]=[KK[0,0],KK[0,1],KK[1,1],KK[0,2],KK[1,2],KK[2,2]]
                else: out[iy,6]=KK[0,0]
            sol.append(row)
        return out,sol
    def full2(s,tv,al,tM=0.):
        Kc,sol=s.Kc2(tv,al)
        if Kc is None: return -2.,{},None,None
        v,o,gK=s.val(Kc,True,tM)
        if gK is None: return v,o,None,None
        G=np.zeros((s.n,s.n));ga=np.zeros(s.n);no=s.no
        for iy in range(s.n):
            for m in (0,1):
                X,ls,sz,VQ=sol[iy][m]
                if m==0: a=gK[:,iy];W=np.array([[a[0],a[1]/2,a[3]/2],[a[1]/2,a[2],a[4]/2],[a[3]/2,a[4]/2,a[5]]])
                else: W=np.array([[gK[6,iy]]])
                off=np.cumsum([0]+sz);R=X@W@X.T
                for j,l in enumerate(ls): f=X[off[j]:off[j+1]].T@s.Q.U[l][no[l]:];G[:,iy]-=s.k.H@((W@f*f).sum(0)*s.Q.w)
                ga+=.5*np.einsum('iab,ab->i',s.VH[iy][m],R);ga[iy]-=.5*np.sum(VQ*R)
        return v,o,G,ga
def optimise2(s,T,al,it=60,t0=.01,tM=.002):
    s.t0=t0;s.src=s.sources();n=s.n;I=np.array([i for i in range(n) for j in range(i)]);J=np.array([j for i in range(n) for j in range(i)])
    def unp(z): X=np.zeros((n,n));X[I,J]=z[:-n];X[J,I]=-z[:-n];return X,z[-n:]
    best=[-9]
    def f(z):
        X,a=unp(z);v,o,G,ga=s.full2(X,a,tM)
        if v>best[0]: best[:]=[v,z.copy(),o]
        if G is None: return 1e3*(1-v),np.zeros(len(z))
        return -v*100,-np.r_[G[I,J]-G[J,I],ga]*100
    z=np.r_[T[I,J],al];
    for q in range(4): minimize(f,z,jac=True,method='L-BFGS-B',options=dict(maxiter=it,maxcor=30));z=best[1]
    return unp(best[1]),best
if __name__=='__main__':
    v=pickle.load(open('ns2_a.pkl','rb'))['bv'];v=v if len(v)==16 else np.r_[v,1.,np.log(2e-4)];s=build(v);s.__class__=KA;s.prep();b=maxmargin(s,10);R=b[1][None,:]-b[1][:,None];rh=1.5*np.exp(-s.ys);T,r=cont2(s,rh[None,:]-rh[:,None],.01,R,60,4);print('tau only',r[0],flush=True)
    (T2,a2),b2=optimise2(s,T,np.zeros(s.n));print('tau+alpha',b2[0],b2[2]);print('alpha',a2.round(3))
