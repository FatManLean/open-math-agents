"""brute-force check of the certificate in a small basis: h1, h2 for C_v ; min over delta of the h3 functional ; bound from ds.py in the SAME basis"""
import ns4
from ns4 import *
from sympy.physics.wigner import real_gaunt
def small(v,nb,t0,k2,x):
    """KM2/DS objects with the Q basis nb only (no extension functions)"""
    gen_atom4.ETA=np.array([v[12],0,0,v[13],0,0]);w=np.zeros(14);w[:6]=v[:6];w[6]=v[6];w[7]=v[15];w[9:14]=v[7:12];NF2.fac=v[14]
    s=KM2(None,v=w,nb=nb,rg=(.35,6),ext=(.12,60,0) if False else (1e3,1e4,1));return s
if __name__=='__main__':
    st=pickle.load(open(sys.argv[1],'rb'));v,T=st['v'],st['T'];t0=.01;k2,x=.05,.2
    nb=eval(sys.argv[2]);s=small(v,nb,t0,k2,x);g=s.g;S=g.S;A=g.A;S.gap0=A.EP-A.eps+99.4592;ns4.gain.__defaults__=(k2,x);g.dl=ns4.gain(A);s.src=s.sources();s.t0=t0;d=DS(s,28);C=S.Cm;print('basis',[c.shape[0] for c in C])
    LM=2
    # ---------- spatial orbitals
    orb=[(l,m,i) for l in range(LM+1) for m in range(-l,l+1) for i in range(C[l].shape[0])];N=len(orb);idx={o:i for i,o in enumerate(orb)};no=s.no
    def one(M): 
        X=np.zeros((N,N))
        for a,(l,m,i) in enumerate(orb):
            for b,(l2,m2,j) in enumerate(orb):
                if (l,m)==(l2,m2): X[a,b]=M[l][i,j]
        return X
    gau=lru_cache(None)(lambda l1,m1,l2,m2,l3,m3:float(real_gaunt(l1,l2,l3,m1,m2,m3)))
    B=[A.bas[l] for l in range(LM+1)]
    # pair densities rho_{ab}^{kq}(r) ; (ab|cd) = sum_kq 4pi/(2k+1) R^k(ab,cd) G G
    ERI=np.zeros((N,N,N,N))
    for k in range(2*LM+1):
        for q in range(-k,k+1):
            D=np.zeros((N,N,A.N));hit=False
            for a,(l,m,i) in enumerate(orb):
                for b,(l2,m2,j) in enumerate(orb):
                    if b<a or k<abs(l-l2) or k>l+l2 or (k+l+l2)%2: continue
                    c=gau(l,m,l2,m2,k,q)
                    if c: D[a,b]=c*B[l][:,i]*B[l2][:,j];D[b,a]=D[a,b];hit=True
            if hit: X=D.reshape(N*N,-1);ERI+=(4*np.pi/(2*k+1)*(X@A.G[k])@X.T).reshape(N,N,N,N)
    P=np.array([i<no[l] for l,m,i in orb]);val=[idx[1,m,0] for m in (-1,0,1)]   # real order y,z,x
    JP=2*np.einsum('abcc->ab',ERI[:,:,P][:,:,:,P]);KP=np.einsum('accb->ab',ERI[:,P][:,:,P])
    Fb=one(S.Fb);Vb=one(S.Vb);hbare=Fb-JP+KP;print('Fock consistency: h block (1s) %.4f'%hbare[0,0])
    kap0=None
    def spinor(cx):   # cx: 3x2 complex coefficients (y,z,x) x (up,down)
        w=np.zeros((2*N,),complex)
        for a,o in enumerate(val): w[o]=cx[a,0];w[N+o]=cx[a,1]
        return w/np.linalg.norm(w)
    I2=np.eye(2);F2=np.kron(I2,Fb-Vb);P2=np.r_[P,P]
    for nm,cx in (('p_z up',np.array([[0,0],[1,0],[0,0]],complex)),('p_+ up',np.array([[1j,0],[0,0],[1,0]],complex)),('mixed',np.array([[0,0],[1,0],[0,.6]],complex))):
        w=spinor(cx);rho=np.outer(w,w.conj());rt=rho.reshape(2,N,2,N);dens=rt[0,:,0]+rt[1,:,1]
        Jv=np.kron(I2,np.einsum('abcd,dc->ab',ERI,dens));Kv=np.einsum('adcb,sdtc->satb',ERI,rt).reshape(2*N,2*N);O=F2-Jv+Kv
        mu=S.x[6];F20=A.F2;F00=A.F0;al=F00-.2*F20
        Cinv=np.kron(I2,one(C));Cv=Cinv.astype(complex).copy()
        # on core lowered by dv ; on 2p : + (J_v-K_v) - al + (al + x F2)|v><v|
        dv=g.dl[2];core=np.array([l==0 and i<2 for l,m,i in orb]);core2=np.r_[core,core];Cv-=np.diag(dv*core2);v2=np.r_[np.isin(np.arange(N),val)]*1.;v22=np.r_[v2,v2].astype(bool)
        Dl=(Jv-Kv)-al*np.eye(2*N)+(al+x*F20)*rho;Cv[np.ix_(v22,v22)]+=Dl[np.ix_(v22,v22)]
        # true nonspherical potential on Q for M ; for Y the spherical bound : use C with nonspherical part
        U=np.kron(I2,one(S.Ub));Q2=~P2;Cq=Cv.copy();Cq[np.ix_(Q2,Q2)]+=(U-Jv)[np.ix_(Q2,Q2)];Cv=Cq
        G=np.diag(P2*1.).astype(complex)-rho
        # h1: r = alpha v + q
        R=np.c_[w,np.eye(2*N)[:,Q2]];Kvq=Kv.copy();kap=max(np.real(w.conj()@(Cv-O)@w)-mu,0)
        QQ=np.diag(Q2*1.);H1=R.conj().T@(O+mu*np.eye(2*N)-Cv-QQ@Kv@QQ)@R;H1[0,0]+=kap;e1=np.linalg.eigvalsh(H1)[0]
        Lg=np.linalg.svd(G)[0][:,:int(P.sum()*2-1)];H2=Lg.conj().T@(-O-mu*np.eye(2*N)-kap*np.diag(core2*1.)-Cv)@Lg;e2=np.linalg.eigvalsh(H2)[0];print(nm,'h1 min %.5f  h2 min %.5f  kappa %.4f'%(e1,e2,kap),flush=True)
        # ---------- minimise the functional; real case: spin blocks separate, delta real symmetric
        src=G@O@(np.eye(2*N)-G)       # linear term 2 Re Tr(src delta)
        n=2*N if nm=='mixed' else N;blocks=[(0,n)] if nm=='mixed' else [(0,N),(N,2*N)];tot=0;emin=9
        for a0,a1 in blocks:
            c=Cv[a0:a1,a0:a1];sr=src[a0:a1,a0:a1];pb=P2[a0:a1];nn=a1-a0;e4=ERI if nn==N else None
            # hermitian delta = sum x_ab E_ab ; basis: (E_ab+E_ba)/sqrt2, i(E_ab-E_ba)/sqrt2
            prs=[(a,b) for a in range(nn) for b in range(a,nn)];ia=np.array([p[0] for p in prs]);ib=np.array([p[1] for p in prs]);cplx=nm!='p_z up';nsym=len(prs);anti=[k for k in range(nsym) if ia[k]!=ib[k]] if cplx else []
            def mk_basis(cols):
                X=np.zeros((len(cols),nn,nn),complex)
                for t,(k,ty) in enumerate(cols):
                    a,b=prs[k]
                    if ty==0: X[t,a,b]+=1/np.sqrt(2) if a!=b else 1;X[t,b,a]=X[t,a,b]
                    else: X[t,a,b]=1j/np.sqrt(2);X[t,b,a]=-1j/np.sqrt(2)
                return X
            cols=[(k,0) for k in range(nsym)]+[(k,1) for k in anti]
            if len(cols)>7500: print('too big',len(cols));continue
            X=mk_basis(cols);M=len(cols);XC=np.einsum('ab,tbc->tac',c,X);Q=np.real(np.einsum('tab,uba->tu',XC,X,optimize=True));Q=(Q+Q.T)/2
            if nn==N: W=np.einsum('abcd,tbd->tac',ERI,X,optimize=True)
            else:
                X4=X.reshape(M,2,N,2,N);W=np.einsum('abcd,tsbud->tsauc',ERI,X4,optimize=True).reshape(M,nn,nn)
            # X(delta,delta') = sum delta_ab* (ac|bd) delta'_cd
            XX=np.real(np.einsum('tac,uac->tu',X.conj(),W,optimize=True));q=~pb;Xp=X*pb[None,:,None]*pb[None,None,:];Xq=X*q[None,:,None]*q[None,None,:];Wq=(np.einsum('abcd,tbd->tac',ERI,Xq,optimize=True) if nn==N else np.einsum('abcd,tsbud->tsauc',ERI,Xq.reshape(M,2,N,2,N),optimize=True).reshape(M,nn,nn));Xpq=np.real(np.einsum('tac,uac->tu',Xp.conj(),Wq,optimize=True))
            H=Q-.5*XX+.5*(Xpq+Xpq.T);lin=2*np.real(np.einsum('ab,tba->t',sr,X));e,u=np.linalg.eigh(H);emin=min(emin,e[0]);z=np.linalg.solve(H,lin);tot+=.25*lin@z
        print('   quadratic form min eig %.4f ; exact minimum of the functional = -%.5f'%(emin,tot),flush=True)
    val_,o,_=d.solve(T,(v[16],v[17]),t0,.0);T2,r=opt(d,T,(v[16],v[17]),40,t0,.0,2);print('ds.py bound in the same basis: cost %.5f (raw %.5f)'%(S.gap0-S.Dc-r[2]['raw'],r[2]['raw']),r[2]['low'],r[2]['q'])
