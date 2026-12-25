"""N3: dual bound for the sources.  For every sector: H = C+C-(1+eps)V on no-PP functions + (penalty om on PP, so PP is just excluded: r tested only against no-PP functions).
Sources: V*A (A in PP) and the linear terms.  g in span of products of B' functions.  cost(g) = <g,H g> + <r, W^-1 r>, r = l - H g, with W^-1 <= s/eps.
Everything evaluated on the radial grid (functions times grid), products of (b, Cb)."""
import sys,pickle,time
from frb import *
from frt import cfg,ge
if len(sys.argv)>7: pass
def s_kernel(r,k):
    lo=np.minimum.outer(r,r);hi=np.maximum.outer(r,r);return lo**(k+2)/hi**(k+1)/(2*k+3)-(lo**k/hi**(k-1)/(2*k-1))
if __name__=='__main__':
    name='F';lm=int(sys.argv[1]);nbB=eval(sys.argv[2]);rg=eval(sys.argv[3]);eps=float(sys.argv[4]);tt=float(sys.argv[5]);dm=float(sys.argv[6]);tau=float(sys.argv[7])
    v=pickle.load(open('e0_F_v0.pkl','rb'))['bv'][:14].copy();v[6]+=dm;ext=(.12,60,8)
    s=FRB(name,lm,8,cfg(name,lm,nbB,rg,ext),v);S=s.S;A=s.A;no=[A.no[l] for l in range(lm+1)];S.prep(getx(name,v));C=S.Cm;nB=[no[l]+s.nB[l] for l in range(lm+1)];T1=s.Q.K(np.ones(len(s.Q.r)),-1/8);T1=[k*np.outer(np.arange(len(k))>=no[l],np.arange(len(k))>=no[l]) for l,k in enumerate(T1)];print('B',s.nB,'R',[b.shape[1]-n for b,n in zip(A.bas,no)])
    r_=A.r
    # C b on the grid via the big reference basis (completeness of R for C b is approximate); overlap metric: grid functions orthonormal
    Cb=[A.bas[l]@C[l] for l in range(lm+1)];ks=[s_kernel(r_,k) for k in range(2*lm+1)]
    for k,P in S.Ct.P.items():
        t0=time.time();W=S.W0[k];pp=P.pp;qq=P.qq;Hf=P.one(C)-(1+eps)*W;bb=s.sec[k];npq=~pp;R=np.where(npq)[0];Gm=np.where(bb&npq)[0]
        W0_=W-P.one(C);W0_[qq]=0;src=[W0_[:,j] for j in np.where(pp)[0]]
        L=np.array(src).T;x=np.zeros_like(L)
        Hr=Hf[np.ix_(R,R)];ex=L[R].T@np.linalg.solve(Hr,L[R])         # exact (in R x R)
        gB=Hf[np.ix_(Gm,Gm)];gal=L[Gm].T@np.linalg.solve(gB,L[Gm])      # Galerkin in B x B (gives a value from below)
        # s-kernel matrix in R x R basis
        N=len(W);off=P.off;Sm=np.zeros((N,N));b=A.bas
        for i,(a,c) in enumerate(P.ch):
            for j,(d,e) in enumerate(P.ch):
                if j<i: continue
                bl=0
                for kk in range(2*lm+1):
                    g=ang(a,c,d,e,P.L,kk)
                    if g==0: continue
                    f1=np.einsum('ra,rc->acr',b[a],b[d]).reshape(-1,A.N);f2=np.einsum('rb,rd->bdr',b[c],b[e]).reshape(-1,A.N);bl=bl+g*(2*kk+1)*0+g*(f1@(ks[kk]*KN)@f2.T).reshape(b[a].shape[1],b[d].shape[1],b[c].shape[1],b[e].shape[1]).transpose(0,2,1,3).reshape(P.dim[i],P.dim[j]) if False else bl+g*(f1@ks[kk]@f2.T).reshape(b[a].shape[1],b[d].shape[1],b[c].shape[1],b[e].shape[1]).transpose(0,2,1,3).reshape(P.dim[i],P.dim[j])
                if np.isscalar(bl): continue
                Sm[off[i]:off[i+1],off[j]:off[j+1]]=bl;Sm[off[j]:off[j+1],off[i]:off[i+1]]=bl.T
        # check: <V> normalisation: G[k] is the kernel r<^k/r>^(k+1); same angular factors
        Srr=Sm[np.ix_(R,R)];HG=Hf[np.ix_(R,Gm)]
        # H = H0 + WW with the reserve WW = eps V + 2t + tau T_Q ; dual: <g,H0 g> + <r,WW^-1 r>, r = l - H0 g
        WW=eps*W+2*tt*np.eye(len(W))+tau*P.one(T1);Hx=P.one(C)-W;H0=Hx-WW;LR=L[R];ex=LR.T@np.linalg.solve(Hx[np.ix_(R,R)],LR)
        gB=H0[np.ix_(Gm,Gm)];HG=H0[np.ix_(R,Gm)];low0=float(sl.eigh(H0[np.ix_(R,R)],eigvals_only=True,subset_by_index=[0,0])[0])
        Wh=np.linalg.inv(WW[np.ix_(R,R)]);M3=gB+HG.T@Wh@HG;rh3=HG.T@Wh@LR;d3=LR.T@Wh@LR-rh3.T@np.linalg.solve(M3,rh3)
        QP=(P.one(C)-W)[np.ix_(pp,pp)];ds=1/np.sqrt(np.diag(P.one(C))[pp]);sc=lambda m:round(float(np.linalg.eigvalsh((QP-m)*np.outer(ds,ds))[0]),4);em=lambda m:round(float(np.linalg.eigvalsh(QP-m)[0]),4)
        print(k,'lowest eig of PP form - cost: none %.4f exact %.4f dual %.4f | excess max %.4f | H0 lowest %.4f (must be >=0)'%(em(0*ex),em(ex),em(d3),np.linalg.eigvalsh(d3-ex)[-1],low0),flush=True)
