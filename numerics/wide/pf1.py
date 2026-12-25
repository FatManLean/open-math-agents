"""Non-commutative Perron-Frobenius route: valence pairs PP_v exact, M: v->R, Y: R->R (R = everything except 3s,3p).
G2 = T(R K_Q R),  T=(C_L+C_R-V)^-1 on RR.  coupling energy <= 4 tr M Q^-1 M^t K_G2.  Everything is then one-body."""
import sys,json,time,numpy as np
from gen_atom4 import *
def load(fn,lm,nb,n=9):
    d=json.load(open(fn));x=np.array(d['x']);A=make('Cl',n,lm,nb);Ct=Cert(A,None)
    for P in Ct.P.values():
        def f(C0,K,EX,P=P): W=P.W.copy();W[np.ix_(P.pp,P.qq)]=0;W[np.ix_(P.qq,P.pp)]=0;P.V=W
        P.setV=f
    th=x[8] if len(x)==9 else 0.;o,z=Ct.ev(x[:8],th=th);return A,Ct,Ct.C,o
def Kop(A,Gs):
    """exchange operator of a spherical operator G=(G_l) (orthonormal radial bases): K_l = sum_{l',k} (2l'+1) c3(l,k,l') (G_l'(r,r') g_k(r,r'))"""
    lm=A.lmax;Gr=[A.bas[l]@Gs[l]@A.bas[l].T for l in range(lm+1)];out=[]
    for l in range(lm+1):
        K=0
        for m in range(lm+1):
            for k in range(abs(l-m),l+m+1,2): K=K+(2*m+1)*c3(l,k,m)*Gr[m]*A.G[k]
        out.append(A.bas[l].T@K@A.bas[l])
    return out
def solveT(A,P0,C,src,rmask):
    """solve (C_L+C_R-V)G=src on RR, L=0 sector, G=(G_l): two-particle vector in (l l)0 channels: v_l = sqrt(2l+1) G_l (sign (-1)^l)"""
    lm=A.lmax;n=len(P0.W);H=P0.one(C)-P0.W;keep=np.zeros(n,bool);b=np.zeros(n);sg=[]
    for i,(a,c) in enumerate(P0.ch):
        r=rmask[a];keep[P0.off[i]:P0.off[i+1]]=(r[:,None]&r[None]).ravel();b[P0.off[i]:P0.off[i+1]]=(-1)**a*np.sqrt(2*a+1)*src[a].ravel()
    y=np.zeros(n);y[keep]=np.linalg.solve(H[np.ix_(keep,keep)],b[keep]);e=np.linalg.eigvalsh(H[np.ix_(keep,keep)])[0]
    return [ (-1)**a/np.sqrt(2*a+1)*y[P0.off[i]:P0.off[i+1]].reshape(len(C[a]),-1) for i,(a,c) in enumerate(P0.ch)],e
if __name__=='__main__':
    lm,nb=int(sys.argv[1]),int(sys.argv[2])
    for fn in sys.argv[3:]:
        A,Ct,C,o=load(fn,lm,nb);print(fn,json.dumps(o['eig']),o['cost']);no=A.no
        rm=[np.ones(len(c),bool) for c in C];rm[0][no[0]-1]=0;rm[1][no[1]-1]=0;js,jp=no[0]-1,no[1]-1
        # check: V acts on L=0 operator G as exchange: compare
        P0=Ct.P['0'];rng=np.random.default_rng(0);Gt=[(lambda q:q@q.T)(rng.normal(size=(len(c),2))) for c in C];Kt=Kop(A,Gt);v=np.concatenate([(-1)**l*np.sqrt(2*l+1)*Gt[l].ravel() for l in range(lm+1)]);w=P0.W@v
        print('check V.G=K_G',max(abs((-1)**l/np.sqrt(2*l+1)*w[P0.off[l]:P0.off[l+1]]-Kt[l].ravel()).max() for l in range(lm+1)))
        # exact Schur complement for M in each sector, all with PP_v removed
        for k,P in Ct.P.items():
            n=len(P.W);vv=np.zeros(n,bool);rr=np.zeros(n,bool)
            for i,(a,c) in enumerate(P.ch):
                ra,rc=rm[a],rm[c];s=slice(P.off[i],P.off[i+1]);vv[s]=((~ra)[:,None]&(~rc)[None]).ravel();rr[s]=(ra[:,None]&rc[None]).ravel()
            m=~(vv|rr);H=P.one(C)-P.W;Hm=H[np.ix_(m,m)];X=H[np.ix_(rr,m)];e1=np.linalg.eigvalsh(Hm)[0];S=Hm-X.T@np.linalg.solve(H[np.ix_(rr,rr)],X);print('  sector',k,'M alone %.4f'%e1,'RR alone %.4f'%np.linalg.eigvalsh(H[np.ix_(rr,rr)])[0],'M after exact elimination of RR %.4f'%np.linalg.eigvalsh(S)[0])
        best=None
        for ratio in (.3,.6,1.,1.6,2.5):   # Q = diag(q_s,q_p), q_p=1
            Q=[np.zeros_like(c) for c in C];Q[0][js,js]=ratio;Q[1][jp,jp]=1.;KQ=Kop(A,Q);G2,e=solveT(A,P0,C,KQ,rm);K2=Kop(A,G2);mg=min(np.linalg.eigvalsh(g)[0] for g in G2)
            r=[];
            for k,P in Ct.P.items():
                n=len(P.W);vv=np.zeros(n,bool);rr=np.zeros(n,bool);add=np.zeros((n,n))
                for i,(a,c) in enumerate(P.ch):
                    ra,rc=rm[a],rm[c];s=slice(P.off[i],P.off[i+1]);vv[s]=((~ra)[:,None]&(~rc)[None]).ravel();rr[s]=(ra[:,None]&rc[None]).ravel()
                    qa=np.where(ra,0,1/(ratio if a==0 else 1.));qc=np.where(rc,0,1/(ratio if c==0 else 1.));add[s,s]=2*(np.kron(np.diag(qa),K2[c])+np.kron(K2[a],np.diag(qc)))
                m=~(vv|rr);H=P.one(C)-P.W-add;r.append(round(float(np.linalg.eigvalsh(H[np.ix_(m,m)])[0]),4))
            print('  q_s/q_p',ratio,'min eig G2 %.1e'%mg,'trace-ish',[round(float(np.trace(g)),3) for g in G2],'M after PF bound',dict(zip(Ct.P,r)),flush=True)
