"""simplified E-scheme: no virtual shells, all of Y eliminated, weight only on the partner of p:  1/(Lam_a+Lam_b) <= 1/(lmin+Lam_b).
Then K(M) = sum_ij int m_i* N_ij(x) m_j with a LOCAL matrix potential N."""
import sys
from scal2 import *
class RS(S2):
    def __init__(s,lm,nb,name):
        super().__init__(lm,nb,name);A=s.A;no=A.no;s.W0={k:P.W.copy() for k,P in s.Ct.P.items()};P=s.Ct.P['0'];Sy=[];n=len(P.W);s.name=name
        for i,(a,c) in enumerate(P.ch):
            m=A.bas[a].shape[1]
            for p in range(no[a],m):
                for q in range(p,m): v=np.zeros(n);v[P.off[i]+p*m+q]+=1;v[P.off[i]+q*m+p]+=1;Sy.append(v/np.linalg.norm(v))
        s.SyQ=np.array(Sy).T;s.mode='red'
    def ev(s,v,full=False):
        A=s.A;no=A.no;lm=A.lmax;b=A.bas;x=np.r_[v[:14],0.];x[7]=np.exp(x[7]);x[8]=abs(x[8]) if s.name=='Cl' else 0.;s.prep(x);C=s.Cm;th=x[8];U=[]
        for l in range(lm+1):
            n=len(C[l]);u=np.eye(n);q=slice(no[l],n);u[q,q]=np.linalg.eigh(C[l][q,q])[1];U.append(u)
        rot=lambda X:[U[l].T@X[l]@U[l] for l in range(lm+1)];C=rot(C);Fb=rot(s.Fb);Vb=rot(s.Vb);out={};costs={};Ct=s.Ct;iv=s.jp;m0=U[1][no[1]:,no[1]:].T@s.m0;bb=[b[l]@U[l] for l in range(lm+1)];W={}
        f=1/(1+np.exp(-v[14]));Lam=[]
        for l in range(lm+1): d=np.diag(C[l]).copy();L=f*d+v[15]+v[16]*np.exp(-l*.5)*np.exp(-d);L[:no[l]]=0;Lam.append(L)
        P0=s.P0
        for k,P in Ct.P.items():
            T=np.zeros_like(s.W0[k])
            for i,(a,c) in enumerate(P.ch): o=slice(P.off[i],P.off[i+1]);T[o,o]=np.kron(U[a],U[c])
            W[k]=T.T@s.W0[k]@T
        Sy=s.SyQ;pf=float(np.linalg.eigvalsh(Sy.T@(P0.one([c-np.diag(L) for c,L in zip(C,Lam)])-W['0'])@Sy)[0]);sh=min(pf,0)/2;lmin=min(L[no[l]:].min() for l,L in enumerate(Lam))+sh
        if lmin<=.004: return -3+lmin,dict(pf=pf,lmin=lmin)
        for k,P in Ct.P.items():
            pp,qq=P.pp,P.qq;m=~(pp|qq);ii=pp|m;L1=np.zeros(len(pp));L2=np.zeros(len(pp));n1=np.zeros(len(pp),bool)
            for i,(a,c) in enumerate(P.ch):
                na,nc=b[a].shape[1],b[c].shape[1];o=slice(P.off[i],P.off[i+1]);L1[o]=np.repeat(Lam[a],nc)+sh;L2[o]=np.tile(Lam[c],na)+sh;n1[o]=((np.arange(na)<no[a])[:,None]&(np.arange(nc)>=no[c])[None]).ravel()
            Wd=W[k].copy();Wd[np.ix_(pp,qq)]=0;Wd[np.ix_(qq,pp)]=0;H=P.one(C)-Wd;H2=H.copy()
            if s.mode=='red':
                q2=m&~n1;Xa=H[np.ix_(qq,n1)];Xb=H[np.ix_(qq,q2)];H2[np.ix_(n1,n1)]-=2*Xa.T@(Xa/(lmin+L1[qq])[:,None]);H2[np.ix_(q2,q2)]-=2*Xb.T@(Xb/(lmin+L2[qq])[:,None])
            else: X=H[np.ix_(qq,m)];H2[np.ix_(m,m)]-=X.T@(X/(L1+L2)[qq][:,None])
            Hi=H2[np.ix_(ii,ii)];out[k]=float(np.linalg.eigvalsh(Hi)[0])
            if full: out['ex'+k]=float(np.linalg.eigvalsh(H)[0]);out['M'+k]=float(np.linalg.eigvalsh(H2[np.ix_(m,m)])[0])
            if k=='1n' or min(out[j] for j in Ct.P if j in out)<=.002: continue
            L=P.L;v_=np.zeros(P.off[-1]);i=P.ch.index((1,1));v_[P.off[i]:P.off[i+1]]=np.outer(np.eye(len(C[1]))[iv],np.eye(len(C[1]))[iv]).ravel();Wv=W[k]@v_;phi=aL(1,1,L)*4*np.pi/(2*L+1)*A.Y(L,A.p**2);Jv=np.zeros(P.off[-1])
            for j,(a,c) in enumerate(P.ch): Jv[P.off[j]:P.off[j+1]]=aL(a,c,L)*((bb[a]*phi[:,None]).T@bb[c]).ravel()
            aa=np.zeros(P.off[-1]);av=np.r_[np.zeros(no[1]),-m0];MM=np.zeros((len(C[1]),)*2);MM[:,iv]+=av;MM[iv,:]+=av;aa[P.off[i]:P.off[i+1]]=MM.ravel();pm=P.m;sol=lambda y:float(y[ii]@np.linalg.solve(Hi,y[ii]));x0=(1+th)*pm*(Wv-2*Jv);x1=(1+th)*pm*Wv
            if L==0:
                base=np.zeros(P.off[-1])
                for j,(a,c) in enumerate(P.ch): base[P.off[j]:P.off[j+1]]=(-1)**a*np.sqrt(2*a+1)*(Fb[a]-Vb[a]).ravel()
                costs[0,0]=('fix',sol(np.sqrt(2)*pm*base-(x0+aa)/np.sqrt(6)))
            else: costs[L,0]=('w',sol(x0+aa))
            costs[L,1]=('w',sol(x1+aa))
        em=min(out[k] for k in Ct.P);alw=s.gap0-A.eps*th;o=dict(pf=round(pf,3),lmin=round(float(lmin),3),sec={k:round(q,3) for k,q in out.items()},cp=round(float(s.cp),3),L=[np.round(L[no[l]:no[l]+3]+sh,2).tolist() for l,L in enumerate(Lam)][:3],Dc=round(float(s.Dc),4),allowed=round(float(alw),4),cost=None)
        if em<=.002: return -1+em-3*max(0,s.Dc-.05),o
        c=max(.5*sum(q if t=='fix' else ww[k]*q for k,(t,q) in costs.items()) for ww in Ct.ws)+s.Dc;o['cost']=round(float(c),4);return min(em,alw-c),o
if __name__=='__main__':
    name,mode,seed,lim,lm,nb,src=sys.argv[1],sys.argv[2],int(sys.argv[3]),float(sys.argv[4]),int(sys.argv[5]),int(sys.argv[6]),sys.argv[7];S=RS(lm,nb,name);S.mode=mode;v0=pickle.load(open(src,'rb'))['bv'][:14];v=np.r_[v0,-.6,0.,0.];v[6]+=.03;print(S.ev(v,True),flush=True)
    sc=np.r_[np.full(6,.12),.05,.4,.12 if name=='Cl' else 0.,np.full(5,.2),.4,.03,.05];st=cma(S.ev,v,sc,lim,f'rsch_{name}_{mode}.pkl',seed);print('END',st['best'],S.ev(st['bv'],True),st['bv'].round(3).tolist())
