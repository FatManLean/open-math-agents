"""how far can the E-scheme be simplified (F)?  variants of the elimination of Y; also report slack of QQ and of the M operator"""
import sys,pickle
import eschF as E
from eschF import *
tagv,lm,nb,nv=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),eval(sys.argv[4]);S=ES(lm,nb,nv);v=pickle.load(open(f'eschF_{tagv}.pkl','rb'))['bv']
nvp=eval(sys.argv[5]);ne=sum(nvp);x=v[:14].copy();x[8]=0.
def study(x,Lamf,name):
    A=S.A;no=A.no;b=A.bas;xx=np.r_[x,0.];xx[7]=np.exp(xx[7]);S.prep(xx);C=S.Cm;U=[]
    for l in range(lm+1): n=len(C[l]);u=np.eye(n);q=slice(no[l],n);u[q,q]=np.linalg.eigh(C[l][q,q])[1];U.append(u)
    C=[U[l].T@C[l]@U[l] for l in range(lm+1)];P0=S.P0;Lam=[Lamf(np.diag(C[l]).copy(),l) for l in range(lm+1)]
    for l in range(lm+1): Lam[l][:no[l]]=0
    W={}
    for k,P in S.Ct.P.items():
        T=np.zeros_like(S.W0[k])
        for i,(a,c) in enumerate(P.ch): o=slice(P.off[i],P.off[i+1]);T[o,o]=np.kron(U[a],U[c])
        W[k]=T.T@S.W0[k]@T
    Sy=S.SyQ;q0=np.linalg.eigvalsh(Sy.T@(P0.one(C)-W['0'])@Sy)[0];pf=np.linalg.eigvalsh(Sy.T@(P0.one([c-np.diag(L) for c,L in zip(C,Lam)])-W['0'])@Sy)[0];sh=min(pf,0)/2;lmin=min(L[no[l]:].min() for l,L in enumerate(Lam))+sh
    r=dict(QQmin=round(float(q0),3),pf=round(float(pf),3),lmin=round(float(lmin),3))
    if lmin<=0: print(name,r);return
    for k,P in S.Ct.P.items():
        pp,qq=P.pp,P.qq;m=~(pp|qq);w=np.zeros(len(pp));L1=np.zeros(len(pp));L2=np.zeros(len(pp))
        for i,(a,c) in enumerate(P.ch): o=slice(P.off[i],P.off[i+1]);w[o]=(Lam[a][:,None]+Lam[c][None]).ravel()+2*sh;L1[o]=np.repeat(Lam[a],len(Lam[c]))+sh;L2[o]=np.tile(Lam[c],len(Lam[a]))+sh
        Wd=W[k].copy();Wd[np.ix_(pp,qq)]=0;Wd[np.ix_(qq,pp)]=0;H=P.one(C)-Wd;ii=pp|m;X=H[np.ix_(qq,ii)];r['ex'+k]=round(float(np.linalg.eigvalsh(H)[0]),3)
        a=np.linalg.eigvalsh(H[np.ix_(ii,ii)]-X.T@(X/w[qq][:,None]))[0];r['w'+k]=round(float(a),3)
        # reduced weights: (q p) component: X from M=(q'|p): partner index b replaces p.  split X by which particle was in P
        t=S.t if k=='0' else None
        n1=np.zeros(len(pp),bool)
        for i,(aa,c) in enumerate(P.ch):
            na,nc=b[aa].shape[1],b[c].shape[1];n1[P.off[i]:P.off[i+1]]=((np.arange(na)<no[aa])[:,None]&(np.arange(nc)>=no[c])[None]).ravel()
        qp=m&~n1  # particle 2 in P
        Xa=H[np.ix_(qq,n1)];Xb=H[np.ix_(qq,qp)];red=np.zeros_like(H);red[np.ix_(n1,n1)]=2*Xa.T@(Xa/(lmin+L1[qq])[:,None]);red[np.ix_(qp,qp)]=2*Xb.T@(Xb/(lmin+L2[qq])[:,None])
        H2=H-red;r['red'+k]=round(float(np.linalg.eigvalsh(H2[np.ix_(ii,ii)])[0]),3);r['M'+k]=round(float(np.linalg.eigvalsh(H2[np.ix_(m,m)])[0]),3);r['M0'+k]=round(float(np.linalg.eigvalsh(H[np.ix_(m,m)])[0]),3)
    print(name,r,flush=True)
for f in (.3,.5,.7,1.): study(x,lambda d,l,f=f:f*d,f'Lam={f}C')
for f,c in ((.5,-.05),(.7,-.1),(.8,-.12)): study(x,lambda d,l:f*d+c,f'Lam={f}C{c}')
study(x,lambda d,l:np.minimum(.6*d,1.),'Lam=min(.6C,1)');study(x,lambda d,l:0*d+.1,'Lam=.1')
