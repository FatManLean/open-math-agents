"""Finite pair space Pi = {R_i+R_j<Ec} exact, complement bounded by R_x+R_y (or by the constant Ec, or worse).  How large must Pi be?"""
import sys,json,time,numpy as np,scipy.optimize as so
from gen_atom3 import *
kn=np.log(np.array([.1,.6,1.5,3.,5.,9.,18.]))
def setup(x,lmax,nb,n=9,name='Cl'):
    A=make(name,n,lmax,nb);Ct=Cert(A,(0,)*(lmax+1));Ct.K=kbas(A,lambda r:np.exp(-np.logaddexp(0,-np.interp(np.log(r),kn,x[8:15]))),None);return A,Ct
def C0of(A,Ct,x):
    et,mu,kx=x[:6],x[6],x[7];VV=sum(a*y for a,y in zip(et,Ct.YB));no=A.no;b=A.bas;p=A.p
    Vb=[(b[l]*VV[:,None]).T@b[l] for l in range(A.lmax+1)];Fb=[b[l].T@A.FP[l]@b[l] for l in range(A.lmax+1)];Ub=[(b[l]*A.U[:,None]).T@b[l] for l in range(A.lmax+1)]
    iv=no[1]-1;Vpp=Vb[1][iv,iv];cp=A.F0-.2*A.F2-A.eps+Vpp-mu;kap=cp-(A.eps-Vpp+mu)+kx;C0=[]
    for l in range(A.lmax+1):
        nn=len(Fb[l]);c=np.zeros((nn,nn));q=slice(no[l],nn);c[q,q]=(Fb[l]-Ub[l]-Vb[l])[q,q]+mu*np.eye(nn-no[l])
        if l==0:
            S=A.S;o=slice(0,no[0]);Fsp=(S*A.Y0[:,None]).T@S;Gsp=(S*p[:,None]).T@A.G[1]@(S*p[:,None])/3;c[o,o]=-Fb[0][o,o]+Fsp-Gsp+Vb[0][o,o]-(mu+kap)*np.eye(no[0])
        if l==1: o=slice(0,iv);c[o,o]=-Fb[1][o,o]+Vb[1][o,o]-(mu+kap)*np.eye(iv);c[iv,iv]=cp
        C0.append(c)
    return C0
if __name__=='__main__':
    lm,nb=int(sys.argv[1]),int(sys.argv[2]);x=np.array(json.load(open('as3_e111.json'))['x']);t=time.time()
    A,Ct=setup(x,lm,nb);C0=C0of(A,Ct,x);no=A.no
    # keep PQ block of K inside R -> choose C_PQ = K_PQ so that R is block diagonal (P|Q)
    R=[];Us=[]
    for l in range(lm+1):
        r=C0[l]-Ct.K[l];q=np.arange(len(r))>=no[l];r[np.ix_(q,~q)]=0;r[np.ix_(~q,q)]=0
        eP,uP=np.linalg.eigh(r[:no[l],:no[l]]);eQ,uQ=np.linalg.eigh(r[no[l]:,no[l]:]);U=np.zeros_like(r);U[:no[l],:no[l]]=uP;U[no[l]:,no[l]:]=uQ;R.append(np.r_[eP,eQ]);Us.append(U)
        print('l',l,'R on P',np.round(eP,3),'R on Q',np.round(eQ[:7],3))
    for k,P in Ct.P.items():
        W=P.W.copy();T=np.zeros_like(W);s=np.zeros(len(W));valPP=np.zeros(len(W),bool)
        for i,(a,c) in enumerate(P.ch):
            o=slice(P.off[i],P.off[i+1]);T[o,o]=np.kron(Us[a],Us[c]);s[o]=(R[a][:,None]+R[c][None]).ravel()
        # C with C_PQ=K_PQ
        C=[]
        for l in range(lm+1):
            c=C0[l].copy();q=np.arange(len(c))>=no[l];c[np.ix_(q,~q)]=Ct.K[l][np.ix_(q,~q)];c[np.ix_(~q,q)]=Ct.K[l][np.ix_(~q,q)];C.append(c)
        W=T.T@W@T;H0=T.T@P.one(C)@T;pp,qq=P.pp,P.qq
        for Ec in (.3,.6,1.,1.5,2.5):
            pi=s<Ec;ppv=pp&pi;W1=W.copy();W1[np.ix_(ppv,qq)]=0;W1[np.ix_(qq,ppv)]=0;H=H0-W1
            M=H[np.ix_(pi,pi)];X=H[np.ix_(~pi,pi)];n1=X.T@(X/s[~pi][:,None]);n2=X.T@X/Ec
            print(k,'Ec',Ec,'dim Pi',pi.sum(),'of',len(pi),'M %.4f'%np.linalg.eigvalsh(M)[0],'Schur with R+R %.4f'%np.linalg.eigvalsh(M-n1)[0],'with const Ec %.4f'%np.linalg.eigvalsh(M-n2)[0],'true %.4f'%np.linalg.eigvalsh(H)[0],round(time.time()-t),flush=True)
