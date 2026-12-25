import sys,json,numpy as np,scipy.optimize as so,time
from pf3 import *
class SC(PF):
    def prep(s,x):
        A=s.A;C,s.Dc,s.cp,_=s.C(x);s.Cm=C;s.x=x;no=A.no;lm=A.lmax
        # diagonalise C on Q
        s.Us=[];s.eQ=[]
        for l in range(lm+1): e,u=np.linalg.eigh(C[l][no[l]:,no[l]:]);s.Us.append(u);s.eQ.append(e)
        P=s.Ct.P['0'];s.P0=P;pp,qq=P.pp,P.qq;m=~(pp|qq);W=P.W;s.idx=(pp,qq,m)
        # exchange part inside PQ block: split W_mm into direct (pq->p'q') and exchange (pq->q'p')
        t=np.zeros(len(pp),int)
        for i,(a,c) in enumerate(P.ch):
            na,nc=A.bas[a].shape[1],A.bas[c].shape[1];t[P.off[i]:P.off[i+1]]=((np.arange(na)<no[a])[:,None]*1+(np.arange(nc)<no[c])[None]*2).ravel()
        s.t=t
    def Hprime(s,eps2,Lam):
        """Lam: list of matrices (spherical one-body)"""
        P=s.P0;t=s.t;W=P.W;f=np.ones_like(W);PP=t==3;QQ=t==0;PQ=t==1;QP=t==2;kap=2-eps2
        def setb(a,b,v): f[np.ix_(a,b)]=v
        setb(QQ,QQ,1/eps2);setb(PP,PP,kap**2*eps2);setb(PP,QQ,eps2);setb(QQ,PP,eps2)
        for X in (PQ,QP): setb(PP,X,kap*eps2);setb(X,PP,kap*eps2);setb(X,X,kap)
        setb(PQ,QP,eps2);setb(QP,PQ,eps2)
        return P.one([c-l for c,l in zip(s.Cm,Lam)])-f*W
if __name__=='__main__':
    lm,nb=int(sys.argv[1]),int(sys.argv[2]);S=SC(lm,nb);x=np.array(json.load(open(sys.argv[3]))['x'])[:14];x=np.r_[x,0.];S.prep(x);no=S.A.no;print('C on P',[np.round(np.diag(S.Cm[l])[:no[l]],3) for l in (0,1)],'C on Q',[np.round(e[:3],3) for e in S.eQ])
    Z=[np.zeros_like(c) for c in S.Cm]
    for e2 in (1.,.9,.8,.7,.6,.5,.4): 
        H=S.Hprime(e2,Z);ev,u=np.linalg.eigh(H);v=u[:,0];pp,qq,m=S.idx;print('eps^2',e2,'lowest %.4f'%ev[0],'weights PP %.2f QQ %.2f PQ %.2f'%((v[pp]**2).sum(),(v[qq]**2).sum(),(v[m]**2).sum()),'QQ alone %.3f'%np.linalg.eigvalsh(H[np.ix_(qq,qq)])[0],flush=True)
