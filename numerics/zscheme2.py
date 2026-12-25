import sys,json,time,numpy as np
from zscheme import *
def analyse(A,Ct,C,Ecs=(.3,.6,1.,1.5,2.5),verbose=True,secs=None):
    no=A.no;lm=A.lmax;R=[];Us=[];res={}
    for l in range(lm+1):
        e,u=np.linalg.eigh(C[l]-Ct.K[l]);R.append(e);Us.append(u)
        if verbose: print('l',l,'R',np.round(e[:8],3))
    for k,P in Ct.P.items():
        if secs and k not in secs: continue
        T=np.zeros_like(P.W);s=np.zeros(len(T))
        for i,(a,c) in enumerate(P.ch): o=slice(P.off[i],P.off[i+1]);T[o,o]=np.kron(Us[a],Us[c]);s[o]=(R[a][:,None]+R[c][None]).ravel()
        val=np.zeros(len(T),bool)
        for i,(a,c) in enumerate(P.ch):
            va=np.zeros(A.bas[a].shape[1],bool);vc=np.zeros(A.bas[c].shape[1],bool)
            if a<2: va[no[a]-1]=1
            if c<2: vc[no[c]-1]=1
            val[P.off[i]:P.off[i+1]]=(va[:,None]&vc[None]).ravel()
        W=P.W.copy();W[np.ix_(val,P.qq)]=0;W[np.ix_(P.qq,val)]=0
        H=T.T@(P.one(C)-W)@T;tr=np.linalg.eigvalsh(H)[0]
        for Ec in Ecs:
            pi=s<Ec;M=H[np.ix_(pi,pi)];X=H[np.ix_(~pi,pi)];n1=X.T@(X/s[~pi][:,None]);n2=X.T@X/Ec
            res[k,Ec]=[int(pi.sum())]+[float(np.linalg.eigvalsh(q)[0]) for q in (M,M-n1,M-n2)]+[float(tr)]
            if verbose: print(k,'Ec',Ec,'dim',pi.sum(),'/',len(pi),'M %.4f R+R %.4f const %.4f true %.4f'%tuple(res[k,Ec][1:]),flush=True)
    return res
if __name__=='__main__':
    lm,nb=int(sys.argv[1]),int(sys.argv[2]);x=np.array(json.load(open('as3_e111.json'))['x']);t=time.time()
    A,Ct=setup(x,lm,nb);Ct.EX=(1,1,1)+(0,)*(lm-2);o,z=Ct.ev(x[:8]);print(json.dumps(o),round(time.time()-t));analyse(A,Ct,Ct.C)
