"""Pi = pairs of eigenfunctions of C (not of R) with C_i+C_j<Ec; coupling is then only -V.  complement form: (R_x+R_y)_cc"""
import sys,json,time,numpy as np
from zscheme import *
def analyse3(A,Ct,C,Ecs,secs=None,verbose=True):
    no=A.no;lm=A.lmax;es=[];Us=[];res={};Rm=[]
    for l in range(lm+1):
        e,u=np.linalg.eigh(C[l]);es.append(e);Us.append(u);Rm.append(u.T@(C[l]-Ct.K[l])@u)
        if verbose: print('l',l,'C',np.round(e[:9],3))
    for k,P in Ct.P.items():
        if secs and k not in secs: continue
        n=len(P.W);T=np.zeros((n,n));s=np.zeros(n);RR=np.zeros((n,n));val=np.zeros(n,bool)
        for i,(a,c) in enumerate(P.ch):
            o=slice(P.off[i],P.off[i+1]);T[o,o]=np.kron(Us[a],Us[c]);s[o]=(es[a][:,None]+es[c][None]).ravel();RR[o,o]=np.kron(Rm[a],np.eye(len(Rm[c])))+np.kron(np.eye(len(Rm[a])),Rm[c])
            va=np.zeros(A.bas[a].shape[1],bool);vc=np.zeros(A.bas[c].shape[1],bool)
            if a<2: va[no[a]-1]=1
            if c<2: vc[no[c]-1]=1
            val[o]=(va[:,None]&vc[None]).ravel()
        W=P.W.copy();W[np.ix_(val,P.qq)]=0;W[np.ix_(P.qq,val)]=0
        Vt=T.T@W@T;H=np.diag(s)-Vt;tr=np.linalg.eigvalsh(H)[0]
        for Ec in Ecs:
            pi=s<Ec;q=~pi;M=H[np.ix_(pi,pi)];X=Vt[np.ix_(q,pi)];Rc=RR[np.ix_(q,q)];e0=np.linalg.eigvalsh(Rc)[0];true=H[np.ix_(q,q)]
            f=lambda Z:float(np.linalg.eigvalsh(M-X.T@np.linalg.solve(Z,X))[0])
            res[k,Ec]=(int(pi.sum()),float(np.linalg.eigvalsh(M)[0]),float(e0),f(Rc) if e0>0 else np.nan,f(np.eye(q.sum())*max(e0,1e-9)),float(tr))
            if verbose: print(k,'Ec',Ec,'dim',pi.sum(),'/',n,'M %.4f'%res[k,Ec][1],'min(R+R)cc %.3f (true %.3f)'%(e0,np.linalg.eigvalsh(true)[0]),'Schur %.4f const %.4f true %.4f'%res[k,Ec][3:],flush=True)
    return res
if __name__=='__main__':
    lm,nb=int(sys.argv[1]),int(sys.argv[2]);x=np.array(json.load(open('as3_e111.json'))['x']);t=time.time()
    A,Ct=setup(x,lm,nb);Ct.EX=(1,1,1)+(0,)*(lm-2);o,z=Ct.ev(x[:8]);print(json.dumps(o),round(time.time()-t));analyse3(A,Ct,Ct.C,(1.,2.,3.,5.,8.))
