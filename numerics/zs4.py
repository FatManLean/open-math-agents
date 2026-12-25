import sys,json,time,numpy as np
from zscheme import *
# exact-V optimum (clA), complement bounded by fraction of its true lowest energy
lm,nb=3,9;d=json.load(open('atomsearch_clA.json'));x=np.r_[np.array(d['x'])[:8],[-3.5,-2.5,-1.5,-.6,0,1.5,4]]
A,Ct=setup(x,lm,nb)
def sv(P):
    def f(C0,K,EX): W=P.W.copy();W[np.ix_(P.pp,P.qq)]=0;W[np.ix_(P.qq,P.pp)]=0;P.V=W
    return f
for P in Ct.P.values(): P.setV=sv(P)
o,z=Ct.ev(x[:8]);C=Ct.C;print(json.dumps(o))
es=[];Us=[]
for c in C: e,u=np.linalg.eigh(c);es.append(e);Us.append(u);print(np.round(e[:8],3))
for k,P in Ct.P.items():
    n=len(P.W);T=np.zeros((n,n));s=np.zeros(n)
    for i,(a,c) in enumerate(P.ch): o=slice(P.off[i],P.off[i+1]);T[o,o]=np.kron(Us[a],Us[c]);s[o]=(es[a][:,None]+es[c][None]).ravel()
    P.setV(C,None,None);Vt=T.T@P.V@T;H=np.diag(s)-Vt;tr=np.linalg.eigvalsh(H)[0]
    for Ec in (.7,1.,1.5,2.,3.,4.5):
        pi=s<Ec;q=~pi;M=H[np.ix_(pi,pi)];X=Vt[np.ix_(q,pi)];t=np.linalg.eigvalsh(H[np.ix_(q,q)])[0]
        print(k,'Ec',Ec,'dim',pi.sum(),'M %.4f true compl %.2f'%(np.linalg.eigvalsh(M)[0],t),'loss-bounds with weight f*true, f=1,.7,.5:',[round(float(np.linalg.eigvalsh(M-X.T@X/(f*t))[0]),4) for f in (1,.7,.5)],'true %.4f'%tr,flush=True)
