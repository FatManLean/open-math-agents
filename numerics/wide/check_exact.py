"""The coupling bound 4 tr W1 T W2 used in pf1-pf4 is NOT a theorem (T=1, Z=|a><b| with a orthogonal to b breaks it).
Compare, at the optimised parameters, with the exact elimination of RR."""
import sys,json,numpy as np
from pf4 import *
fn,lm,nb,nv=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),eval(sys.argv[4]);S=PF4(lm,nb,nv);best=np.array(json.load(open(fn))['x']);o=S.ev(best[:14],best[14:]);print('bound ',o['sec'],o['cost'],o['allowed'])
A=S.A;x=best[:14];C,Dc,cp,kap=S.C(x);w=x[9:14];no=A.no;ph=[sum(a*v for a,v in zip(w,S.Ybj[l])) for l in range(lm+1)];U=[]
for l in range(lm+1):
    n=len(C[l]);u=np.eye(n);q=slice(no[l],n)
    if nv[l]: u[q,q]=np.linalg.eigh((C[l]-ph[l])[q,q])[1]
    U.append(u)
C=[U[l].T@C[l]@U[l] for l in range(lm+1)]
for k,P in S.Ct.P.items():
    T=np.zeros_like(S.W0[k])
    for i,(a,c) in enumerate(P.ch): q=slice(P.off[i],P.off[i+1]);T[q,q]=np.kron(U[a],U[c])
    W=T.T@S.W0[k]@T;val=np.zeros(len(P.pp),bool)
    for i,(a,c) in enumerate(P.ch):
        na,nc=len(C[a]),len(C[c]);va=np.zeros(na,bool);vc=np.zeros(nc,bool)
        if a<2: va[no[a]-1]=1
        if c<2: vc[no[c]-1]=1
        val[P.off[i]:P.off[i+1]]=(va[:,None]&vc[None]).ravel()
    W[np.ix_(val,P.qq)]=0;W[np.ix_(P.qq,val)]=0;H=P.one(C)-W;vv,m,rr=S.ix[k];X=H[np.ix_(rr,m)];SM=H[np.ix_(m,m)]-X.T@np.linalg.solve(H[np.ix_(rr,rr)],X)
    print(k,'exact full lowest eigenvalue %.4f'%np.linalg.eigvalsh(H)[0],'| M after exact elimination %.4f'%np.linalg.eigvalsh(SM)[0],'| M with the unproved bound',o['sec']['M'+k])
