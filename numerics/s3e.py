"""S3 with v' = P + lowest eigenfunctions of C+confinement on Q (near-invariant shells, small one-body residual)"""
import sys
from s3d import *
class E3(D3):
    def setC(s,x,conf):
        A=s.A;lm=s.lm;no=A.no;B3.setC(s,x);C=[s.U[l]@s.Cr[l]@s.U[l].T for l in range(lm+1)];U=[];c,r0,p=conf;V=c*(A.r/r0)**p
        for l in range(lm+1):
            n=len(C[l]);u=np.eye(n);q=slice(no[l],n);k=s.nv[l];Cq=C[l][q,q];Vq=((A.bas[l]*V[:,None]).T@A.bas[l])[q,q]
            w=np.linalg.eigh(Cq+Vq)[1];a=w[:,:k];b=w[:,k:];a=a@np.linalg.eigh(a.T@Cq@a)[1] if k else a;b=b@np.linalg.eigh(b.T@Cq@b)[1];u[q,q]=np.concatenate([a,b],1);U.append(u)
        s._apply(U,C)
if __name__=='__main__':
    nv=eval(sys.argv[1]);lm=int(sys.argv[2]);nb=int(sys.argv[3]);kn=[.03,.12,.35,.8,1.6,2.6,4.,6.5,11.,22.]
    B=E3('Cl',lm,nb,nv,zr=(.15,60.),kn=kn);K=len(kn);rk=np.exp(B.kn);x=np.array(json.load(open('wide/pf4_w.json'))['x'])[:14]
    for conf in ((.3,5.,2.),(1.,5.,2.),(1.,4.,4.),(3.,6.,4.),(3.,4.,3.)):
        B.setC(x,conf);wt=np.array([.02 if (p and np.diag(B.Cr[l])[j]>3) else (1. if p else .3) for p,(l,j) in zip(B.nP,B.sh)]);p=sum(w*(2*l+1)*B.fnr[l][0][j]**2 for w,(l,j) in zip(wt,B.sh))/4
        y,lam=B.pre(np.r_[np.log(np.clip(.12*rk,.01,2.)),np.log(np.clip(.6/rk,.05,3.))],p=p+B.ww*.05*np.exp(-B.rr/6.),it=500);o=B.ev(y,parts=True);print('conf',conf,'v C',[round(float(B.Cr[l][j,j]),2) for l,j in B.sh],'om',np.exp(y[K:]).round(2),'\n   ',{k:v for k,v in o.get('sec',{}).items() if k[-1]=='+'},'%.3f'%o['eig'],o['cost'],flush=True)
        if 'N' in B.__dict__ : print('    max 2N',[round(float((2*B.N[0][:,i,i]).max()),2) for i in range(len(B.sh))])
