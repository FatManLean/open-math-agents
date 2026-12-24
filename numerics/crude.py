"""How good is a simple lower bound on the complement of B x B?  s = weight in 2|<w1|V|w2>| <= s V11 + V22/s"""
import sys,json
DAT=json.load(open(sys.argv[1]));sys.argv=['x','tmp','0','0','0',sys.argv[2]]
import onesearch_core as O
from onesearch_core import *
from s5lib import Kbas
x=np.array(DAT["x"]);et=x[:6];mu,kx=x[-2:];VV=sum(a*y for a,y in zip(et,YB));VQp=Bq.T@(VV*pr)
C1=Cmat(RN,1.,1.,mu,VV);cp=C1[1][0,0];kap=cp-(RN.eps-pr@(VV*pr)+mu)+kx;C0=Cth(0.,0,1.,mu,VV,cp,C1[0][:2,:2]-kap*np.eye(2))
Wm,_=S.modify(C0)
for k in Pd: Pd[k].W=Wm[k]
C,z=inner(C0,kx,VQp,[Pd['0'],Pd['1n']],None,(300,1500),100)
print('eig S-prime',{k:round(float(np.linalg.eigvalsh(P.H(C))[0]),4) for k,P in Pd.items()},flush=True)
for kp in [(.02,1.,4,1),(.05,1.,3,1),(.1,1.,3,1)]:
  ka=lambda r:kp[0]+(kp[1]-kp[0])*r/(r+kp[2]);kd=lambda r:(kp[1]-kp[0])*kp[2]/(r+kp[2])**2;K=Kbas(RN,ka,kd)
  for ex in [(3,3,2,0,0),(5,5,4,3,2),(7,7,6,5,4)]:
    # B = P + lowest ex functions of C-K on Q
    U=[];nB=[]
    for l in range(RN.lmax+1):
        n=len(C[l]);no=[2,1,0,0,0][l];M=(C[l]-K[l])[no:,no:];e,u=np.linalg.eigh(M);T=np.zeros((n,n));T[:no,:no]=np.eye(no);T[no:,no:]=u;U.append(T);nB.append(no+ex[l])
    for s in (.5,1.,2.,4.):
        out={}
        for k in ('0','1n'):
            P=Pd[k];V0=W0[k];n=P.off[-1];Tm=np.zeros((n,n));nb=[];
            for i,(a,b) in enumerate(P.ch):
                o=slice(P.off[i],P.off[i+1]);Tm[o,o]=np.kron(U[a],U[b]);A=np.arange(len(U[a]))<nB[a];D=np.arange(len(U[b]))<nB[b];nb.append((A[:,None].astype(int)+D[None]).ravel())
            nb=np.concatenate(nb);HC=np.zeros((n,n));HK=np.zeros((n,n))
            for i,(a,b) in enumerate(P.ch):
                o=slice(P.off[i],P.off[i+1]);HC[o,o]=np.kron(C[a],np.eye(len(C[b])))+np.kron(np.eye(len(C[a])),C[b]);HK[o,o]=np.kron(K[a],np.eye(len(C[b])))+np.kron(np.eye(len(C[a])),K[b])
            HC=Tm.T@HC@Tm;HK=Tm.T@HK@Tm;VV_=Tm.T@V0@Tm;i1=nb==1;i0=nb==0;ic=nb<2;H=HC.copy()
            H[np.ix_(i1,i1)]-=(1+s)*VV_[np.ix_(i1,i1)];H[np.ix_(i0,i0)]-=(1+1/s)*HK[np.ix_(i0,i0)]
            Hx=HC-VV_;Hx[np.ix_(i0,i0)]=(HC-HK)[np.ix_(i0,i0)]
            out[k]=(round(float(np.linalg.eigvalsh(H[np.ix_(ic,ic)])[0]),3),round(float(np.linalg.eigvalsh(Hx[np.ix_(ic,ic)])[0]),3),int((nb==2).sum()))
        print(kp,ex,'s',s,'crude/with exact coupling/dim(BxB)',out,flush=True)
