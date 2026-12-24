import shorlib,sys,time
from rad import Rad
cfg=dict(A=([0,.15,.45,1,1.9,3.2,5,7.5,11,16,24,36],11,4,10,(.35,14.)),B=([0,.12,.35,.8,1.5,2.6,4.2,6.5,10,15,22,32,46],11,6,11,(.25,18.)),C=([0,.12,.35,.8,1.5,2.6,4.2,6.5,10,15,22,32,46],11,5,14,(.2,30.)))[sys.argv[1]]
RN=Rad(*cfg);shorlib.R=RN
import s3lib,s4lib;s3lib.R=RN;s4lib.R=RN
import s7lib;s7lib.R=RN
import s5lib;s5lib.R=RN
import scan2x
from scan2x import *
t0=time.time()
print(sys.argv[1],'lmax',cfg[2],'nb',cfg[3],'exact orbitals per l',EX[:cfg[2]+1],flush=True)
for th,t,mu,nu in eval(sys.argv[2]):
    C1=Cmat(RN,1.,t,mu,V);C0=Cth(th,0,t,mu,V,C1[1][0,0]+nu,C1[0][:2,:2]+nu*np.eye(2));Wm,B=modify(C0)
    for k in Pd: Pd[k].W=Wm[k]
    C,z=optC([Pd['0']],C0,z0=None,betas=(100,400,1500),it=100)
    e={k:round(float(np.linalg.eigvalsh(P.H(C))[0]),4) for k,P in Pd.items()};HI={k:np.linalg.inv(P.H(C)) for k,P in Pd.items()}
    for k in Pd: Pd[k].W=W0[k]
    cp=Coup(Pd,C,0,t,V);cp.HI=HI;c=max(cp.cost(h)[0] for h in hsamples(th,0,60));x={}
    if sys.argv[1]=='A':
        for L,par in ((2,1),(3,0),(3,1),(4,0),(5,0)):
            Pd2={'k':Pair(RN,L,par=par)};sv=(dict(Pd),dict(W0));Pd.clear();Pd.update(Pd2);W0.clear();W0['k']=Pd2['k'].W.copy();wm,_=modify(C0);Pd2['k'].W=wm['k'];x[(L,par)]=round(float(np.linalg.eigvalsh(Pd2['k'].H(C))[0]),4);Pd.clear();Pd.update(sv[0]);W0.clear();W0.update(sv[1])
    print('th',th,'eig',e,'higher L',x,'total %.4f allowed %.4f'%(c+.5*RN.F0*t*t,.05+wh(th,0)),round(time.time()-t0),flush=True)
