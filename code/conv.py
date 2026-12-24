import shorlib,sys,time,json
from rad import Rad
cfg=dict(A=([0,.15,.45,1,1.9,3.2,5,7.5,11,16,24,36],11,4,10,(.35,14.)),B=([0,.12,.35,.8,1.5,2.6,4.2,6.5,10,15,22,32,46],11,6,11,(.25,18.)),C=([0,.12,.35,.8,1.5,2.6,4.2,6.5,10,15,22,32,46],11,5,14,(.2,30.)))[sys.argv[1]]
RN=Rad(*cfg);shorlib.R=RN
import s3lib,s4lib;s3lib.R=RN;s4lib.R=RN
import s7lib;from s7lib import *;s7lib.R=RN
import numpy as np
V=RN.Y0;t0=time.time()
Pd={'0':Pair(RN,0),'1n':Pair(RN,1),'1u':Pair(RN,1,par=1),'2':Pair(RN,2)}
print(sys.argv[1],'lmax',cfg[2],'nb',cfg[3],'dims',[len(P.W) for P in Pd.values()],round(time.time()-t0),flush=True)
exec("def hsamples"+open('s7.py').read().split("def hsamples")[1].split("print('check")[0]);rng=np.random.default_rng(7);z=None
for th,t,mu,nu in ((0,.135,.165,0.),(.1,.158,.18,-.0017),(.85,.635,.448,-.056)):
    C1=Cmat(RN,1.,t,mu,V);C0=Cth(th,0,t,mu,V,C1[1][0,0]+nu,C1[0][:2,:2]+nu*np.eye(2));C,z=optC([Pd['0']],C0,z0=z,betas=(300,1500,5000),it=100)
    e={k:round(float(np.linalg.eigvalsh(P.H(C))[0]),4) for k,P in Pd.items()};cp=Coup(Pd,C,0,t,V);c=max(cp.cost(h)[0] for h in hsamples(th,0,60))
    x={}
    if sys.argv[1]=='A':
        for L,par in ((2,1),(3,0),(3,1),(4,0),(5,0)): x[(L,par)]=round(float(np.linalg.eigvalsh(Pair(RN,L,par=par).H(C))[0]),4)
    print('th',th,'eig',e,'higher L',x,'total %.4f allowed %.4f'%(c+.5*RN.F0*t*t,.05+wh(th,0)),round(time.time()-t0),flush=True)
