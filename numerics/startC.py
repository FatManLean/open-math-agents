import sys
from s3d import *
nv=eval(sys.argv[1]);lm=int(sys.argv[2]);nb=int(sys.argv[3]);kn=[.03,.12,.35,.8,1.6,2.6,4.,6.5,11.,22.]
B=D3('Cl',lm,nb,nv,zr=(.15,60.),kn=kn);K=len(kn);rk=np.exp(B.kn);x=np.array(json.load(open('wide/pf4_w.json'))['x'])[:14];z=pack(dflt('Cl',nv));B.setC(x,unpack(z,nv))
for l in range(lm+1): print(l,'C on R',np.round(np.linalg.eigvalsh(B.Cr[l][np.ix_(B.rm[l],B.rm[l])])[:5],3),'v diag',np.round(np.diag(B.Cr[l])[~B.rm[l]],2))
wt=np.array([.02 if (p and np.diag(B.Cr[l])[j]>3) else (1. if p else .3) for p,(l,j) in zip(B.nP,B.sh)])
p=sum(w*(2*l+1)*B.fnr[l][0][j]**2 for w,(l,j) in zip(wt,B.sh))/4;best=None
for tail in (.02,.1,.4):
    y,lam=B.pre(np.r_[np.log(np.clip(.12*rk,.01,2.)),np.log(np.clip(.6/rk,.05,3.))],p=p+B.ww*tail*np.exp(-B.rr/6.),it=600)
    ag,om,mn=B.omega(y);t=time.time();o=B.ev(y,parts=True);print('tail',tail,'lam %.4f'%lam,'om',np.exp(y[K:]).round(3),'a',np.exp(-np.logaddexp(0,-y[:K])).round(3));print('   ',round(time.time()-t,2),{k:v for k,v in o.get('sec',{}).items()},o['eig'])
    if best is None or o['eig']>best[0]: best=(o['eig'],y)
y=best[1];json.dump(dict(x=x.tolist(),y=y.tolist(),z=z.tolist(),nv=nv),open(sys.argv[4],'w'));B.ev(y);r=B.A.r
print('r',r[::6].round(2))
for i in range(len(B.sh)): print(B.sh[i],'2N',(2*B.N[0][::6,i,i]).round(2))
