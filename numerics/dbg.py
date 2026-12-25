import sys
from s3b import *
name,src,nv,zr=sys.argv[1],sys.argv[2],eval(sys.argv[3]),eval(sys.argv[4])
B=B3(name,5,13,nv,zr=zr,kn=[.03,.1,.25,.5,.9,1.4,2.1,3.,4.5,7.,11.,20.] if name=='F' else [.03,.1,.25,.6,1.2,2.,3.,4.5,6.5,10.,16.,28.]);x=np.array(json.load(open(src))['x'])[:14];B.setC(x);K=len(B.kn);rk=np.exp(B.kn)
print('dims',[b.shape[1] for b in B.A.bas])
for l in range(6): print(l,'C on R lowest',np.round(np.linalg.eigvalsh(B.Cr[l][np.ix_(B.rm[l],B.rm[l])])[:5],3),'v shells C',np.round(np.diag(B.Cr[l])[~B.rm[l]],3))
y=np.r_[np.log(np.clip(.12*rk,.01,2.)),np.log(np.clip(.6/rk,.03,3.))]
for it in (100,300,1000):
    y,lam=B.pre(y,it=it);t=time.time();o=B.ev(y,parts=True);print(it,lam,o['eig'],{k:v for k,v in o.get('sec',{}).items() if k[0]=='M'},round(time.time()-t,2));print(' a',np.exp(-np.logaddexp(0,-y[:K])).round(3),'\n om',np.exp(y[K:]).round(3))
r=B.A.r
print('r  ',r[::7].round(2));
for i in range(len(B.sh)): print(B.sh[i],'2N_ii',(2*B.N[0][::7,i,i]).round(2))
