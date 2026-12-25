"""joint optimisation of C (x) and of a, omega (y) for scheme S3"""
import sys
from s3 import *
name,tag,lim,lm,nb,nv,src,seed=sys.argv[1],sys.argv[2],float(sys.argv[3]),int(sys.argv[4]),int(sys.argv[5]),eval(sys.argv[6]),sys.argv[7],int(sys.argv[8])
S=S3(name,lm,nb,nv);S.ag=S.om=np.zeros(1);t0=time.time();K=len(S.kn);fn=f's3j_{tag}.json';rk=np.exp(S.kn);y0=np.r_[np.log(np.clip(.12*rk,.01,2.)),np.log(np.clip(.6/rk,.03,3.))]
sc=lambda o:(-1+o['eig']) if o['cost'] is None else min(o['eig'],o['allowed']-o['cost'])
if os.path.exists(fn): d=json.load(open(fn));x,y=np.array(d['x']),np.array(d['y'])
else: x,y=np.array(json.load(open(src))['x'])[:14],y0
def run(x,y,it):
    S.setC(x);y,lam=S.pre(y,it=it);return S.ev(y),y
o,y=run(x,y,200);best=sc(o);print('start',o,np.round(S.viol,3),'om',np.exp(y[K:]).round(3),round(time.time()-t0,1),flush=True)
rng=np.random.default_rng(seed);sx=np.r_[np.full(6,.06),.03,.03,0. if name=='F' else .1,np.full(5,.12)];w=1.;last=0;n=0
while time.time()-t0<lim:
    n+=1
    if rng.random()<.5: xn=x+w*sx*rng.normal(size=14)*(rng.random(14)<.4);yn=y;fresh=True
    else: xn=x;yn=y+.4*w*rng.normal(size=2*K)*(rng.random(2*K)<.3);fresh=False
    if xn[7]<.008 or xn[8]<0: continue
    try:
        if fresh:
            S.setC(xn);yn2,lam=S.pre(yn,it=12);o=S.ev(yn2);q=sc(o);o1=S.ev(yn);q1=sc(o1)
            if q1>q: o,q=o1,q1
            else: yn=yn2
        else: S.setC(xn) if False else None;o=S.ev(yn);q=sc(o)
    except np.linalg.LinAlgError: S.setC(x);continue
    if q>best:
        best,x,y=q,xn,yn;w=min(1.5,w*1.25);json.dump(dict(x=x.tolist(),y=y.tolist(),out=str(o),nv=nv,lm=lm,nb=nb),open(fn,'w'))
        if time.time()-last>25: last=time.time();print(round(time.time()-t0),n,'%.4f'%best,o.get('sec'),o.get('viol'),o['cost'],flush=True)
    else:
        w=max(.04,w*.98)
        if fresh: S.setC(x)
S.setC(x);o=S.ev(y,True);print('END',n,round(best,4),o,'x',x.round(3).tolist(),'a',np.exp(-np.logaddexp(0,-y[:K])).round(3),'om',np.exp(y[K:]).round(3),flush=True)
