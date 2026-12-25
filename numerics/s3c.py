import sys
from s3b import *
def main(name,tag,lim,lm,nb,nv,src,seed,zr=None):
    B=B3(name,lm,nb,nv,zr=zr);t0=time.time();K=len(B.kn);fn=f's3c_{tag}.json';rk=np.exp(B.kn);y0=np.r_[np.log(np.clip(.12*rk,.01,2.)),np.log(np.clip(.6/rk,.03,3.))]
    sc=lambda o:(-1+o['eig']) if o['cost'] is None else min(o['eig'],o['allowed']-o['cost'])
    d=json.load(open(fn if os.path.exists(fn) else src));x=np.array(d['x'])[:14];y=np.array(d['y']) if 'y' in d else y0;fast=((0,0,1),(1,0,1),(1,0,-1),(2,0,1))
    B.setC(x);y1,lam=B.pre(y,it=150);o=B.ev(y1);o2=B.ev(y);best=sc(o)
    if sc(o2)>best: best=sc(o2)
    else: y=y1
    print('start',best,o,round(time.time()-t0,1),flush=True);rng=np.random.default_rng(seed);sx=np.r_[np.full(6,.06),.03,.03,0. if name=='F' else .1,np.full(5,.12)];w=1.;last=0;n=0
    while time.time()-t0<lim:
        n+=1;fr=rng.random()<.5
        if fr: xn=x+w*sx*rng.normal(size=14)*(rng.random(14)<.4);yn=y
        else: xn=x;yn=y+.4*w*rng.normal(size=2*K)*(rng.random(2*K)<.3)
        if xn[7]<.008 or xn[8]<0: continue
        try:
            if fr:
                B.setC(xn);o=B.ev(yn,fast);q=sc(o)
                if q<best and q>best-.3: y2,lam=B.pre(yn,it=10);o1=B.ev(y2,fast);q1=sc(o1);yn,o,q=(y2,o1,q1) if q1>q else (yn,o,q)
            else: o=B.ev(yn,fast);q=sc(o)
        except np.linalg.LinAlgError: B.setC(x);continue
        if q>best:
            best,x,y=q,xn,yn;w=min(1.5,w*1.25);json.dump(dict(x=x.tolist(),y=y.tolist(),out=str(o),nv=nv,lm=lm,nb=nb,zr=zr),open(fn,'w'))
            if time.time()-last>30: last=time.time();print(round(time.time()-t0),n,'%.4f'%best,o.get('sec'),o.get('viol'),o['cost'],o.get('allowed'),flush=True)
        else:
            w=max(.04,w*.98)
            if fr: B.setC(x)
    B.setC(x);o=B.ev(y,parts=True);print('END',n,round(best,4),o,'x',x.round(3).tolist(),'a',np.exp(-np.logaddexp(0,-y[:K])).round(3),'om',np.exp(y[K:]).round(3),flush=True)
if __name__=='__main__': a=sys.argv;main(a[1],a[2],float(a[3]),int(a[4]),int(a[5]),eval(a[6]),a[7],int(a[8]),eval(a[9]) if len(a)>9 else None)
