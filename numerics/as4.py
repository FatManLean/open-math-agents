"""exact V (PP-QQ dropped), with the extra multiplier theta that uses 'no binding'"""
import sys,json,os,time,numpy as np
from gen_atom4 import *
atom,name,seed,lim,lmax,nb,n=sys.argv[1],sys.argv[2],int(sys.argv[3]),float(sys.argv[4]),int(sys.argv[5]),int(sys.argv[6]),int(sys.argv[7]);thfix=float(sys.argv[8]) if len(sys.argv)>8 else None
gap0=dict(F=.05,Cl=.0948)[atom];A=make(atom,n,lmax,nb);Ct=Cert(A,None);fn=f'as4_{name}.json';print('eps',A.eps)
def sv(P):
    def f(C0,K,EX): W=P.W.copy();W[np.ix_(P.pp,P.qq)]=0;W[np.ix_(P.qq,P.pp)]=0;P.V=W
    return f
for P in Ct.P.values(): P.setV=sv(P)
def score(o,th):
    m=min(o['eig'].values());gap=gap0-A.eps*th if atom=='Cl' else gap0+th*FEPS
    if m<=0: return m
    c=o['cost'];return .2*(gap-c) if c>=gap else min(m,2*(gap-c))
FEPS=0.
def ev(x,z): return Ct.ev(x[:8],z,th=x[8])
rng=np.random.default_rng(seed);t0=time.time();z=None
if os.path.exists(fn): best=np.array(json.load(open(fn))['x'])
else: best=np.r_[json.load(open('atomsearch_clA.json'))['x'][:8],0. if thfix is None else thfix]
o,z=ev(best,None);bs=score(o,best[8]);sig=np.array([.05]*6+[.04,.05,.15 if thfix is None else 0]);w=1.;print('start',round(bs,4),json.dumps(o),flush=True)
while time.time()-t0<lim:
    y=best+w*sig*rng.normal(size=9)*(rng.random(9)<.45)
    if y[7]<.01 or y[8]<0: continue
    try: o,zz=ev(y,z)
    except Exception as e: continue
    s=score(o,y[8])
    if s>bs: bs,best,z=s,y,zz;w=min(2,w*1.3);json.dump(dict(x=y.tolist(),out=o,s=s),open(fn+'.t','w'));os.replace(fn+'.t',fn);print(round(time.time()-t0),'s=%.4f'%bs,json.dumps(o),'allowed %.4f'%(gap0-A.eps*y[8]),'x',y.round(3).tolist(),flush=True)
    else: w=max(.1,w*.97)
