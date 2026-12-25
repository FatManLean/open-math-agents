"""new K (no derivative term), a(r) free on 7 knots; optional full V (PP-QQ kept)"""
import sys,json,os,time,numpy as np
from gen_atom3 import *
atom,name,seed,lim,EX,lmax,nb,n=sys.argv[1],sys.argv[2],int(sys.argv[3]),float(sys.argv[4]),eval(sys.argv[5]),int(sys.argv[6]),int(sys.argv[7]),int(sys.argv[8])
gap=dict(F=.05,Cl=.0948)[atom];A=make(atom,n,lmax,nb);Ct=Cert(A,EX);fn=f'as3_{name}.json';kn=np.log(np.array([.1,.6,1.5,3.,5.,9.,18.]))
def score(o):
    m=min(o['eig'].values())
    if m<=0: return m
    c=o['cost'];return .2*(gap-c) if c>=gap else min(m,2*(gap-c))
def ev(x,z):
    if EX is not None: Ct.K=kbas(A,lambda r:np.exp(-np.logaddexp(0,-np.interp(np.log(r),kn,x[8:15]))),None)
    return Ct.ev(x[:8],z)
rng=np.random.default_rng(seed);t0=time.time();z=None
if os.path.exists(fn): best=np.array(json.load(open(fn))['x'])
else: best=np.array([.067,.208,-.049,-.004,.001,.1,.239,.03,-3.5,-2.5,-1.5,-.6,0.,1.5,4.])
o,z=ev(best,None);bs=score(o);sig=np.array([.05]*6+[.04,.05]+[.6]*7);w=1.;print('start',round(bs,4),json.dumps(o),flush=True)
while time.time()-t0<lim:
    y=best+w*sig*rng.normal(size=15)*(rng.random(15)<.35)
    if y[7]<.02: continue
    try: o,zz=ev(y,z)
    except Exception as e: continue
    s=score(o)
    if s>bs: bs,best,z=s,y,zz;w=min(2,w*1.3);json.dump(dict(x=y.tolist(),out=o,s=s,EX=EX,gap=gap),open(fn+'.t','w'));os.replace(fn+'.t',fn);print(round(time.time()-t0),'s=%.4f'%bs,json.dumps(o),'x',y.round(3).tolist(),flush=True)
    else: w=max(.1,w*.97)
