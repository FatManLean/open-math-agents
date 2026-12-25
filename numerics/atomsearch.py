"""python3 atomsearch.py ATOM NAME SEED SECONDS EX lmax nb n : resumable search for the single certificate; allowed cost = gap of that atom"""
import sys,json,os,time,numpy as np
from gen_atom import *
atom,name,seed,lim,EX,lmax,nb,n=sys.argv[1],sys.argv[2],int(sys.argv[3]),float(sys.argv[4]),eval(sys.argv[5]),int(sys.argv[6]),int(sys.argv[7]),int(sys.argv[8])
gap=dict(F=.05,Cl=.0948)[atom];A=make(atom,n,lmax,nb);print(atom,'E(P)-eps %.5f'%(A.EP-A.eps),'F0 %.4f F2 %.4f'%(A.F0,A.F2),flush=True);Ct=Cert(A,EX);fn=f'atomsearch_{name}.json'
def score(o):
    m=min(o['eig'].values())
    if m<=0: return m
    c=o['cost'];return .2*(gap-c) if c>=gap else min(m,2*(gap-c))
rng=np.random.default_rng(seed);t0=time.time();z=None
if os.path.exists(fn): best=np.array(json.load(open(fn))['x'])
else: best=np.array([.007,.17,-.06,-.05,.037,.085,.14,.08])
o,z=Ct.ev(best,None);bs=score(o);sig=np.array([.05,.05,.05,.05,.05,.05,.04,.05]);w=1.;print('start',round(bs,4),json.dumps(o),flush=True)
while time.time()-t0<lim:
    y=best+w*sig*rng.normal(size=8)*(rng.random(8)<.5)
    if y[-1]<.02: continue
    try: o,zz=Ct.ev(y,z)
    except Exception as e: continue
    s=score(o)
    if s>bs: bs,best,z=s,y,zz;w=min(2,w*1.3);json.dump(dict(x=y.tolist(),out=o,s=s,EX=EX,gap=gap),open(fn+'.t','w'));os.replace(fn+'.t',fn);print(round(time.time()-t0),'s=%.4f'%bs,json.dumps(o),'x',y.round(3).tolist(),flush=True)
    else: w=max(.1,w*.97)
