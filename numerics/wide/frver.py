from frmin import *
f=sys.argv[1];d=pickle.load(open(f,'rb'));nb=d['nb'];k=len(nb);name=f.split('_')[1]
for lm,ext in ((4,(.12,60,8)),(4,(.06,150,16)),(5,(.1,80,11)),(6,(.12,60,9))):
    if lm<k-1: continue
    t=time.time();s=FRB(name,lm,8,cfg2(lm,nb,np.exp(d['pl'][:k]),np.exp(d['pl'][k:]),ext),d['v'][:14]);v=d['v'].copy();e=s.ev(v,True);print(name,nb,'lm',lm,'R',[b.shape[1]-n for b,n in zip(s.A.bas,s.A.no)],'%.4f'%e[0],e[1],round(time.time()-t),flush=True)
