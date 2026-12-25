"""smallest B : optimise also the exponent range of B (per l: lo,hi)"""
from frt import *
def cfg2(lm,nbB,lo,hi,ext):
    B={};W={}
    for l in range(lm+1):
        n=nbB[l] if l<len(nbB) else 0;B[l]=ge(lo[l],hi[l],n) if n else [];W[l]=[z for z in ge(ext[0],ext[1],ext[2]) if all(abs(np.log(z/y))>.1 for y in B[l])]
    return dict(B=B,W=W)
if __name__=='__main__':
    name=sys.argv[1];lm=int(sys.argv[2]);nbB=eval(sys.argv[3]);ext=eval(sys.argv[4]);lim=float(sys.argv[5])
    v=pickle.load(open('frs_%s_s1.pkl'%name,'rb'))['bv'];lo=np.array([.45,.5,.8,1.2,1.8,2.5]);hi=np.array([12.,8.,6.,6.,6.,6.])
    def mk(lo,hi): return FRB(name,lm,8,cfg2(lm,nbB,lo,hi,ext),v[:14])
    rng=np.random.default_rng(1);t0=time.time();s=mk(lo,hi);best=s.ev(v);print(name,nbB,'R',[b.shape[1]-n for b,n in zip(s.A.bas,s.A.no)],'start %.4f'%best[0],flush=True);sg=.25
    # alternate random search over exponents and parameters
    pl=np.r_[np.log(lo[:len(nbB)]),np.log(hi[:len(nbB)])];sc=np.r_[np.full(6,.05),.03,.2,.05,np.full(5,.1),.05,.2,.3];n=0
    while time.time()-t0<lim:
        if rng.random()<.5 or s is None:
            q=pl+sg*rng.normal(size=len(pl))*(rng.random(len(pl))<.3)
            k=len(nbB)
            try: s2=mk(np.exp(q[:k]),np.exp(q[k:]))
            except Exception as ex: continue
            e=s2.ev(v)
            if e[0]>best[0]: best=e;pl=q;s=s2
        for _ in range(2):
            w=v+.35*sc*rng.normal(size=17)*(rng.random(17)<.35);e=s.ev(w)
            if e[0]>best[0]: best=e;v=w
        n+=1
    k=len(nbB);print('END',name,nbB,n,'%.4f'%best[0],best[1],'lo',np.exp(pl[:k]).round(2),'hi',np.exp(pl[k:]).round(2),flush=True);pickle.dump(dict(v=v,pl=pl,nb=nbB,best=best),open('frmin_%s_%s.pkl'%(name,'_'.join(map(str,nbB))),'wb'))
