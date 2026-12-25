"""choose C so that the two-body form (and the full fibre) is positive; constraint: slack"""
from tb2 import *
from wx import rebuild
seed=int(sys.argv[1]);lim=float(sys.argv[2]);tag=sys.argv[3];SL=float(sys.argv[4]);kq.LMX[0]=3;ns2.EXT=(.08,60,8);rng=np.random.default_rng(seed)
def fit(v,full=False):
    try: k=build(v[:16],nb=(4,)*4)
    except Exception: return -9.,{}
    S=k.g.S
    if not 0<S.gap0<.3: return -8.,{}
    S.Cm=rebuild(k,k.g.KP);tw=two(k);m0=min(tw.values())
    try: c,q=srccost(k,tM=2*min(m0,0)-.02)      # shifted so that H>0: cost with reserve
    except Exception: return -7.,{}
    sl_=S.gap0-S.Dc-c;r=m0-2*max(0,SL-sl_)
    if full: t,x,low,_=run(v,lm=3,show=False,EXT=(.08,60,8),nb=(4,)*4,C=S.Cm);return r,dict(two=tw,slack=round(sl_,4),D=round(S.Dc,4),src=round(c,4),t=round(t,4),mu=round(v[6],4),C2p=round(S.Cm[1][0,0],4))
    return r,dict(two=tw,slack=round(sl_,4))
v=np.array(pickle.load(open(sys.argv[5],'rb'))['bv'][:16]);t0=time.time();f,o=fit(v,True);print('start',f,o,round(time.time()-t0,1),flush=True)
sc=np.r_[np.full(6,.06),.01,np.full(5,.12),.08,.05,.03,.8]
# simple CMA-ES
n=16;lam=12;mu_=6;w=np.log(mu_+.5)-np.log(np.arange(1,mu_+1));w/=w.sum();mue=1/(w**2).sum();cs=(mue+2)/(n+mue+5);ds=1+cs;cc=4/(n+4);c1=2/((n+1.3)**2+mue);cm=min(1-c1,2*(mue-2+1/mue)/((n+2)**2+mue));chi=np.sqrt(n)*(1-1/(4*n));C=np.eye(n);pc=np.zeros(n);ps=np.zeros(n);s=.3;m=np.zeros(n);best=(f,v.copy());it=0
while time.time()-t0<lim:
    e,U=np.linalg.eigh(C);A=U*np.sqrt(np.maximum(e,1e-12));Z=rng.normal(size=(lam,n));Yy=Z@A.T;F=[fit(v+sc*(m+s*y))[0] for y in Yy];o_=np.argsort(F)[::-1][:mu_]
    if F[o_[0]]>best[0]: best=(F[o_[0]],v+sc*(m+s*Yy[o_[0]]));pickle.dump(dict(bv=best[1],f=best[0]),open('ofb_%s.pkl'%tag,'wb'))
    dy=w@Yy[o_];m=m+s*dy;ps=(1-cs)*ps+np.sqrt(cs*(2-cs)*mue)*(U@((U.T@dy)/np.sqrt(np.maximum(e,1e-12))));pc=(1-cc)*pc+np.sqrt(cc*(2-cc)*mue)*dy;C=(1-c1-cm)*C+c1*np.outer(pc,pc)+cm*(Yy[o_].T*w)@Yy[o_];s*=np.exp(cs/ds*(np.linalg.norm(ps)/chi-1));it+=1
    if it%10==0: print(it,round(time.time()-t0),'best %.5f'%best[0],'s %.3f'%s,fit(best[1])[1],flush=True)
print('END',fit(best[1],True))
