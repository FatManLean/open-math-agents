"""joint optimisation for the new scheme: eta(6), mu, phi(5), eta_P(2), fac, log kx"""
import gaeta,gen_atom4,sys
from kq2t import *
from esch import cma
EXT=(.12,60,8)
def build(v,nb=(4,)*5,ys=None):
    gen_atom4.ETA=np.array([v[12],0,0,v[13],0,0]) if len(v)<20 else np.array([v[12],v[16],v[17],v[13],v[18],v[19]]);w=np.zeros(14);w[:6]=v[:6];w[6]=v[6];w[7]=v[15] if len(v)>15 else np.log(2e-4);w[9:14]=v[7:12];NF2.fac=v[14] if len(v)>14 else 1.;s=KM2(None,v=w,nb=nb,ys=ys,ext=EXT);A=s.g.A;s.g.S.gap0=A.EP-A.eps+99.4592;return s
ST={'T':None}
def fitness(v,it=25,t0=.01,rounds=2,full=False):
    try: s=build(v)
    except Exception as ex: return -9.,{}
    if s.g.S.gap0<=0 or s.g.S.gap0>.3: return -8.,{}
    b=maxmargin(s,4)
    if b[0]<t0+.003: return -3+b[0],dict(margin=b[0])
    R=b[1][None,:]-b[1][:,None];rh=1.5*np.exp(-s.ys);best=[-9]
    for X0 in ([ST['T']] if ST['T'] is not None else [])+([rh[None,:]-rh[:,None]] if ST['T'] is None or full else []):
        T,r=cont2(s,X0,t0,R,it,rounds)
        if T is not None and r[0]>best[0]: best=r;bT=T
    if best[0]<=-9: return -2.,dict(margin=b[0])
    if best[0]>ST.get('b',-9): ST['b']=best[0];ST['T']=bT
    return best[0],dict(margin=round(b[0],4),gap0=round(s.g.S.gap0,4),**(best[2] if len(best)>2 else {}))
def cont2(s,T,t0,R,it,rounds,tM=.002):
    s.t0=t0;s.src=s.sources()
    for la in (0,.05,.1,.2,.3,.45,.6,.8,1.):
        X=(1-la)*T+la*R;v,o,G=s.full(X,tM)
        if G is not None:
            for q in range(rounds):
                X2,r=optimise(s,X,it,t0,tM)
                if X2 is None: return X,r
                X=X2
            return X,r
    return None,[-9]
if __name__=='__main__':
    seed=int(sys.argv[1]);lim=float(sys.argv[2]);tag=sys.argv[3];src=sys.argv[4]
    v0=pickle.load(open(src,'rb'))['bv'];v=v0 if len(v0)==16 else np.r_[v0[:14],float(sys.argv[5]),np.log(float(sys.argv[6]))]
    t=time.time();print('start',fitness(v,60,.01,3,True),round(time.time()-t,1),flush=True)
    v[7:12]*=float(sys.argv[7]) if len(sys.argv)>7 else 1.;sc=np.r_[np.full(6,.06),.02,np.full(5,.12),.12,.08,.12,.25]
    st=cma(lambda x:fitness(x),v,sc,lim,f'ns2_{tag}.pkl',seed);print('END',st['best'],flush=True)
