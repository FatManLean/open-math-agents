from ds import *
import ds
ST={'T':None,'b':-9}
def fitness(v,it=20,t0=.01,rounds=1,full=False,ret=False):
    try: s=build(v[:16])
    except Exception as ex: return -9.,{}
    if s.g.S.gap0<=0 or s.g.S.gap0>.3: return -8.,{}
    mm=maxmargin(s,3)
    if mm[0]<t0+.003: return -3+mm[0],dict(margin=mm[0])
    R=mm[1][None,:]-mm[1][:,None];rh=1.5*np.exp(-s.ys);s.src=s.sources();s.t0=t0;d=DS(s,28);b=(v[16],v[17]);best=[-9]
    for X0 in ([ST['T']] if ST['T'] is not None else [])+([rh[None,:]-rh[:,None],1.4*(rh[None,:]-rh[:,None]),R] if ST['T'] is None or full else []):
        for la in (0,.05,.15,.3,.5,.75,1.):
            X=(1-la)*X0+la*R;q,o,G=d.solve(X,b,t0,.002)
            if q>-2: break
        T,r=opt(d,X,b,it,t0,.002,rounds)
        if r[0]>best[0]: best=r;bT=T
    if best[0]>ST['b']: ST['b']=best[0];ST['T']=bT
    o=dict(margin=round(mm[0],4),gap0=round(s.g.S.gap0,4),Dc=round(float(s.g.S.Dc),4),**(best[2] if len(best)>2 else {}))
    return (best[0],o,s,d,bT) if ret else (best[0],o)
if __name__=='__main__':
    seed=int(sys.argv[1]);lim=float(sys.argv[2]);tag=sys.argv[3];src=sys.argv[4];b0=eval(sys.argv[5])
    v0=pickle.load(open(src,'rb'))['bv'];v=v0 if len(v0)==18 else np.r_[v0[:14],1.,np.log(2e-4),b0]
    t=time.time();print('start',fitness(v,60,.01,2,True),round(time.time()-t,1),flush=True)
    sc=np.r_[np.full(6,.06),.02,np.full(5,.12),.12,.08,.1,.25,.15,.15]
    st=cma(lambda x:fitness(x),v,sc,lim,f'ns3_{tag}.pkl',seed);print('END',st['best'],flush=True)
