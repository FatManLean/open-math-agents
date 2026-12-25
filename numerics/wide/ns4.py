"""alternating ascent: inner concave optimisation over T, outer finite-difference gradient in the 18 parameters (T fixed)"""
from ds import *
TAIL=False
def gain(A,k2=.05,x=.2):
    F2=A.F2;D=np.array([0,0,.12,.12,.36,x])*F2;tr=D.sum();d2=((D-D.mean())**2).sum();return (tr/6/(1+d2/(k2*tr)),k2,x*F2)
def mk(v,t0,ny=28):
    s=build(v[:16],nb=(4,)*(LMX[0]+1));s.g.dl=gain(s.g.A);s.src=s.sources();s.t0=t0;d=DS(s,ny)
    if TAIL: d.tail()
    return s,d
def val(v,T,t0,tM=.002,ny=28):
    try: s,d=mk(v,t0,ny)
    except Exception: return -9.
    if not 0<s.g.S.gap0<.4: return -9.
    q,o,_=d.solve(T,(v[16],v[17]),t0,tM,False);return q
def inner(v,T,t0,it,rounds=1,ny=28):
    s,d=mk(v,t0,ny);q,o,_=d.solve(T,(v[16],v[17]),t0,.002,False)
    if q<=-2:
        mm=maxmargin(s,4);R=mm[1][None,:]-mm[1][:,None]
        for la in (.1,.2,.35,.5,.75,1.):
            X=(1-la)*T+la*R;q,o,_=d.solve(X,(v[16],v[17]),t0,.002,False)
            if q>-2: T=X;break
        else: return T,[-9,None,{}],s
    T2,r=opt(d,T,(v[16],v[17]),it,t0,.002,rounds);return T2,r,s
if __name__=='__main__':
    tag,src,t0,lim=sys.argv[1],sys.argv[2],float(sys.argv[3]),float(sys.argv[4]);TAIL=len(sys.argv)>5 and sys.argv[5]=='tail';st=pickle.load(open(src,'rb'))
    if 'T' in st: v,T=st['v'],st['T']
    else:
        v0=st['bv'];v=v0 if len(v0)==18 else np.r_[v0[:14],1.,np.log(2e-4),eval(sys.argv[5])];ys=np.r_[.03,.08,.14,.22,.32,.45,.62,.85,1.15,1.6,2.2,3.,4.2,6.,8.5,12.,18.,28.];rh=1.5*np.exp(-ys);T=1.3*(rh[None,:]-rh[:,None])
    sc=np.r_[np.full(6,.06),.02,np.full(5,.15),.12,.08,.1,.5,.2,.2];tt=time.time();T,r,s=inner(v,T,t0,60,2);f=r[0];print('start %.4f'%f,r[2],round(time.time()-tt),flush=True);lr=.5;H=np.eye(18);gl=None
    while time.time()-tt<lim:
        g=np.zeros(18)
        for i in range(18):
            h=.03*sc[i];x=v.copy();x[i]+=h;fp=val(x,T,t0);x[i]-=2*h;fm=val(x,T,t0)
            if min(fp,fm)<-1.9: g[i]=0
            else: g[i]=(fp-fm)/.06
        gn=np.linalg.norm(g);ok=False
        for q in range(6):
            x=v+lr*sc*g/max(gn,1e-9);T2,r2,s2=inner(x,T,t0,25)
            if r2[0]>f+1e-5: v,T,f,r=x,T2,r2[0],r2;lr=min(lr*1.5,3.);ok=True;break
            lr*=.45
        pickle.dump(dict(v=v,T=T,f=f,t0=t0),open(f'ns4_{tag}.pkl','wb'));print('%4ds f %.5f lr %.3f |g| %.4f'%(time.time()-tt,f,lr,gn),'gap0 %.4f Dc %.4f'%(s2.g.S.gap0,s2.g.S.Dc),{k:v_ for k,v_ in r[2].items()},flush=True)
        if not ok and lr<1e-3:
            T,r,s=inner(v,T,t0,60,2)
            if r[0]>f+1e-5: f=r[0];lr=.2;continue
            break
    print('END',f,v.round(4).tolist())
