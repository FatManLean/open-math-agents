"""world(v): everything that depends on the C-parameters, for the full-fibre scheme"""
import os,sys
os.environ.setdefault('LB','5')
_a=sys.argv;sys.argv=['x','jf_c2.pkl'];import jf,src1,jg;from jg import *
sys.argv=_a
import nf
def setworld(v,lm=4,EXT=(.08,60,10)):
    kq.LMX[0]=lm;ns2.EXT=EXT;nf.NF.WZ=None;k=build(np.asarray(v)[:16],nb=(4,)*(lm+1));k.g.S.Cm=__import__('wx').rebuild(k,k.g.KP);cf_=CF.__new__(CF);C0=k.g.S.Cm;
    # CF uses S.Cm for the P block and the cross terms only (QQ rebuilt from the local form + withKP)
    CF.__init__(cf_,k);jf.cf=cf_;jf.K_=k;jf.G_=k.g;src1.K_=k;src1.S=k.g.S;src1.G_=k.g;jg.K_=k;jg.S=k.g.S;jg.G_=k.g;k.src=k.sources();jg.TY={k_:t_ for kk in k.src for k_,t_,_ in k.src[kk]};jg.WS=k.g.S.Ct.ws
    PS=[jf.YP(y,int(os.environ.get('NN','6'))) for y in YS]
    for s in PS: s.gw=np.minimum(s.w/(s.r+.1),1.)*.3
    jf.PS=PS;src1.PS=PS;jg.PS=PS;jg.SRC=[jg.srcy(i) for i in range(len(YS))];return float(k.g.S.gap0-k.g.S.Dc)
def costfix(x,Z,om,lamb=None,mu=0.):
    """cost and barrier at fixed (x,Z,om)"""
    tot={};bar=0.
    for i in range(len(YS)):
        r_=jf.PS[i].ev(x,T0,Z[i],1.,False)
        if r_ is None: return None
        bar+=r_[0]
        F=jg.facs((i,x,Z[i]))
        for key,M,wt,c,J in jg.SRC[i]: q=c+J@om;tot[key]=tot.get(key,0)+wt*q@sl.cho_solve(F[M],q)
    cs=np.array([sum(jg.wfac(ww,k_)*e for k_,e in tot.items()) for ww in jg.WS]);return cs,bar
def gradtask(a):
    v,j,h,x,Z,om,mu=a;out=[]
    for sg in (1,-1):
        w=v.copy();w[j]+=sg*h
        try: B=setworld(w);r=costfix(x,Z,om)
        except Exception as ex: r=None
        out.append(None if r is None else (B-r[0].max()+mu*r[1],B,r[0].max(),r[1]))
    return j,out
def inner(P,x,Z,om,mu,rounds,lam=1e-3,show=True,B=0.):
    best=None
    for rd in range(rounds):
        b=jg.solveOm(P,x,Z,om);om=b[1];x,Z,lam,dm=jg.newton(P,x,Z,jg.makeR(om,b[2]),mu,4,lam);lam=min(lam,1e-2)
    b=jg.solveOm(P,x,Z,om);return x,Z,b[1],b
SC=np.r_[np.full(6,.06),.01,np.full(5,.12),.08,.05,.03,.5]
if __name__=='__main__':
    src,out=sys.argv[1:3];maxt=float(sys.argv[3]);q=pickle.load(open(src,'rb'));v=np.array(q['v'])[:16];x,Z,om=q['x'],q['Z'],q['om'];mu=float(os.environ.get('MU','2e-6'));t0=time.time();B=setworld(v);print('budget %.4f setup %.1fs'%(B,time.time()-t0),flush=True);H=np.eye(16);gold=None;cur=None;stepl=.15
    with Pool(NP) as P: x,Z,om,b=inner(P,x,Z,om,mu,4)
    cs,bar=costfix(x,Z,om);f=B-cs.max()+mu*bar;print('start value %+.5f obj %.5f'%(B-cs.max(),f),'%.0fs'%(time.time()-t0),flush=True);it=0
    while time.time()-t0<maxt:
        with Pool(NP,maxtasksperchild=4) as P: G=P.map(gradtask,[(v,j,SC[j]*.02,x,Z,om,mu) for j in range(16)],chunksize=1)
        g=np.array([((o[0][0]-o[1][0])/(2*.02) if o[0] and o[1] else 0.) for j,o in G]);g0=g/np.linalg.norm(g)
        if gold is not None:
            yk=-(g-gold);sk=dv/SC
            if sk@yk>1e-12: rh=1/(sk@yk);V_=np.eye(16)-rh*np.outer(sk,yk);H=V_@H@V_.T+rh*np.outer(sk,sk)
        d=H@g if gold is not None else g0*stepl;nn=np.linalg.norm(d);d=d*min(1.,stepl/nn);ok=False
        for h in (1.,.4,.15,.05):
            vn=v+h*d*SC
            try: Bn=setworld(vn)
            except Exception as ex: print('  fail',ex);continue
            r=costfix(x,Z,om)
            if r is None: continue
            with Pool(NP) as P:
                try: xn,Zn,on,b=inner(P,x,Z,om,mu,2)
                except Exception as ex: print('  inner fail',ex);continue
            r=costfix(xn,Zn,on);fn=Bn-r[0].max()+mu*r[1]
            if fn>f+1e-6: ok=True;break
        if not ok: print('no step',np.linalg.norm(g),flush=True);stepl*=.3;H=np.eye(16);gold=None;it+=1;setworld(v)
        else:
            dv=h*d*SC;v=vn;x,Z,om=xn,Zn,on;f=fn;B=Bn;gold=g;stepl=min(stepl*(1.6 if h==1 else 1.),.8) if h>.3 else stepl*.5;it+=1;print('it %d value %+.5f obj %.5f budget %.4f cost %.4f D %.4f |g| %.3f h %.2f %.0fs'%(it,B-r[0].max(),f,B,r[0].max(),jg.S.Dc,np.linalg.norm(g),h,time.time()-t0),flush=True);pickle.dump(dict(v=v,x=x,Z=Z,om=om,ys=YS,kn=kn,t=T0,value=B-r[0].max()),open(out,'wb'))
        if stepl<1e-3: break
