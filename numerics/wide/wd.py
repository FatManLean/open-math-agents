"""world(v): everything that depends on the C-parameters, for the full-fibre scheme"""
import os,sys
os.environ.setdefault('LB','5')
_a=sys.argv;sys.argv=['x','jf_c2.pkl'];import jf,src1,jg;from jg import *
sys.argv=_a
import nf
def setworld(v,lm=4,EXT=(.08,60,10)):
    kq.LMX[0]=lm;ns2.EXT=EXT;nf.NF.WZ=None;k=build(np.asarray(v)[:20],nb=(4,)*(lm+1));k.g.S.Cm=__import__('wx').rebuild(k,k.g.KP);cf_=CF.__new__(CF);C0=k.g.S.Cm;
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
        out.append(None if r is None else B-r[0]+mu*r[1])
    return j,out
def restore(P,x,Z,om,mu):
    """after a change of C: raise t from the feasible value back to T0"""
    T=T0;t=T
    while any(jf.PS[i].ev(x,t,Z[i],1.,False) is None for i in range(len(YS))):
        t-=.002
        if t<T-.06: return None
    if t==T: return x,Z
    lam=1e-3;jt0=jg.T0
    try:
        for q in range(14):
            # one joint step with t free
            jf.LAM[0]=1e-3
            res=P.map(jf.work,[(i,x,t,Z[i],5e-6,True) for i in range(len(YS))],chunksize=1);g0=sum(r_[2] for r_ in res);g0[-1]+=1;H0=sum(r_[3] for r_ in res);H0[np.arange(NT),np.arange(NT)]-=2e-7;val=t+sum(r_[0] for r_ in res)
            for lam in (1e-4,1e-2,1.):
                d,dz,dec=step(res,g0,H0,lam);h=1.
                while h>.05:
                    xn,tn,Zn=x+h*d[:-1],t+h*d[-1],[z+h*q_ for z,q_ in zip(Z,dz)];rn=P.map(jf.work,[(i,xn,tn,Zn[i],5e-6,False) for i in range(len(YS))],chunksize=1)
                    if all(q_ is not None for q_ in rn) and tn+sum(q_[0] for q_ in rn)>=val+.02*h*dec: break
                    h*=.4
                if h>.05: break
            else: return None
            x,t,Z=xn,tn,Zn
            if t>T+.0003: return x,Z
    except Exception as ex: print('  restore',ex)
    return None
def inner(P,x,Z,om,mu,rounds,lam=1e-3,show=True,B=0.):
    best=None
    for rd in range(rounds):
        b=jg.solveOm(P,x,Z,om);om=b[1];x,Z,lam,dm=jg.newton(P,x,Z,jg.makeR(om,b[2]),mu,4,lam);lam=min(lam,1e-2)
    b=jg.solveOm(P,x,Z,om);return x,Z,b[1],b
def main_eval(src,rounds,mu):
    q=pickle.load(open(src,'rb'));v=np.array(q['v'])[:16];x,Z,om=q['x'],q['Z'],q['om'];B=setworld(v)
    with Pool(NP) as P:
        q0=restore(P,x,Z,om,mu)
        if q0 is None: print('not feasible');return
        x,Z,om,b=inner(P,q0[0],q0[1],om,mu,rounds)
    cs,bar=costfix(x,Z,om);print('EVAL',{k_:os.environ.get(k_) for k_ in ('LB','CGAP','T0','NN')},'budget %.4f cost %.5f value %+.5f'%(B,cs.max(),B-cs.max()),flush=True);return x,Z,om,B-cs.max()
SC=np.r_[np.full(6,.06),.01,np.full(5,.12),.08,.05,.03,.5]
if __name__=='__main__':
    src,out=sys.argv[1:3];maxt=float(sys.argv[3]);q=pickle.load(open(src,'rb'));v=np.array(q['v'])[:16];x,Z,om=q['x'],q['Z'],q['om'];mu=float(os.environ.get('MU','2e-6'));t0=time.time();B=setworld(v);print('budget %.4f setup %.1fs'%(B,time.time()-t0),flush=True);H=np.eye(16);gold=None;cur=None;stepl=float(os.environ.get('STEP','.1'))
    with Pool(NP) as P: x,Z,om,b=inner(P,x,Z,om,mu,4)
    cs,bar=costfix(x,Z,om);f=B-cs.max()+mu*bar;print('start value %+.5f obj %.5f'%(B-cs.max(),f),'%.0fs'%(time.time()-t0),flush=True);it=0
    while time.time()-t0<maxt:
        with Pool(NP,maxtasksperchild=4) as P: G=P.map(gradtask,[(v,j,SC[j]*.02,x,Z,om,mu) for j in range(16)],chunksize=1)
        r=costfix(x,Z,om);f0=B-r[0]+mu*r[1];GG=np.zeros((len(f0),16))
        for j,o in G:
            if o[0] is not None and o[1] is not None: GG[:,j]=(o[0]-o[1])/(2*.02)
        # max t s.t. t <= f0_k + GG_k d, |d_j|<=stepl  (SLP), small quadratic curvature by box
        c=np.r_[np.zeros(16),-1.];o=linprog(c,A_ub=np.c_[-GG,np.ones(len(f0))],b_ub=f0,bounds=[(-stepl,stepl)]*16+[(None,None)],method='highs');d=o.x[:16];pred=o.x[-1]-f0.min();ok=False
        for h in (1.,.35,.1):
            vn=v+h*d*SC
            try: Bn=setworld(vn)
            except Exception as ex: print('  fail',ex);continue
            with Pool(NP) as P:
                q0=restore(P,x,Z,om,mu)
                if q0 is None: print('  not restored h %.2f'%h,flush=True);continue
                try: xn,Zn,on,b=inner(P,q0[0],q0[1],om,mu,3)
                except Exception as ex: print('  inner fail',ex);continue
            r=costfix(xn,Zn,on);fn=Bn-r[0].max()+mu*r[1]
            if fn>f+1e-6: ok=True;break
        if not ok: print('no step pred %.5f'%pred,flush=True);stepl*=.3;it+=1;setworld(v)
        else:
            gain_=fn-f;v=vn;x,Z,om=xn,Zn,on;f=fn;B=Bn;stepl=min(stepl*(1.5 if h==1 and gain_>.4*pred else 1. if h==1 else h*1.2),.8);it+=1;print('it %d value %+.5f obj %.5f budget %.4f cost %.4f D %.4f pred %.5f got %.5f h %.2f step %.3f %.0fs'%(it,B-r[0].max(),f,B,r[0].max(),jg.S.Dc,pred,gain_,h,stepl,time.time()-t0),flush=True);pickle.dump(dict(v=v,x=x,Z=Z,om=om,ys=YS,kn=kn,t=T0,value=B-r[0].max()),open(out,'wb'))
        if stepl<1e-3: break
