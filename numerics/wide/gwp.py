"""outer loop over the P orbitals (6 parameters of eta_P)"""
from gwo import *
IDX=[12,13,16,17,18,19];SCP=np.array([.1,.1,.1,.1,.1,.1])
def fixval(a):
    v,q,mu=a
    try:
        setup(v);tot=np.zeros(WW.ng);
        # keep eta (total coefficients) fixed: et0 + E xi
        xi=np.zeros(WW.ng);xi[:WW.nx]=WW.E.T@WW.DD@(q['et']-WW.et0) if len(q['et'])==WW.ne else 0;xi[WW.nx:]=q['xi'][WW.nx:];absorb(xi,tot)
    except Exception as ex: print('fixval',ex,flush=True);return None
    c=0;bar=0;jg.T0=T0-.0015
    tt={}
    for i in range(len(YS)):
        r_=jf.PS[i].ev(q['x'],T0-.0015,q['Z'][i],1.,False)
        if r_ is None: return None
        bar+=r_[0];F=jg.facs((i,q['x'],q['Z'][i]))
        for key,M,wt,c_,J in jg.SRC[i]: s_=c_+J@q['om'];tt[key]=tt.get(key,0)+wt*s_@sl.cho_solve(F[M],s_)
    D=.5*WW.et0@WW.DD@WW.et0;cost=sum(sum(l_*jg.wfac(ww,k_) for l_,ww in zip(q['lamb'],jg.WS))*e for k_,e in tt.items());return WW.gap0-D-cost+mu*bar,tot
def reeta(v,q):
    """state for new P: eta fixed in the old density basis (which depends on P): recompute xi"""
    setup(v);xi=np.zeros(WW.ng);xi[:WW.nx]=WW.E.T@WW.DD@(q['et']-WW.et0);xi[WW.nx:]=q['xi'][WW.nx:];return xi
if __name__=='__main__':
    q=pickle.load(open(sys.argv[1],'rb'));out=sys.argv[2];maxt=float(sys.argv[3]);t0=time.time();v=np.array(q['v'])
    if len(v)<20: v=np.r_[v[:16],np.zeros(4)]
    q['v']=v;mu=1e-6;stepl=.5;val=q['value'];print('start',val,flush=True)
    while time.time()-t0<maxt:
        rc=run(q,None,120,mus=((3e-6,2),),show=False);qc=dict(v=v,x=rc[1],Z=rc[2],om=rc[3],lamb=rc[4],xi=rc[5],et=WW.et0.copy());print('centred %+.5f'%rc[0],'%.0fs'%(time.time()-t0),flush=True)
        with Pool(NP,maxtasksperchild=1) as P: R=P.map(fixval,[(v+sg*.005*SCP[j]*np.eye(20)[IDX[j]],qc,1e-6) for j in range(6) for sg in (1,-1)],chunksize=1)
        g=np.array([(R[2*j][0]-R[2*j+1][0])/.01 if R[2*j] and R[2*j+1] else 0. for j in range(6)]);print('ok',sum(x is not None for x in R),'grad',g.round(5),'%.0fs'%(time.time()-t0),flush=True);ok=False
        for h in (1.,.4,.15):
            vn=v.copy();vn[IDX]+=h*stepl*SCP*g/np.linalg.norm(g);qn=dict(qc);qn['v']=vn
            try: qn['xi']=reeta(vn,qc);r=run(qn,None,300,mus=((3e-6,2),(1e-6,2),(3e-7,3)),show=False)
            except Exception as ex: print('fail',ex,flush=True);continue
            if r is None: print('  not restored',h,flush=True);continue
            print('  h %.2f value %+.5f'%(h,r[0]),'%.0fs'%(time.time()-t0),flush=True)
            if r[0]>val+2e-5: ok=True;break
        if ok:
            val=r[0];v=vn;q=dict(v=v,x=r[1],Z=r[2],om=r[3],lamb=r[4],xi=r[5],et=WW.et0.copy(),ys=YS,kn=kn,t=T0,value=val);pickle.dump(q,open(out,'wb'));stepl*=1.5 if h==1 else h*1.3;print('ACCEPT %+.5f'%val,'etaP',v[IDX].round(4),'step %.2f'%stepl,flush=True)
        else:
            stepl*=.2
            if stepl<.02: break
