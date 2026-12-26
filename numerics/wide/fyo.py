"""optimiser for fy.py: only global variables (tau, eta, mu, shift, chi's) + Omega alternating"""
import fy;from fy import *
from multiprocessing import Pool
T0=float(os.environ.get('T0','.002'));NW=N*N;WTT=[0.]
def facsF(i,x,t):
    s=jf.PS[i];out={}
    for m in (0,1,2):
        M,g=s.T(m,x@s.D4,t)
        if M is None: return None
        out[m]=sl.cho_factor(M)
    return out
def quadF(a):
    i,x=a;F=facsF(i,x,T0);s=jf.PS[i];out={}
    if F is None: return None
    for key,M,wt,c,J in jg.SRC[i]:
        J=J.dense();c_=solveT(s,None,M,c);J_=solveT(s,None,M,J);X=sl.cho_solve(F[M],np.c_[c_,J_]);q=out.setdefault(key,[0.,np.zeros(NW),np.zeros((NW,NW))]);q[0]+=wt*c_@X[:,0];q[1]+=wt*(J_.T@X[:,0]);q[2]+=wt*(J_.T@X[:,1:])
    return out
def solveOmF(P,x,om,reg=1e-6):
    Qs=P.map(quadF,[(i,x) for i in range(len(YS))],chunksize=1);keys=set(k_ for q in Qs for k_ in q);T={k_:[sum(q[k_][j] for q in Qs if k_ in q) for j in range(3)] for k_ in keys};val=lambda o:{k_:t_[0]+2*t_[1]@o+o@t_[2]@o for k_,t_ in T.items()};WS=jg.WS;lamb=np.ones(len(WS))/len(WS);best=(9,om,None)
    for q in range(40):
        ev_=val(om);cs=np.array([sum(jg.wfac(ww,k_)*e for k_,e in ev_.items()) for ww in WS])
        if cs.max()<best[0]: best=(cs.max(),om.copy(),lamb.copy(),cs,ev_)
        lamb=lamb*np.exp((cs-cs.max())*(300./(1+q/8)));lamb/=lamb.sum();W_={k_:sum(l_*jg.wfac(ww,k_) for l_,ww in zip(lamb,WS)) for k_ in keys};A=sum(W_[k_]*T[k_][2] for k_ in keys)+reg*np.eye(NW);b=sum(W_[k_]*T[k_][1] for k_ in keys);om=-np.linalg.solve(A,b)
    return best
def globF(xg):
    xi=xg[NT:];W=WW;e=W.et0+W.E@xi[:W.nx];v=.5*e@W.DD@e+1e-7*(xg[:NT]**2).sum()+5e-10*(xi**2).sum()-WTT[0]*xi[W.nx+1]
    g=np.zeros(len(xg));g[:NT]=2e-7*xg[:NT];g[NT:NT+W.nx]=W.E.T@(W.DD@e);g[NT:]+=1e-9*xi;g[NT+W.nx+1]-=WTT[0];H=np.zeros((len(xg),)*2);ii=np.arange(NT);H[ii,ii]=2e-7;ii=np.arange(NT,NT+W.nx);H[NT:NT+W.nx,NT:NT+W.nx]=W.E.T@W.DD@W.E;ii=np.arange(NT,len(xg));H[ii,ii]+=1e-9
    if WTT[0]==0: H[NT+W.nx+1,NT+W.nx+1]+=1e9
    return v,g,H
def totF(P,xg,om,lamb,mu,der): return P.map(ev,[(i,xg,om,lamb,mu,T0,der) for i in ORD],chunksize=1)
ORD=sorted(range(len(YS)),key=lambda i:-LYF(YS[i]))
def newtonF(P,xg,om,lamb,mu,its,lam):
    dec=9;NG=len(xg)
    for it in range(its):
        res=totF(P,xg,om,lamb,mu,True)
        if any(r is None for r in res): return xg,1e4,9e9
        vg,gg,Hg=globF(xg);val=sum(r[0] for r in res)-vg;g=sum(r[2] for r in res)-gg;H=sum(r[3] for r in res)-Hg;sc=np.sqrt(np.abs(np.diag(H)))+1e-12
        while True:
            A=-H/np.outer(sc,sc)+lam*np.eye(NG);d=np.linalg.solve(A,g/sc)/sc;dec=g@d;h=1.
            while h>2e-3:
                xn=xg+h*d;rn=totF(P,xn,om,lamb,mu,False)
                if all(q is not None for q in rn) and sum(q[0] for q in rn)-globF(xn)[0]>=val+.05*h*dec: break
                h*=.35
            else:
                if lam>1e4: return xg,lam,dec/mu
                lam=max(lam*15,1e-7);continue
            break
        vn=sum(q[0] for q in rn)-globF(xn)[0]
        while dec>2*mu and h>1e-3:            # keep away from the boundary: take the shorter step when it is better
            x2=xg+.5*h*d;r2=totF(P,x2,om,lamb,mu,False);v2=sum(q[0] for q in r2)-globF(x2)[0]
            if v2<=vn: break
            h*=.5;xn=x2;vn=v2
        lam=min(lam*3,1e4) if h<.13 else max(lam/6,1e-10) if h>.9 else lam;xg=xn;print('   it %d t+ %.5f val %.6f dec/mu %.2f h %.3f lam %.0e'%(it,xg[NT+WW.nx+1],val,dec/mu,h,lam),flush=True)
        if dec<2*mu and lam<.05: break
    return xg,lam,dec/mu
def saveF(out,v,x,om,lamb,tot,val): pickle.dump(dict(v=v,x=x,om=om,lamb=lamb,xi=tot,et=WW.et0,ys=YS,kn=kn,t=T0,value=val,E=WW.E,ez=WW.ez,nx=WW.nx),open(out,'wb'))
def runF(q,out,maxt,mus=((3e-6,3),(1e-6,4),(3e-7,60)),its=3):
    mkworld(q['v']);x=q['x'].copy();om=q['om'];tot=np.zeros(WW.ng);t0=time.time()
    if 'ez' in q or 'sh' in q: xi_=np.zeros(WW.ng);xi_[:len(q['xi'])]=q['xi'];absorbF(xi_,tot)
    lam=1e-3;lam1=np.ones(len(jg.WS))/len(jg.WS);sh=0.;i1=WW.nx+1
    def feas():
        with Pool(NP) as P: return [ev_ is None for ev_ in P.map(ev,[(i,np.r_[x,np.zeros(WW.ng)],om,lam1,1e-6,T0,False) for i in range(len(YS))],chunksize=1)]
    while True:
        f=feas()
        if not any(f): break
        d=np.zeros(WW.ng);dd=-.01 if sh>-.1 else -.05;d[i1]=dd;absorbF(d,np.zeros(WW.ng));sh+=dd;print('shift %.3f infeasible at'%sh,sum(f),'of',len(f),flush=True)
        if sh<-1.5: return None
    WTT[0]=30. if sh<0 else 0.;mu1=float(os.environ.get('MU1','2e-5'));k1=0
    while sh<0:
        with Pool(NP) as P: xg,lam,dm=newtonF(P,np.r_[x,np.zeros(WW.ng)],om,lam1,mu1,6,lam)
        lam=min(lam,1e-3);x=xg[:NT].copy();xi=xg[NT:].copy();t_=xi[i1];k1+=1
        if sh+t_>=0: t_=-sh
        absorbF(xi*(np.arange(WW.ng)!=i1),tot);d=np.zeros(WW.ng);d[i1]=t_;absorbF(d,np.zeros(WW.ng));sh+=t_;print('  phase1 shift %.5f dm %.1f lam %.0e %.0fs %s'%(sh,dm,lam,time.time()-t0,time.strftime('%H:%M')),flush=True);pickle.dump(dict(v=q['v'],x=x,om=om,xi=tot,sh=sh),open(out+'.p1','wb'))
        if dm<8: mu1=max(mu1*.3,5e-7)
        if time.time()-t0>maxt or k1>40: return None
    WTT[0]=0.;last=None
    for mu,rounds in mus:
        for rd in range(rounds):
            with Pool(NP) as P:
                b=solveOmF(P,x,om);om,lamb=b[1],b[2];D=.5*WW.et0@WW.DD@WW.et0;val=WW.gap0-D-b[0];print('mu %.0e rd %d cost %.5f D %.4f value %+.5f'%(mu,rd,b[0],D,val),'lam %.0e %.0fs %s'%(lam,time.time()-t0,time.strftime('%H:%M')),{k_:round(float(e),4) for k_,e in b[4].items()} if rd%4==0 else '',flush=True);saveF(out,q['v'],x,om,lamb,tot,val)
                if time.time()-t0>maxt or (last is not None and mu==mus[-1][0] and abs(val-last)<1.5e-5): return val
                last=val;xg,lam,dm=newtonF(P,np.r_[x,np.zeros(WW.ng)],om,lamb,mu,its,lam);lam=min(lam,1e-2);x=xg[:NT].copy()
            absorbF(xg[NT:],tot)
    return val
if __name__=='__main__': print('END',runF(pickle.load(open(sys.argv[1],'rb')),sys.argv[2],float(sys.argv[3])))
