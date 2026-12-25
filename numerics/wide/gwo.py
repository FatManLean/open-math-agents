from gw import *
def absorb(xi,tot):
    W=WW
    if np.abs(xi).max()==0: return
    for i,s in enumerate(jf.PS):
        Y=W.ys[i];v=sum(xi[g]*Y.dT[g][2] for g in range(W.nl));s.UR=s.UR+v
        for l in range(len(s.b.Cl)):
            if l==0: s.b.Cl[0]=s.b.Cl[0]+sum(xi[g]*Y.dT[g][0] for g in range(W.ng))
            elif l==1: s.b.Cl[1]=s.b.Cl[1]+sum(xi[g]*Y.dT[g][1] for g in range(W.nl))
            else: s.b.Cl[l]=s.b.Cl[l]+(s.U*(v*s.w))@s.U.T
        new=[]
        for key,M,wt,c,J in jg.SRC[i]:
            dc=sum(xi[g]*Y.dS[g][key,M][0] for g in range(W.nx) if (key,M) in Y.dS[g]);dJ=J
            for g in range(W.nx):
                if (key,M) in Y.dS[g] and xi[g]!=0: dJ=dJ+Y.dS[g][key,M][1].scale(xi[g])
            new.append((key,M,wt,c+dc,dJ))
        jg.SRC[i]=new
    W.et0=W.et0+W.E@xi[:W.nx];tot+=xi
def totg(P,xg,Z,om,lamb,mu,der): return P.map(evy,[(i,xg,Z[i],om,lamb,mu,der) for i in range(len(YS))],chunksize=1)
def newtonG(P,xg,Z,om,lamb,mu,its,lam,fast=False):
    dec=9
    for it in range(its):
        res=totg(P,xg,Z,om,lamb,mu,True);D,gD=glob(xg);val=sum(r[0] for r in res)-D-1e-7*(xg[:NT]**2).sum();g=sum(r[2] for r in res)+gD;H=sum(r[3] for r in res);g[:NT]-=2e-7*xg[:NT];ii=np.arange(NT);H[ii,ii]-=2e-7;ii=np.arange(NT,NT+WW.nx);H[ii,ii]-=1.;ii=np.arange(NT,NT+WW.ng);H[ii,ii]-=1e-9;H[NT+WW.nx+1,NT+WW.nx+1]-=0. if WT[0] else 1e9;rs=[(r[0],r[1],0,0,r[4],r[5],r[6]) for r in res]
        while True:
            d,dz,dec=step(rs,g,H,lam);h=1.
            while h>2e-3:
                xn,Zn=xg+h*d,[z+h*q for z,q in zip(Z,dz)];rn=totg(P,xn,Zn,om,lamb,mu,False)
                if all(q is not None for q in rn) and sum(q[0] for q in rn)-glob(xn)[0]-1e-7*(xn[:NT]**2).sum()>=val+.05*h*dec: break
                h*=.35
            else:
                if lam>1e4: return xg,Z,lam,dec/mu
                lam=max(lam*15,1e-7);continue
            break
        lam=min(lam*3,1e4) if h<.13 else max(lam/6,1e-10) if h>.9 else lam;xg,Z=xn,Zn
        if dec<2*mu and lam<.05: break
    return xg,Z,lam,dec/mu
def save(out,v,x,Z,om,lamb,tot,val): pickle.dump(dict(v=v,x=x,Z=Z,om=om,lamb=lamb,xi=tot,et=WW.et0,ys=YS,kn=kn,t=T0,value=val),open(out,'wb'))
def run(q,out,maxt,mus=((3e-6,3),(1e-6,4),(3e-7,60)),show=True,its=3):
    setup(q['v']);x,Z,om=q['x'].copy(),q['Z'],q['om'];tot=np.zeros(WW.ng);t0=time.time()
    if 'xi' in q:
        xi0=np.zeros(WW.ng);xo=q['xi'];nx=WW.nx;xi0[:nx+1]=xo[:nx+1]
        if not PHIL: xi0[nx+2:]=xo[-2*NPHI:]
        absorb(xi0,tot)
    lam=1e-3;last=None
    if FIXAL:
        Z=[z.copy() for z in Z]
        for s,z in zip(jf.PS,Z):
            nk=s.nk
            if abs(z[nk+s.i0]-1)>1e-9:
                k=s.k;y=s.y;bmp=np.maximum(0,1-np.abs(np.log(k/y))/.45);z[nk:2*nk]=np.maximum(z[nk:2*nk],bmp);z[nk+s.i0]=1.;a=np.maximum(z[:nk],.35*bmp*np.minimum(1.,k/1.));z[:nk]=a;z[2*nk:]=np.minimum(z[2*nk:],.97-a);z[2*nk:]=np.maximum(z[2*nk:],.002)
    Z=[z.copy() for z in Z]
    for i,s in enumerate(jf.PS):
        for q_ in range(12):
            r_=evy((i,np.r_[x,np.zeros(WW.ng)],Z[i],om,np.ones(len(jg.WS))/len(jg.WS),1e-6,False)) if False else s.O(np.r_[np.einsum('ajr,j->ar',s.D,Z[i])[:4],[x@s.D4]],T0-.03)
            if r_ is not None and s.g_[0].min()>.025: break
            nk=s.nk;hk=(s.L+1)*(s.L+2)/(2*s.k**2);op=np.clip(np.abs(1-Z[i][nk:2*nk])/np.sqrt(8*hk),.02,.97-Z[i][:nk]);Z[i][2*nk:]=.5*Z[i][2*nk:]+.5*op
    # phase 1: if t=T0 is not feasible shift C by -t0 and raise the shift
    sh=0.
    while any(evy((i,np.r_[x,np.zeros(WW.ng)],Z[i],om,np.ones(len(jg.WS))/len(jg.WS),1e-6,False)) is None for i in range(len(YS))):
        d=np.zeros(WW.ng);d[WW.nx+1]=-.004;absorb(d,np.zeros(WW.ng));sh-=.004
        if sh<-.3: print('no start');return None
    if show and sh<0: print('phase 1 from shift',sh,flush=True)
    WT[0]=30. if sh<0 else 0.;mu1=float(os.environ.get('MU1','8e-6'));k1=0
    while sh<0:
        lamb=np.ones(len(jg.WS))/len(jg.WS)
        with Pool(NP) as P:
            xg,Z,lam,dm=newtonG(P,np.r_[x,np.zeros(WW.ng)],Z,om,lamb,mu1,8,lam);lam=min(lam,1e-3);x=xg[:NT].copy();xi=xg[NT:].copy();t_=xi[WW.nx+1];k1+=1
        if sh+t_>=0: xi[WW.nx+1]=-sh;t_=-sh        # stop exactly at t=T0
        absorb(xi*(np.arange(WW.ng)!=WW.nx+1),tot);d=np.zeros(WW.ng);d[WW.nx+1]=t_;absorb(d,np.zeros(WW.ng));sh+=t_
        if show: print('  phase1 shift %.5f dm %.1f lam %.0e %.0fs'%(sh,dm,lam,time.time()-t0),flush=True)
        if dm<8: mu1=max(mu1*.3,5e-7)
        if time.time()-t0>maxt or k1>40: return None
    WT[0]=0.
    for mu,rounds in mus:
        for rd in range(rounds):
            with Pool(NP) as P:
                b=jg.solveOm(P,x,Z,om);om,lamb=b[1],b[2];D=.5*WW.et0@WW.DD@WW.et0;val=WW.gap0-D-b[0];dm=0
                if show: print('mu %.0e rd %d cost %.5f D %.4f value %+.5f'%(mu,rd,b[0],D,val),'lam %.0e %.0fs'%(lam,time.time()-t0),flush=True)
                if out: save(out,q['v'],x,Z,om,lamb,tot,val)
                if time.time()-t0>maxt or (last is not None and mu==mus[-1][0] and abs(val-last)<1.5e-5): return val,x,Z,om,lamb,tot
                last=val;xg,Z,lam,dm=newtonG(P,np.r_[x,np.zeros(WW.ng)],Z,om,lamb,mu,its,lam);lam=min(lam,1e-2);x=xg[:NT].copy()
            absorb(xg[NT:],tot)
    return val,x,Z,om,lamb,tot
if __name__=='__main__':
    run(pickle.load(open(sys.argv[1],'rb')),sys.argv[2],float(sys.argv[3]))
