"""phase 2: joint Newton of the full value (M-problem with elastic shift s) for tau + fields"""
from sj import *
CK='ck_sj2.pkl';FIXT=int(os.environ.get('FIXT','20'));LMAX=7;TM=.002
YYc=[]   # per y: list of (sector index, weight, l, nonzero cols, Ymat[:,nz])
SEC=[];YYM=[]
def prep():
    SS=S.g.S;C=SS.Cm;no=S.no
    for k,(L,cols,E1,E2) in S.sec.items():
        P=SS.Ct.P[k];Hx=S.modH(k,P,P.one(C)-SS.W0[k]);nc=len(cols);inv={(a,c_):j for j,(a,c_) in enumerate(P.ch)}
        for sg in (1,-1):
            Bm=(E1+sg*E2)/np.sqrt(2);PPv=[]
            for j,(a,c_) in enumerate(P.ch):
                if a<2 and c_<2:
                    for i in range(no[a]):
                        for i2 in range(no[c_]):
                            v=np.zeros(P.off[-1]);v[P.off[j]+i*S.sz[c_]+i2]+=1;v[P.off[inv[(c_,a)]]+i2*S.sz[a]+i]+=sg*(-1)**(a+c_-L);nn=np.linalg.norm(v)
                            if nn>1e-9: PPv.append(v/nn)
            if PPv: u,sv,_=np.linalg.svd(np.array(PPv).T,full_matrices=False);PPv=u[:,sv>1e-6]
            else: PPv=np.zeros((P.off[-1],0))
            HA=PPv.T@Hx@PPv;LA=Bm.T@Hx@PPv;H=np.block([[HA,LA.T],[LA,Bm.T@Hx@Bm-TM*np.eye(nc)]]);src=[]
            for key,ty,yv in S.k.src[k]:
                yy=np.r_[PPv.T@yv,Bm.T@yv]
                if np.abs(yy).max()>1e-12: src.append((key,ty,yy))
            SEC.append(dict(k=k,sg=sg,H=H,np=PPv.shape[1],src=src,nc=nc))
    for iy in range(S.ny):
        b=S.b[iy];w=b.Q.w;out=[];MM=[];si=0
        for k,(L,cols,E1,E2) in S.sec.items():
            qa=np.array([q for *_,q in cols]);ca=np.array([c_ for _,_,c_,_,_ in cols]);aa=np.array([a for _,a,_,_,_ in cols]);ia=np.array([i for *_,i,_ in cols]);uy=np.array([S.Uy[c_][no[c_]+q][iy] if c_<=S.lm else np.interp(S.y[iy],S.Q.r,S.Q.U[c_][no[c_]+q]) for c_,q in zip(ca,qa)])
            for sg in (1,-1):
                for M in range(L+1):
                    fa,ga=S.amp[k][M];f=fa*uy;g=-sg*ga*np.array([S.cy[a][i,iy] for a,i in zip(aa,ia)]);wt=S.wy[iy]*(1 if M==0 else 2)
                    for l in range(M,LMAX+1):
                        U=S.UG(b,l)[0];Y=np.zeros((U.shape[0],len(cols)))
                        for a in (0,1):
                            if (M,a,l) in b.VF:
                                for i in range(no[a]):
                                    m1=(aa==a)&(ia==i)&(f!=0)
                                    if m1.any(): Y[:,m1]+=np.outer(U@(w*b.VF[M,a,l][i]),f[m1])
                        m2=(ca==l)&(g!=0)
                        if m2.any(): Y[:,m2]+=(U@(b.gl[l][[no[l]+q for q in qa[m2]]]*w).T)*g[m2]
                        nz=np.where(np.abs(Y).max(0)>0)[0]
                        if len(nz): out.append((si,wt,l,nz,Y[:,nz].astype(np.float32)));MM.append(M)
                si+=1
        YYc.append(out);YYM.append(MM)
def zblock(a):
    iy,x,z,ep,t0=a;b=S.b[iy];q=QS[iy];hy=S.Hy[:,iy];tv=(unp(x)@hy)@HT[iy];W,L=q.W(z,ep,False);b.ur=S.f.U(np.maximum(b.rq,1e-6));b.ur[0]=0.;F={};out={}
    for si,wt,l,nz,Y in YYc[iy]:
        if l not in F:
            try: F[l]=np.linalg.cholesky(S.Tl(iy,l,tv,L[0],L[1],W+t0))
            except np.linalg.LinAlgError: return None
        X=sl.solve_triangular(F[l],Y.astype(float),lower=True);G=wt*(X.T@X)
        if si not in out: out[si]=np.zeros((SEC[si]['nc'],)*2)
        out[si][np.ix_(nz,nz)]+=G
    return out
def rblock(a):
    iy,facs=a;b=S.b[iy];R={}
    for si,wt,l,nz,Y in YYc[iy]: R.setdefault(l,[]).append(np.sqrt(wt)*(Y.astype(float)@facs[si][nz]))
    out=[None]*(LMAX+1)
    for l,v in R.items():
        A=np.hstack(v);u,s_,_=np.linalg.svd(A,full_matrices=False);k=max(1,int((s_**2>1e-7*(s_**2).sum()).sum()));out[l]=u[:,:k]*s_[:k]
    return out
def mvalue(P,x,Z,ep,t0,s,mu2,want=True):
    B=P.map(zblock,[(iy,x,Z[iy],ep,t0) for iy in range(S.ny)],chunksize=2)
    if any(b is None for b in B): return None
    fac=[];lows={};q={};zs=[]
    for si,sc in enumerate(SEC):
        n0=sc['np'];H=sc['H'].copy();H[n0:,n0:]-=sum(b[si] for b in B if si in b);H+=s*np.eye(len(H));e,u=np.linalg.eigh(H);lows[sc['k'],sc['sg']]=float(e[0]-s)
        if e[0]<=0: return None
        zs.append((e,u))
        for key,ty,yy in sc['src']: c=u.T@yy;q.setdefault(key,[ty,0.]);q[key][1]+=float((c*c/e).sum())
    ws=S.g.S.Ct.ws;cs=[.5*sum(xx if t_=='fix' else ww[key]*xx for key,(t_,xx) in q.items()) for ww in ws];iw=int(np.argmax(cs));ww=ws[iw];val=float(S.g.S.gap0-S.g.S.Dc-cs[iw]);bar=mu2*sum(np.log(e).sum() for e,_ in zs)
    if not want: return val,bar,lows,None
    for si,sc in enumerate(SEC):
        e,u=zs[si];n0=sc['np'];cols=[np.sqrt(mu2/e)*u]
        for key,ty,yy in sc['src']: cols.append((np.sqrt(.5*(1. if ty=='fix' else ww[key]))*(u@((u.T@yy)/e)))[:,None])
        fac.append(np.hstack(cols)[n0:])
    R=P.map(rblock,[(iy,fac) for iy in range(S.ny)],chunksize=2);return val,bar,lows,R
def phase2(P,x,Z,t0,s,mu,mu2,ep,its,tstart,maxt,smin=0.):
    lms=range(0,LMAX+1);hist=[]
    for it in range(its):
        mv=mvalue(P,x,Z,ep,t0,s,mu2);val,bar,lows,R=mv;res=total(P,x,t0,Z,R,mu,ep,True,lms);v=val+bar+sum(r_[0] for r_ in res);g0=sum(r_[2] for r_ in res);H0=sum(r_[3] for r_ in res);fx=it<FIXT
        if fx: H0=H0-1e6*np.eye(NT+1);g0=g0*0
        d,dz,dec=step(res,g0,H0,True);h=1.
        while h>1e-7:
            xn,Zn=x+h*d[:-1],[z+h*q for z,q in zip(Z,dz)];rn=total(P,xn,t0,Zn,None,mu,ep,False,lms)
            if all(q is not None for q in rn):
                mn=mvalue(P,xn,Zn,ep,t0,s,mu2,False)
                if mn is not None and mn[0]+mn[1]+sum(q[0] for q in rn)>=v+.02*h*dec: break
            h*=.4
        else:
            if LAM[0]>1e2: print('  no step');break
            LAM[0]*=50;continue
        adapt(h);x,Z=xn,Zn;print('lam %.0e'%LAM[0],'ph2 s %.3g mu %.0e it %d val %.4f low %.4f dec/mu %.3g h %.2g %.0fs'%(s,mu,it,mn[0],min(mn[2].values()),dec/mu,h,time.time()-tstart),flush=True);hist.append(mn[0]);ml=min(mn[2].values())
        if it%10==9: pickle.dump((x,s,Z),open(CK,'wb'))
        if s>smin: s=max(smin,min(s,-ml+max(.002,.3*(s+ml))) if ml<0 else smin)
        if time.time()-tstart>maxt or dec<3*mu: break
    return x,Z,s,mn
if __name__=='__main__':
    inn,out=sys.argv[1:3];mu,mu2=float(sys.argv[3]),float(sys.argv[4]);maxt=float(sys.argv[5]);T0=.002;EP=float(os.environ.get('EP','.001'));t0=time.time();prep();print('prep %.0fs'%(time.time()-t0),flush=True);x,s,Z=pickle.load(open(inn,'rb'));s=float(sys.argv[6]) if len(sys.argv)>6 else s
    with Pool(2) as P:
        while mvalue(P,x,Z,EP,T0,s,mu2,False) is None: s=max(s,.01)*1.6;LAM[0]=1e-2
        print('start shift',s,flush=True);x,Z,s,mn=phase2(P,x,Z,T0,s,mu,mu2,EP,400,time.time(),maxt);pickle.dump((x,s,Z),open(out,'wb'));print('END s %.4g'%s,mn[:3]);np.set_printoptions(suppress=True,linewidth=200)
