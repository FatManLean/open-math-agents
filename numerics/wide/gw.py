"""fixed P: concave maximisation in ALL linear variables: tau, xi=(eta corrections, mu, C_1sQ, C_2sQ corrections), local fields; Omega alternates.
value = gap0 - 1/2 eta DD eta - cost"""
import os,sys
os.environ.setdefault('LB','5')
_a=sys.argv;sys.argv=['x','jf_c2.pkl'];import wd,jf,src1,jg;from wd import *
sys.argv=_a
PHIL=os.environ.get('PHI','')=='loc';NPHI=0 if PHIL else 10;FIXAL=int(os.environ.get('FIXAL','0'))
class World: pass
WW=World()
def setup(v):
    v=np.array(v)[:20].copy();v[14]=1.;v[15]=-14.;B0=setworld(v);k=jg.K_;S=jg.S;A=k.g.A;r=A.r;nz=lambda f:f/f.sum();W=WW;W.v=v;W.k=k
    # density basis: the 6 old ones + shells
    dens=list(S.Ct.DB)+[nz((r**2*np.exp(-2*z*r)*A.sw)**1*A.sw) for z in (.45,.7,1.1,1.8,3.,5.5,10.)]+[nz(r**4*np.exp(-2*z*r)*A.sw**2) for z in (.7,1.3,2.4)]
    pot=[A.Y(0,f) for f in dens];DD=np.array([[f@y for y in pot] for f in dens]);W.ne=len(dens);W.DD=.5*(DD+DD.T);W.et0=np.r_[v[:6],np.zeros(W.ne-6)];W.gap0=float(S.gap0);W.Vj=pot
    # orthogonalise the correction directions in the DD metric: keep well conditioned combinations
    e,u=np.linalg.eigh(W.DD);kp=e>1e-7*e.max();W.E=u[:,kp]/np.sqrt(e[kp]);W.nx=W.E.shape[1]      # eta = et0 + E xi_eta ; D = 1/2|..|^2
    W.VE=[sum(c*p_ for c,p_ in zip(col,pot)) for col in W.E.T]
    rg=np.r_[0,r];from scipy.interpolate import CubicSpline
    W.sp=[CubicSpline(rg,np.r_[y[0]+(y[0]-y[1])*r[0]/(r[1]-r[0]),y]) for y in W.VE];W.rm=r[-1]
    W.chi=[(lambda rr,z=z:rr*np.exp(-z*rr)) for z in np.geomspace(.35,14.,NPHI//2)]+[(lambda rr,z=z:rr**2*np.exp(-z*rr)) for z in np.geomspace(.5,9.,NPHI-NPHI//2)]
    W.nl=W.nx+2;W.ng=W.nx+2+2*NPHI;W.G=NT+W.ng;cf_=jf.cf;b=A.bas;iv=S.jp
    # matrix elements of the potentials on P
    PS_=A.S;pp=A.p;W.Voo=[(PS_*y[:,None]).T@PS_ for y in W.VE];W.Vpp=[float((pp*pp)@y) for y in W.VE]
    # source derivatives in the global basis
    W.dsrc=[]
    Vb0=[x.copy() for x in S.Vb];Fb0=[x.copy() for x in S.Fb];m00=S.m0.copy()
    base=k.sources();lm=len(S.Vb)
    for y in W.VE:
        dV=[(b[l]*y[:,None]).T@b[l] for l in range(lm)];S.Vb=[a_+d_ for a_,d_ in zip(Vb0,dV)];S.m0=m00-dV[1][k.no[1]:,iv];s2=k.sources();W.dsrc.append({key:(ty,y2-y1) for kk in base for (key,ty,y1),(_,_,y2) in zip(base[kk],s2[kk])})
    S.Vb=Vb0;S.m0=m00;W.ys=[None]*len(YS);W.src0=k.src
    for i,s in enumerate(jf.PS): prep_y(i,s)
    return W
def prep_y(i,s):
    W=WW;k=W.k;cf_=jf.cf;b=s.b;r,w=b.Q.r,b.Q.w;n=s.n;Y=World();s.i0=int(np.argmin(abs(s.k-s.y)));U=b.FU;Y.j=np.argmax(np.abs(U),0);Y.q=U[Y.j,np.arange(len(r))];rr=np.minimum(r,W.rm);far=np.where(r>W.rm,W.rm/r,1.)
    V=[sp(rr)*far for sp in W.sp];P={l:np.array([U@(w*np.interp(r,cf_.rg,p)) for p in cf_.pf[l]]) for l in (0,1)}
    N={l:np.linalg.inv(P[l]@P[l].T) for l in P};Q={l:np.eye(n)-P[l].T@N[l]@P[l] for l in P};Y.dT=[]      # list over g of dict l->matrix (l=0,1) and local potential for l>=2
    for jx,vv in enumerate(V):
        X=(U*(vv*w))@U.T;d0=-Q[0]@X@Q[0]+P[0].T@(W.Voo[jx]-2*W.Vpp[jx]*np.eye(2))@P[0]
        if PHIL: c0_=Q[0]@X@P[0].T;d0=d0-c0_@P[0]-P[0].T@c0_.T
        c=Q[1]@X@P[1].T;d1=-Q[1]@X@Q[1]+W.Vpp[jx]*P[1].T@P[1]-c@P[1]-P[1].T@c.T;Y.dT.append((d0,d1,-vv))
    Y.dT.append((Q[0]+P[0].T@P[0],Q[1]-P[1].T@P[1],np.ones_like(r)))
    Y.dT.append((-np.eye(n),-np.eye(n),-np.ones_like(r)))
    for a in range(2):
        for ch in W.chi: f=Q[0]@(U@(w*ch(r)));f=f/(np.linalg.norm(f) if os.environ.get("OLDN") else 1.);o=np.outer(f,P[0][a]);Y.dT.append((o+o.T,None,None))
    W.ys[i]=Y
    # source derivatives
    sv=k.src;Y.dS=[]
    for jx in range(W.nx):
        k.src={kk:[(key,ty,W.dsrc[jx][key][1]) for key,ty,_ in sv[kk]] for kk in sv};Y.dS.append({(key,M):(c,J) for key,M,wt,c,J in jg.srcy(i)})
    k.src=sv
def dTfull(Y,s,ls,g):
    """block-diagonal matrix of generator g on channels ls -> list of blocks"""
    d0,d1,v2=Y.dT[g];U=s.U;w=s.w;out=[]
    for l in ls: out.append(d0 if l==0 else d1 if l==1 else None if v2 is None else (U*(v2*w))@U.T)
    return out
def evy(a):
    """returns val, cost, gG, HG, gz, Hz, HzG"""
    i,xg,z,om,lamb,mu,der=a;W=WW;s=jf.PS[i];Y=W.ys[i];nk=s.nk;n,nc=s.n,s.nc;w=s.w;x=xg[:NT];xi=xg[NT:];ng=W.ng;a_,al_,b_=z[:nk],z[nk:2*nk],z[2*nk:];c1,c2,c3=a_-1e-3,b_-1e-3,.995-a_-b_;t=T0
    if min(c1.min(),c2.min(),c3.min())<=0: return None
    p=np.einsum('ajr,j->ar',s.D,z);p[4]=x@s.D4
    # the local potential corrections (eta, mu) enter the tail gap as well
    vloc=sum(xi[g]*Y.dT[g][2] for g in range(W.nl));p4=p.copy();p4[4]=p[4]+vloc;R=s.O(p4,t)
    if R is None: return None
    val=mu*(np.log(c1).sum()+np.log(c2).sum()+np.log(c3).sum())-1e-8*(z**2).sum()+mu*(np.log(s.g_[0])*s.gw).sum();gw_=s.g_[0].copy()
    act=[g for g in range(ng)]
    def buildM(ls,pot):
        M=np.zeros((n*len(ls),)*2);TT=(s.U*((p[4]-t)*w))@s.U.T
        for q,l in enumerate(ls):
            o=slice(q*n,(q+1)*n);M[o,o]+=(s.b.Cl[l] if l<6 else s.b.Cl[5]+(s.U*((l*(l+1)-30)/(2*s.r**2)*w))@s.U.T)+TT
            if l==0: M[o,o]+=sum(xi[g]*Y.dT[g][0] for g in range(ng))
            elif l==1: M[o,o]+=sum(xi[g]*Y.dT[g][1] for g in range(W.nl))
            else: M[o,o]+=(s.U*(vloc*w))@s.U.T
        return M
    M=buildM(s.ls,None);K=.5*(s.G*(p[0]*w))@s.G.T
    for q in range(nc):
        M[q*n:(q+1)*n,q*n:(q+1)*n]-=K
        for q2 in range(nc): M[q*n:(q+1)*n,q2*n:(q2+1)*n]-=(s.U*(R[q,q2]*w))@s.U.T
    try: Lc=np.linalg.cholesky(M)
    except np.linalg.LinAlgError: return None
    val+=mu*2*np.log(np.diag(Lc)).sum();cost=0.
    # sources
    Sv={0:[],1:[],2:[]};dSv={0:[],1:[],2:[]}
    for key,M_,wt,c,J in jg.SRC[i]:
        f=sum(l_*jg.wfac(ww,key) for l_,ww in zip(lamb,jg.WS))
        if f<=0: continue
        f=np.sqrt(f*wt);dl=[(d[key,M_][0]+d[key,M_][1]@om) if (key,M_) in d else np.zeros(len(c)) for d in Y.dS];dl=f*np.array(dl).T;Sv[M_].append(f*(c+J@om)+dl@xi[:W.nx]);dSv[M_].append(dl)
    Lm={0:Lc}
    for M_ in (1,2):
        if not Sv[M_]: continue
        ls=list(range(M_,5));H=buildM(ls,None);y=s.y;r=s.r;lo=np.minimum(r,y);hi=np.maximum(r,y)
        for q,l in enumerate(ls):
            for q2,l2 in enumerate(ls):
                v_=.5*sum(ckc(l,k_,l2,M_)*lo**k_/hi**(k_+1) for k_ in range(abs(l-l2),l+l2+1,2));H[q*n:(q+1)*n,q2*n:(q2+1)*n]-=(s.U*(v_*w))@s.U.T
        try: Lm[M_]=np.linalg.cholesky(H)
        except np.linalg.LinAlgError: return None
    us={}
    for M_ in (0,1,2):
        if Sv[M_]:
            X=np.array(Sv[M_]).T;u=sl.cho_solve((Lm[M_],True),X,check_finite=False);us[M_]=u;cost+=(X*u).sum()
    val-=cost
    if not der: return (val,cost)
    nG=NT+ng;gG=np.zeros(nG);HG=np.zeros((nG,nG));nr=len(s.r);rr=np.arange(nr);j,qv=Y.j,Y.q
    Mi=sl.cho_solve((Lc,True),np.eye(n*nc),check_finite=False);jj=(np.arange(nc)[:,None]*n+j[None]);qq=np.tile(qv*np.sqrt(w),(nc,1))   # node index of (channel, grid)
    S0=(Mi[np.ix_(jj.ravel(),jj.ravel())]*np.outer(qq.ravel(),qq.ravel())).reshape(nc,nr,nc,nr);Gs=s.G*np.sqrt(w)
    MG=(Mi.reshape(nc*n*nc,n)@Gs).reshape(nc*n,nc,nr)          # Mi * G  (rows full, col channel, r)
    S1=(MG[jj.ravel()]*qq.ravel()[:,None,None]).reshape(nc,nr,nc,nr);S2=np.einsum('pr,cpdR->crdR',Gs,MG.reshape(nc,n,nc,nr),optimize=True)
    u=us.get(0,np.zeros((n*nc,0)));nv=u.shape[1];uU=u[jj.ravel()].reshape(nc,nr,nv)*qq[:,:,None];uG=np.einsum('pr,cpv->crv',Gs,u.reshape(nc,n,nv))
    D=mu*np.einsum('crdr->cdr',S0)+np.einsum('crv,drv->cdr',uU,uU);g2=mu*np.einsum('crcr->r',S2)+(uG**2).sum((0,2));_,F,HH=s.O(p4,t,D)
    gl=-np.einsum('aijr,ijr->ar',F,D);tr=np.einsum('iir->r',D);gl[4]+=tr;gl[0]-=.5*g2;PM=-F;ic=np.arange(nc);PM[4][ic,ic]+=1.
    Hl=np.zeros((5,5,nr,nr));Yy=np.einsum('aijr,jrkR->airkR',PM,S0,optimize=True);Hl-=mu*np.einsum('airkR,bkRir->abrR',Yy,np.einsum('bklR,lRir->bkRir',PM,S0,optimize=True),optimize=True)
    Z1=mu*np.einsum('aijr,jrkR,irkR->arR',PM,S1,S1,optimize=True);Hl[:,0]-=-.5*Z1;Hl[0,:]-=-.5*Z1.transpose(0,2,1);Hl[0,0]-=.25*mu*np.einsum('irkR,irkR->rR',S2,S2,optimize=True)
    g0=gw_;wg=mu*s.gw;a__,al,dal,a2,tv=p4;hh0=s.hh[0];dg=np.array([-hh0+al**2/(8*a__**2),-al/(4*a__)+(1-al)/(4*a2),0*al,-hh0+(1-al)**2/(8*a2**2),0*al+1]);gb=dg*wg/g0;Hb=-np.einsum('ar,br->abr',dg,dg)*wg/g0**2;c=wg/g0;Hb[0,0]-=c*al**2/(4*a__**3);Hb[0,1]+=c*al/(4*a__**2);Hb[1,0]+=c*al/(4*a__**2);Hb[1,1]-=c*(1/(4*a__)+1/(4*a2));Hb[1,3]-=c*(1-al)/(4*a2**2);Hb[3,1]-=c*(1-al)/(4*a2**2);Hb[3,3]-=c*(1-al)**2/(4*a2**3)
    gl+=gb;HD=-HH+Hb
    for q in range(5): Hl[q][:,rr,rr]+=HD[q]
    DD=s.D[:4];L1=np.einsum('ajr,abrR->jbR',DD,Hl[:4],optimize=True);Hz=np.einsum('jbR,bkR->jk',L1[:,:4],DD,optimize=True);gz=np.einsum('ajr,ar->j',DD,gl[:4])
    # tau acts on all channels through param 4 ; xi: through param 4 in the tail gap (F[4] without the identity) + matrices
    # split param 4 into: identity part (true potential on all channels) and gap part
    E=s.D4;HzG=np.zeros((s.nz,nG));HzG[:,:NT]=L1[:,4]@E.T;HG[:NT,:NT]+=E@Hl[4,4]@E.T;gG[:NT]+=E@gl[4]
    # generators of xi: matrix dT_g (blocks) plus gap part v2_g(r) * (-F[4])
    PMgap=-F[4];glg=-np.einsum('ijr,ijr->r',F[4],D)+gb[4];HDg=HD[:,4]     # second-derivative couplings of param 4 (gap) with all params
    dM=[];Wm=[]
    for g in range(ng):
        B=np.zeros((n*nc,n*nc))
        for q,l in enumerate(s.ls):
            bl=dTfull(Y,s,[l],g)[0]
            if bl is not None: B[q*n:(q+1)*n,q*n:(q+1)*n]+=bl
        v2=Y.dT[g][2]
        if v2 is not None:
            for q in range(nc):
                for q2 in range(nc): B[q*n:(q+1)*n,q2*n:(q2+1)*n]+=(s.U*(PMgap[q,q2]*v2*w))@s.U.T
        dM.append(B);Wm.append(Mi@B)
    V2=np.array([Y.dT[g][2] if Y.dT[g][2] is not None else 0*s.r for g in range(ng)])
    gx=np.array([mu*np.trace(X)+(u*(B@u)).sum() for X,B in zip(Wm,dM)])
    # correct: dM contains the gap part whose D-contraction was -F[4]; barrier of the gap
    gx+=V2@gb[4];gG[NT:]+=gx
    WA=np.array([X.ravel() for X in Wm]);WB=np.array([X.T.ravel() for X in Wm]);Hx=-mu*WA@WB.T+np.einsum('gr,hr,r->gh',V2,V2,HD[4,4]);HG[NT:,NT:]+=Hx
    # cross xi - local (all 5 params): -mu tr(Mi dM_g Mi dM_a(r))
    Hxl=np.zeros((ng,5,nr))
    for g in range(ng):
        X=Wm[g]@Mi;X=.5*(X+X.T);d_=(X[jj[:,None,:],jj[None,:,:]]*qq[:,None]*qq[None]);Hxl[g]-=mu*np.einsum('aijr,ijr->ar',PM,d_);XG=X.reshape(nc,n,nc,n);tt=sum(((Gs*(XG[q,:,q,:]@Gs)).sum(0)) for q in range(nc));Hxl[g,0]+=.5*mu*tt
        Hxl[g]+=HD[:,4]*V2[g]
    HzG[:,NT:]+=np.einsum('ajr,gar->jg',DD,Hxl[:,:4]);c_=E@Hxl[:,4].T;HG[:NT,NT:]+=c_;HG[NT:,:NT]+=c_.T
    # source part: gradient wrt S and Gauss-Newton Hessian  -2 X^T M^-1 X , X = dS - dM u
    for M_ in us:
        u_=us[M_];ls=s.ls if M_==0 else list(range(M_,5));nl=len(ls)
        for v_ in range(u_.shape[1]):
            uu=u_[:,v_];ub=uu.reshape(nl,n);ug=ub[:,j]*qv;X=np.zeros((n*nl,s.nz+nG))
            put=lambda f:np.concatenate([np.array([np.bincount(j,weights=row,minlength=n) for row in (f[q]*qv*w)]) for q in range(nl)],1)     # f: nl x k x nr -> k x (nl n)
            # tau
            if M_==0: f4=np.einsum('ijr,jr->ir',PM[4],ug)
            else: f4=ug; gG[:NT]+=E@((ug**2).sum(0)*w)
            X[:,s.nz:s.nz+NT]-=put(f4[:,None,:]*E[None]).T
            if M_==0:
                for al_i in range(4):
                    fa=np.einsum('ijr,jr->ir',PM[al_i],ug);X[:,:s.nz]-=put(fa[:,None,:]*DD[al_i][None]).T
                gu=(ub@s.G)*w;X[:,:s.nz]+=.5*np.concatenate([(DD[0]*gu[q])@s.G.T for q in range(nl)],1).T
            for g in range(ng):
                if M_==0: d_=dM[g]@uu
                else:
                    bl=dTfull(Y,s,ls,g);d_=np.concatenate([ub[q]@bl[q] if bl[q] is not None else 0*ub[q] for q in range(nl)]);gG[NT+g]+=uu@d_
                X[:,s.nz+NT+g]-=d_
            X[:,s.nz+NT:s.nz+NT+W.nx]+=dSv[M_][v_];gG[NT:NT+W.nx]-=2*dSv[M_][v_].T@uu
            q_=sl.solve_triangular(Lm[M_],X,lower=True,check_finite=False);QQ=q_.T@q_;Hz-=2*QQ[:s.nz,:s.nz];HzG-=2*QQ[:s.nz,s.nz:];HG-=2*QQ[s.nz:,s.nz:]
    for q,cc in enumerate((c1,c2)): ii=np.arange(nk)+q*2*nk;gz[ii]+=mu/cc;Hz[ii,ii]-=mu/cc**2
    ia=np.arange(nk);ib=ia+2*nk;gz[ia]-=mu/c3;gz[ib]-=mu/c3;Hz[ia,ia]-=mu/c3**2;Hz[ib,ib]-=mu/c3**2;Hz[ia,ib]-=mu/c3**2;Hz[ib,ia]-=mu/c3**2;gz-=2e-8*z;ii=np.arange(s.nz);Hz[ii,ii]-=2e-8
    if FIXAL: q_=nk+s.i0;gz[q_]=0;Hz[q_,:]=0;Hz[:,q_]=0;Hz[q_,q_]=-1.;HzG[q_,:]=0
    return val,cost,gG,HG,gz,Hz,HzG
WT=[0.]
def glob(xg,der=True):
    """-D(eta) and regularisation"""
    W=WW;xi=xg[NT:NT+W.nx];c0=W.E.T@W.DD@W.et0;D=.5*W.et0@W.DD@W.et0+c0@xi+.5*xi@xi;g=np.zeros(len(xg));g[NT:NT+W.nx]=-(c0+xi);tt=xg[NT+W.nx+1];g[NT+W.nx+1]=WT[0];return D-WT[0]*tt,g
if __name__=='__main__':
    q=pickle.load(open('wd_e.pkl','rb'));t0=time.time();setup(q['v']);print('setup %.1fs'%(time.time()-t0),'nx',WW.nx,'ng',WW.ng);xg=np.r_[q['x'],np.zeros(WW.ng)];lamb=q['lamb'] if 'lamb' in q else np.ones(60)/60;rng=np.random.default_rng(0)
    for i in (9,17):
        s=jf.PS[i];z=q['Z'][i];om=q['om'];t0=time.time();o=evy((i,xg,z,om,lamb,1e-5,True))
        if o is None: print('infeasible',i);continue
        val,cost,gG,HG,gz,Hz,HzG=o;print('y',s.y,'time %.2f'%(time.time()-t0),'cost',cost);f=lambda dx,dz:evy((i,xg+dx,z+dz,om,lamb,1e-5,False))[0]
        G=NT+WW.ng
        for nm,sl_ in (('tau',slice(0,NT)),('eta',slice(NT,NT+WW.nx)),('mu',slice(NT+WW.nx,NT+WW.nx+1)),('phi',slice(NT+WW.nx+1,G))):
            d=np.zeros(G);d[sl_]=rng.normal(size=len(d[sl_]))*1e-4;print(nm,'g %.6e %.6e'%(gG@d,(f(d,0)-f(-d,0))/2),'H %.6e %.6e'%(d@HG@d,f(d,0)+f(-d,0)-2*val))
        dz=rng.normal(size=s.nz)*1e-5;print('z','g %.6e %.6e'%(gz@dz,(f(0,dz)-f(0,-dz))/2),'H %.6e %.6e'%(dz@Hz@dz,f(0,dz)+f(0,-dz)-2*val));d=rng.normal(size=G)*1e-4;print('cross %.6e %.6e'%(dz@HzG@d,(f(d,dz)-f(d,-dz)-f(-d,dz)+f(-d,-dz))/4))
