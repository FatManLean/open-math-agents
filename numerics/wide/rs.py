"""RADIAL SCHEME: for every y,  V_y|u+2wp|^2/2 <= K_y(u+2wp), K_y = 1/2 p a p + al^2c^2/(2a) + c(1-al)/|r-y| + c|al'|/2 (c=1/2) radial.
c_i-part of the source on the other side (b=0).  Variables: tau(knots), a(y,knots), al(y,knots)."""
import ns4,kq,sys,ns2
from ns4 import *
NK=np.geomspace(.02,60.,15);REL=np.array([.2,.35,.5,.65,.8,.92,1.,1.1,1.25,1.5,1.9,2.6,4.])
class RS:
    def __init__(s,k,ny=32,lm=3,c=.5):
        s.k=k;s.g=k.g;s.Q=k.Q;s.no=list(k.no)+[0]*9;s.lm=lm;s.c=c;d=DS.__new__(DS);x,w=np.polynomial.legendre.leggauss(4);ed=np.log(np.array([.01,.05,.15,.35,.7,1.3,2.4,4.5,12.,40.]));s.y=np.exp(np.concatenate([(p+q)/2+(q-p)/2*x for p,q in zip(ed[:-1],ed[1:])]));s.wy=np.concatenate([(q-p)/2*w for p,q in zip(ed[:-1],ed[1:])])*s.y;s.ny=len(s.y);Q=s.Q;r=Q.r
        s.kn=k.ys;s.n=len(s.kn);s.H=np.array([np.interp(r,s.kn,np.eye(s.n)[i]) for i in range(s.n)]);s.Hy=np.array([np.interp(s.y,s.kn,np.eye(s.n)[i]) for i in range(s.n)])
        s.Uy=[np.array([np.interp(s.y,r,u) for u in Q.U[l]]) for l in range(lm+1)]
        s.ak=[np.sort(np.r_[NK[(NK<.15*y)|(NK>5*y)],REL*y]) for y in s.y];s.nk=[len(a) for a in s.ak];s.off=np.cumsum([0]+s.nk);s.Ha=[np.array([np.interp(r,a,np.eye(len(a))[i]) for i in range(len(a))]) for a in s.ak]
        s.idx=[np.clip(np.searchsorted(a,r)-1,0,len(a)-2) for a in s.ak];s.ins=[(r>a[0])&(r<a[-1]) for a in s.ak];s.J=[]
        # <p_i| V_y |p_j> : m=0 block (1s,2s,2p0) and m=1 (2p)
        for y in s.y:
            row=[]
            for m in (0,1):
                V=Vy(s.g.F,y,m);ls=list(range(m,s.g.lm+1));o=np.cumsum([0]+[Q.U[l].shape[0] for l in ls]);row.append((V,{l:o[j] for j,l in enumerate(ls)}))
            s.J.append(row)
        s.setup()
    def setup(s):
        C=s.g.S.Cm;no=s.no;s.sz=[len(C[l]) for l in range(s.g.lm+1)];s.sec={}
        for k,P in s.g.S.Ct.P.items():
            L=P.L;cols=[(j,a,c,i,q) for j,(a,c) in enumerate(P.ch) if a<2 for i in range(no[a]) for q in range(s.sz[c]-no[c])];inv={(a,c):j for j,(a,c) in enumerate(P.ch)};N=P.off[-1];E1=np.zeros((N,len(cols)));E2=np.zeros((N,len(cols)))
            for t,(j,a,c,i,q) in enumerate(cols): E1[P.off[j]+i*s.sz[c]+no[c]+q,t]=1;E2[P.off[inv[(c,a)]]+(no[c]+q)*s.sz[a]+i,t]=(-1)**(a+c-L)
            s.sec[k]=(L,cols,E1,E2)
        s.cy=[np.array([C[a][i,no[a]:]@s.Uy[a][no[a]:] for i in range(no[a])]) for a in (0,1)]
        # source structure: per sector, list over M of (F amplitude per col [without U_y], G amplitude per col)
        s.amp={}
        for k,(L,cols,_,_) in s.sec.items():
            row=[]
            for M in range(L+1):
                fa=np.array([np.sqrt((2*c+1)/(2*L+1))*cg(a,M,c,0,L,M) if M<=a else 0. for (_,a,c,i,q) in cols]);ga=np.array([np.sqrt((2*a+1)/(2*L+1))*cg(c,M,a,0,L,M)*(-1)**(a+c-L) if M<=c else 0. for (_,a,c,i,q) in cols]);row.append((fa,ga))
            s.amp[k]=row
    modH=DS.modH
    def fields(s,iy,A,B):
        c=s.c;r=s.Q.r;al=B@s.Ha[iy];a=A@s.Ha[iy];dk=np.diff(B)/np.diff(s.ak[iy]);da=np.where(s.ins[iy],dk[s.idx[iy]],0.);dist=np.maximum(np.abs(r-s.y[iy]),1e-6);pot=al**2*c*c/(2*a)+c*(1-al)/dist+.5*c*np.abs(da);return a,al,da,dist,pot
    def solve(s,tau,za,zb,t0=0.,tM=0.,want=True,mu=1e-4,src=True):
        S=s.g.S;C=S.Cm;Q=s.Q;r=Q.r;no=s.no;AA=za;BB=zb;c=s.c;CF=[];KP=[];lowT=9.
        for iy in range(s.ny):
            o=slice(s.off[iy],s.off[iy+1]);a,al,da,dist,pot=s.fields(iy,AA[o],BB[o]);tv=(tau@s.Hy[:,iy])@s.H;cf=[];kp=[]
            for l in range(s.lm+1):
                U,G=Q.U[l],Q.G[l];K=.5*(G*(a*Q.w))@G.T+(U*(Q.w*(l*(l+1)*a/(2*r*r)+pot)))@U.T;q=slice(no[l],None);T=C[l][q,q]+(U[q]*(tv*Q.w))@U[q].T-K[q,q]-t0*np.eye(len(C[l])-no[l])
                try: cf.append(sl.cho_factor(T))
                except Exception:
                    e,u=np.linalg.eigh(T);return -3.+e[0],{'T':(iy,l,float(e[0]))},None
                kp.append(K[:,:no[l]] if no[l] else None)
            CF.append(cf);KP.append(kp)
        lows={};res={};QQ={}
        for k,(L,cols,E1,E2) in s.sec.items():
            P=S.Ct.P[k];Hx=s.modH(k,P,P.one(C)-S.W0[k]);nc=len(cols);qa=np.array([q for *_,q in cols]);ca=np.array([c_ for _,_,c_,_,_ in cols]);aa=np.array([a for _,a,_,_,_ in cols]);ia=np.array([i for *_,i,_ in cols])
            uy=np.array([s.Uy[c_][no[c_]+q] for c_,q in zip(ca,qa)])       # cols x ny
            for sg in (1,-1):
                Z=np.zeros((nc,nc));XX=[]
                for iy in range(s.ny):
                    for M in range(L+1):
                        fa,ga=s.amp[k][M];f=fa*uy[:,iy];g=-sg*ga*np.array([s.cy[a][i,iy] for a,i in zip(aa,ia)]);w=s.wy[iy]*(1 if M==0 else 2);sol={}
                        for l in range(s.lm+1):
                            nq=s.sz[l]-no[l];Y=np.zeros((nq,nc));m1=(aa==l)&(f!=0);m2=(ca==l)&(g!=0)
                            if not(m1.any() or m2.any()): continue
                            if m1.any(): Y[:,m1]+=2*KP[iy][l][no[l]:,ia[m1]]*f[m1]
                            Y[qa[m2],np.where(m2)[0]]+=g[m2];X=sl.cho_solve(CF[iy][l],Y);Z+=w*(Y.T@X);sol[l]=X
                        # constant part 4 K_pp - 2 J_pp
                        V,vo=s.J[iy][M] if M<=1 else (None,None)
                        if M<=1:
                            ix=np.where(f!=0)[0]
                            if len(ix):
                                B=np.zeros((len(ix),)*2)
                                for l in (0,1):
                                    for l2 in (0,1):
                                        i1=np.where(aa[ix]==l)[0];i2=np.where(aa[ix]==l2)[0]
                                        if len(i1) and len(i2):
                                            Jm=V[np.ix_(vo[l]+ia[ix][i1],vo[l2]+ia[ix][i2])];B[np.ix_(i1,i2)]-=2*Jm
                                            if l==l2: B[np.ix_(i1,i2)]+=4*KP[iy][l][:no[l]][np.ix_(ia[ix][i1],ia[ix][i2])]
                                Z[np.ix_(ix,ix)]+=w*B*np.outer(f[ix],f[ix])
                        XX.append((iy,M,w,sol,f))
                Bm=(E1+sg*E2)/np.sqrt(2);HM=Bm.T@Hx@Bm-Z-tM*np.eye(nc);inv={(a,c_):j for j,(a,c_) in enumerate(P.ch)};PPv=[]
                for j,(a,c_) in enumerate(P.ch):
                    if a<2 and c_<2:
                        for i in range(no[a]):
                            for i2 in range(no[c_]):
                                v=np.zeros(P.off[-1]);v[P.off[j]+i*s.sz[c_]+i2]+=1;v[P.off[inv[(c_,a)]]+i2*s.sz[a]+i]+=sg*(-1)**(a+c_-L);nn=np.linalg.norm(v)
                                if nn>1e-9: PPv.append(v/nn)
                if PPv: u,sv,_=np.linalg.svd(np.array(PPv).T,full_matrices=False);PPv=u[:,sv>1e-6]
                else: PPv=np.zeros((P.off[-1],0))
                HA=PPv.T@Hx@PPv;LA=Bm.T@Hx@PPv;H=np.block([[HA,LA.T],[LA,HM]]);e,u=np.linalg.eigh(H);lows[k,sg]=float(e[0]);res[k,sg]=(H,PPv,Bm,XX,u[:,0],aa,ia)
        gt=np.zeros((s.n,s.n));gA=np.zeros(s.off[-1]);gB=np.zeros(s.off[-1]);D1=[np.zeros((s.lm+1,len(r))) for _ in range(s.ny)];D0=[np.zeros((s.lm+1,len(r))) for _ in range(s.ny)];DU=[np.zeros(len(r)) for _ in range(s.ny)]
        def back(k,sg,z,coef):
            H,PPv,Bm,XX,_,aa,ia=res[k,sg];zm=z[PPv.shape[1]:]
            for iy,M,w,sol,f in XX:
                for l in range(s.lm+1):
                    full=np.zeros(s.sz[l])
                    if l in sol: x=sol[l]@zm;full[no[l]:]=x;DU[iy]+=coef*w*(x@Q.U[l][no[l]:])**2
                    if l<2 and M<=1:
                        for i in range(no[l]): full[i]=2*(f*zm)[(aa==l)&(ia==i)].sum()
                    if l in sol or l<2: D0[iy][l]+=coef*w*(full@Q.U[l])**2;D1[iy][l]+=coef*w*(full@Q.G[l])**2
        def finish():
            for iy in range(s.ny):
                o=slice(s.off[iy],s.off[iy+1]);A,B=AA[o],BB[o];a,al,da,dist,pot=s.fields(iy,A,B);d0=D0[iy].sum(0)*Q.w;d1=D1[iy].sum(0)*Q.w;dl=sum(D0[iy][l]*l*(l+1) for l in range(s.lm+1))*Q.w/(2*r*r)
                gt[:]+=np.outer(s.H@(DU[iy]*Q.w),s.Hy[:,iy]);ga=.5*d1+dl-d0*al**2*c*c/(2*a*a);gb=d0*(al*c*c/a-c/dist);t=d0*.5*c*np.sign(da)*s.ins[iy]/np.diff(s.ak[iy])[s.idx[iy]];n=s.nk[iy]
                gA[o]-=s.Ha[iy]@ga;gB[o]-=s.Ha[iy]@gb+np.bincount(s.idx[iy]+1,t,n)-np.bincount(s.idx[iy],t,n)
            return gt,gA,gB
        bad=min(lows.items(),key=lambda z:z[1])
        if bad[1]<=2e-3:
            if want: back(*bad[0],res[bad[0]][4],1.)
            return -1+min(bad[1],.002),{'low':{k:round(v,4) for k,v in lows.items()}},finish() if want else None
        bar=0.
        for kk,e in lows.items():
            bar+=mu/e
            if want and mu/e**2>1e-3: back(*kk,res[kk][4],mu/e**2)
        q={};ZZ={}
        for k in s.sec:
            for key,ty,y in s.k.src[k]:
                tot=0;zz=[]
                for sg in (1,-1):
                    H,PPv,Bm=res[k,sg][:3];yy=np.r_[PPv.T@y,Bm.T@y]
                    if np.abs(yy).max()<1e-12: continue
                    z=np.linalg.solve(H,yy);tot+=yy@z;zz.append((sg,z))
                q[key]=(ty,float(tot));ZZ[key]=(k,zz)
        cs=[.5*sum(x if t_=='fix' else ww[key]*x for key,(t_,x) in q.items()) for ww in S.Ct.ws];iw=int(np.argmax(cs));ww=S.Ct.ws[iw];raw=S.gap0-S.Dc-cs[iw]
        if want:
            for key,(t_,x) in q.items():
                for sg,z in ZZ[key][1]: back(ZZ[key][0],sg,z,.5*(1. if t_=='fix' else ww[key]))
        return raw-bar,{'raw':round(float(raw),4),'low':{k:round(v,3) for k,v in lows.items()},'q':{k:round(x[1],4) for k,x in q.items() if x[1]>1e-3}},finish() if want else None
def start_fields(s):
    lg=lambda p:np.log(np.clip(p,1e-3,.995)/(1-np.clip(p,1e-3,.995)));za=[];zb=[]
    for y,k in zip(s.y,s.ak): b=np.exp(-(np.log(k/y)/.8)**2);a=np.clip(.4*k,.01,.9)*np.clip(b+.02,0,1);za.append(lg(a));zb.append(lg(b))
    return np.concatenate(za),np.concatenate(zb)
def fopt(s,tau,za,zb,t0,tM,it,fixtau=False):
    n=s.n;I=np.array([i for i in range(n) for j in range(i)]);J=np.array([j for i in range(n) for j in range(i)]);nt=len(I);na=len(za)
    def unp(z): X=np.zeros((n,n));X[I,J]=z[:nt];X[J,I]=-z[:nt];return X,z[nt:nt+na],z[nt+na:]
    best=[-9]
    def f(z):
        v,o,G=s.solve(*unp(z),t0,tM)
        if v>best[0]: best[:]=[v,z.copy(),o]
        if G is None: return 1e3*(1-v),np.zeros(len(z))
        return -v*100,-np.r_[(G[0][I,J]-G[0][J,I])*(0. if fixtau else 1.),G[1],G[2]]*100
    z=np.r_[tau[I,J],za,zb];minimize(f,z,jac=True,method='L-BFGS-B',bounds=[(None,None)]*nt+[(1e-3,1.)]*na+[(0.,1.)]*na,options=dict(maxiter=it,maxcor=30));return unp(best[1]),best
