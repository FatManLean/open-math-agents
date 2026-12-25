"""direct evaluation of the QxQ elimination (no K-tensors): sources on both sides of the fibre inequality.
F = [V_y p_i - b_i c_i](x) m_i(y)   and   G = -(1-b_i) c_i(y) m_i(x)."""
from ns2 import *
@lru_cache(None)
def cg(a,al,b,be,L,M): return float(CG(a,al,b,be,L,M).doit())
class DS:
    def __init__(s,k,ny=36,ylo=.012,yhi=32.,kn=None):
        s.k=k;s.g=k.g;s.Q=k.Q;s.no=k.no;A=s.g.A;ed=np.log(np.array([ylo,.08,.25,.6,1.2,2.5,5.,10.,yhi]));m=max(3,round(ny/(len(ed)-1)));x,w=np.polynomial.legendre.leggauss(m);y=np.exp(np.concatenate([(p+q)/2+(q-p)/2*x for p,q in zip(ed[:-1],ed[1:])]));s.y=y;s.wy=np.concatenate([(q-p)/2*w for p,q in zip(ed[:-1],ed[1:])])*y;s.ny=len(y)
        s.V=[[Vy(s.g.F,yy,m) for m in range(3)] for yy in y]
        lr=s.Q.r;s.Uy=[np.array([np.interp(y,lr,u) for u in s.Q.U[l]]) for l in range(LMX[0]+1)]   # u(y)
        s.kn=k.ys if kn is None else kn;s.n=len(s.kn);s.H=np.array([np.interp(s.Q.r,s.kn,np.eye(s.n)[i]) for i in range(s.n)]);s.Hy=np.array([np.interp(y,s.kn,np.eye(s.n)[i]) for i in range(s.n)]);s.HU=[np.array([(s.Q.U[l][s.no[l]:]*(h*s.Q.w))@s.Q.U[l][s.no[l]:].T for h in s.H]) for l in range(LMX[0]+1)]
        s.setup()
    def setup(s):
        C=s.g.S.Cm;no=s.no;s.sz=[len(C[l]) for l in range(LMX[0]+1)];s.qi=[];s.pi=[]
        for m in range(3):
            ls=list(range(m,LMX[0]+1));off=np.cumsum([0]+[s.sz[l] for l in ls]);s.qi.append(np.concatenate([np.arange(off[j]+no[l],off[j+1]) for j,l in enumerate(ls)]));s.pi.append({(l,i):off[j]+i for j,l in enumerate(ls) for i in range(no[l])})
        s.qo=[{l:sum(s.sz[a]-no[a] for a in range(m,l)) for l in range(m,LMX[0]+1)} for m in range(3)]
        s.sec={}
        for k,P in s.g.S.Ct.P.items():
            L=P.L;ch=[(j,a,c) for j,(a,c) in enumerate(P.ch) if a<2];cols=[(j,a,c,i,q) for j,a,c in ch for i in range(no[a]) for q in range(s.sz[c]-no[c])]
            inv={(a,c):j for j,(a,c) in enumerate(P.ch)};N=P.off[-1];E1=np.zeros((N,len(cols)));E2=np.zeros((N,len(cols)))
            for t,(j,a,c,i,q) in enumerate(cols):
                E1[P.off[j]+i*s.sz[c]+no[c]+q,t]=1;j2=inv[(c,a)];E2[P.off[j2]+(no[c]+q)*s.sz[a]+i,t]=(-1)**(a+c-L)
            s.sec[k]=(L,cols,E1,E2)
    def tail(s,de1=.45,de2=.3,L=None):
        L=LMX[0] if L is None else L
        from e1L import Tw
        s.TT=[]
        for y in s.y:
            row=[]
            for m in range(3):
                t=Tw(s.Q.r,y,m,L,de1 if y<5 else de2);ls=list(range(m,LMX[0]+1));off=np.cumsum([0]+[s.sz[l] for l in ls]);M=np.zeros((off[-1],)*2)
                for i,l in enumerate(ls):
                    for j,l2 in enumerate(ls): M[off[i]:off[i+1],off[j]:off[j+1]]=(s.Q.U[l]*(t[i,j]*s.Q.w))@s.Q.U[l2].T
                row.append(M)
            s.TT.append(row)
    def T(s,tau,iy,m):
        C=s.g.S.Cm;no=s.no;tv=tau@s.Hy[:,iy];q=s.qi[m];X=sl.block_diag(*[C[l][no[l]:,no[l]:]+np.tensordot(tv,s.HU[l],1) for l in range(m,LMX[0]+1)])-.5*s.V[iy][m][np.ix_(q,q)]
        return X-.25*s.TT[iy][m][np.ix_(q,q)] if getattr(s,'TT',None) else X
    def modH(s,k,P,Hx):
        gA,k2,dv=getattr(s.g,'dl',(0.,0.,0.))
        if gA==0 and k2==0 and dv==0: return Hx
        Hx=Hx.copy()
        if (1,1) in P.ch:
            j=P.off[P.ch.index((1,1))];n1=s.sz[1];Hx[j,j]+=(2*gA if k=='0' else -2*k2)
            if getattr(s.g,'mg',True):
                x=gA if k=='0' else -k2
                for q in range(1,n1): Hx[j+q,j+q]+=x;Hx[j+q*n1,j+q*n1]+=x
        if k=='0' and getattr(s.g,'mg',True):
            A=s.g.A
            for jj,(a,c) in enumerate(P.ch):
                if a>1: continue
                y2=.36*(A.bas[c][:,s.no[c]:]*A.Y2[:,None]).T@A.bas[c][:,s.no[c]:];n=s.sz[c]
                for i in range(s.no[a]):
                    I=P.off[jj]+i*n+np.arange(s.no[c],n);Hx[np.ix_(I,I)]+=y2;I=P.off[jj]+np.arange(s.no[c],n)*n+i;Hx[np.ix_(I,I)]+=y2
        # C on 1s, 2s lowered by dv
        D=[np.zeros((s.sz[l],)*2) for l in range(LMX[0]+1)];D[0][:2,:2]=-dv*np.eye(2);return Hx+P.one(D)
    def srcs(s,k,b):
        """for every y node and M: matrices SF, SG (Q basis of channel M) x cols"""
        L,cols,_,_=s.sec[k];C=s.g.S.Cm;no=s.no;out=[]
        cy=[np.array([C[a][i,no[a]:]@s.Uy[a][no[a]:] for i in range(no[a])]) for a in (0,1)]
        for iy in range(s.ny):
            row=[]
            for M in range(0,L+1):
                nq=len(s.qi[M]);SF=np.zeros((nq,len(cols)));SG=np.zeros((nq,len(cols)));V=s.V[iy][M];base={}
                for t,(j,a,c,i,q) in enumerate(cols):
                    f=np.sqrt((2*c+1)/(2*L+1))*cg(a,M,c,0,L,M) if M<=a else 0.
                    if f:
                        if (a,i) not in base: z=V[s.qi[M],s.pi[M][(a,i)]].copy()+(.5*s.TT[iy][M][s.qi[M],s.pi[M][(a,i)]] if getattr(s,'TT',None) else 0);o=s.qo[M][a];z[o:o+s.sz[a]-no[a]]-=b[a]*C[a][no[a]:,i];base[a,i]=z
                        SF[:,t]=f*s.Uy[c][no[c]+q,iy]*base[a,i]
                    g=np.sqrt((2*a+1)/(2*L+1))*cg(c,M,a,0,L,M)*(-1)**(a+c-L) if M<=c else 0.
                    if g and b[a]!=1.: SG[s.qo[M][c]+q,t]=-(1-b[a])*g*cy[a][i,iy]
                row.append((SF,SG))
            out.append(row)
        return out
    def solve(s,tau,b=(1.,1.),t0=0.,tM=0.,want=True):
        S=s.g.S;C=S.Cm;src=s.k.src;lows={};q={};CH=[]
        for iy in range(s.ny):
            row=[]
            for m in range(3):
                T=s.T(tau,iy,m)-t0*np.eye(len(s.qi[m]))
                try: row.append(sl.cho_factor(T))
                except Exception: return -2.,{},None
            CH.append(row)
        sols={};res={}
        for k in s.sec:
            L,cols,E1,E2=s.sec[k];P=S.Ct.P[k];Hx=s.modH(k,P,P.one(C)-S.W0[k]);SS=s.srcs(k,b);pp=np.where(P.pp)[0]
            for sg in (1,-1):
                Z=np.zeros((len(cols),)*2);XX=[]
                for iy in range(s.ny):
                    for M in range(L+1):
                        SF,SG=SS[iy][M];Y=SF+sg*SG;X=sl.cho_solve(CH[iy][M],Y);w=s.wy[iy]*(1 if M==0 else 2);Z+=w*(Y.T@X);XX.append((iy,M,w,X))
                        if getattr(s,'TT',None) and M<=1:
                            fv=np.array([np.sqrt((2*c+1)/(2*L+1))*cg(a,M,c,0,L,M)*s.Uy[c][s.no[c]+q,iy] if M<=a else 0. for (_,a,c,i,q) in cols]);ix=np.array([s.pi[M][(a,i)] if M<=a else 0 for (_,a,c,i,q) in cols]);Z+=w*np.outer(fv,fv)*s.TT[iy][M][np.ix_(ix,ix)]
                B=(E1+sg*E2)/np.sqrt(2);HM=B.T@Hx@B-Z-tM*np.eye(len(cols))
                # symmetric part of PP
                SW=np.zeros((P.off[-1],)*2);inv={(a,c):j for j,(a,c) in enumerate(P.ch)}
                PPv=[]
                for j,(a,c) in enumerate(P.ch):
                    if a<2 and c<2:
                        for i in range(s.no[a]):
                            for i2 in range(s.no[c]):
                                v=np.zeros(P.off[-1]);v[P.off[j]+i*s.sz[c]+i2]+=1;v[P.off[inv[(c,a)]]+i2*s.sz[a]+i]+=sg*(-1)**(a+c-L);nn=np.linalg.norm(v)
                                if nn>1e-9: PPv.append(v/nn)
                if PPv: u,sv,_=np.linalg.svd(np.array(PPv).T,full_matrices=False);PPv=u[:,sv>1e-6]
                else: PPv=np.zeros((P.off[-1],0))
                HA=PPv.T@Hx@PPv;LA=B.T@Hx@PPv;H=np.block([[HA,LA.T],[LA,HM]]);e,u=np.linalg.eigh(H);lows[k,sg]=float(e[0]);res[k,sg]=(H,PPv,B,XX,e[0],u[:,0])
        bad=min(lows.items(),key=lambda z:z[1]);D=np.zeros((s.ny,3,1),object)
        def back(k,sg,z,coef,G):
            H,PPv,B,XX,_,_=res[k,sg];zm=z[PPv.shape[1]:]
            for iy,M,w,X in XX:
                f=X@zm
                for l in range(M,LMX[0]+1): o=s.qo[M][l];d=(f[o:o+s.sz[l]-s.no[l]]@s.Q.U[l][s.no[l]:])**2*s.Q.w;G+=coef*w*np.outer(s.H@d,s.Hy[:,iy])
        G=np.zeros((s.n,s.n))
        if bad[1]<=2e-3:
            if want: back(*bad[0],res[bad[0]][5],1.,G)
            return -1+min(bad[1],.002),{'low':{k:round(v,4) for k,v in lows.items()}},G
        ZZ={};bar=0.;mu=getattr(s,'mu',1e-4)
        if mu:
            for kk,e in lows.items():
                bar+=mu/e
                if want and mu/e**2>1e-3: back(*kk,res[kk][5],mu/e**2,G)
        for k in s.sec:
            for key,ty,y in src[k]:
                tot=0;zz=[]
                for sg in (1,-1):
                    H,PPv,B,XX,_,_=res[k,sg];yy=np.r_[PPv.T@y,B.T@y]
                    if np.abs(yy).max()<1e-12: continue
                    z=np.linalg.solve(H,yy);tot+=yy@z;zz.append((sg,z))
                q[key]=(ty,float(tot));ZZ[key]=(k,zz)
        cs=[.5*sum(x if t_=='fix' else ww[key]*x for key,(t_,x) in q.items()) for ww in S.Ct.ws];iw=int(np.argmax(cs));ww=S.Ct.ws[iw]
        if want:
            for key,(t_,x) in q.items():
                for sg,z in ZZ[key][1]: back(ZZ[key][0],sg,z,.5*(1. if t_=='fix' else ww[key]),G)
        s.raw=S.gap0-S.Dc-cs[iw];return s.raw-bar,{'raw':round(float(s.raw),4),'low':{k:round(v,3) for k,v in lows.items()},'q':{k:round(x[1],4) for k,x in q.items()}},G
def opt(d,T,b,it=40,t0=.01,tM=.002,rounds=2):
    n=d.n;I=np.array([i for i in range(n) for j in range(i)]);J=np.array([j for i in range(n) for j in range(i)])
    def unp(z): X=np.zeros((n,n));X[I,J]=z;X[J,I]=-z;return X
    best=[-9]
    def f(z):
        v,o,G=d.solve(unp(z),b,t0,tM)
        if v>best[0]: best[:]=[v,z.copy(),o]
        if G is None: return 1e3*(1-v),np.zeros(len(z))
        return -v*100,-(G[I,J]-G[J,I])*100
    z=T[I,J]
    for q in range(rounds): minimize(f,z,jac=True,method='L-BFGS-B',options=dict(maxiter=it,maxcor=25));z=best[1]
    return unp(best[1]),best
if __name__=='__main__':
    v=pickle.load(open('ns2_a.pkl','rb'))['bv'];v=v if len(v)==16 else np.r_[v,1.,np.log(2e-4)];s=build(v);bb=maxmargin(s,10);R=bb[1][None,:]-bb[1][:,None];rh=1.5*np.exp(-s.ys);T,r=cont2(s,rh[None,:]-rh[:,None],.01,R,60,4);print('K tensors',r[0],r[2]);d=DS(s);t=time.time();v1,o1,_=d.solve(T,(1.,1.),.01,.002);print('direct b=1',v1,o1,round(time.time()-t,1),'s',flush=True)
    for b in ((1.,.7),(1.,.4),(1.,0.),(.5,.5),(0.,0.)):
        X=T;v1,o1,G=d.solve(X,b,.01,.002)
        for la in (.2,.4,.7,1.):
            if v1>-2: break
            X=(1-la)*T+la*R;v1,o1,G=d.solve(X,b,.01,.002)
        T2,best=opt(d,X,b,25,.01,.002,2);print('b',b,'val %.4f'%best[0],best[2] if len(best)>2 else '',round(time.time()-t),flush=True)
