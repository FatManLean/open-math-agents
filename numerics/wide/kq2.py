"""effective M problem with gradient; multiplier tau(|x|,|y|) antisymmetric"""
import sys
from kq import *
class KM2:
    def __init__(s,fn=None,v=None,nb=(4,)*5,rg=(.25,40),ext=(.12,60,8),ys=None,lz=1.):
        s.k=KQ(fn,nb,rg,ext,ys,v);s.ys=s.k.ys;s.n=len(s.ys);s.Q=s.k.Q;s.g=s.k.g;s.no=[s.g.A.no[l] if l<2 else 0 for l in range(LMX[0]+1)];s.lz=lz;s.setup()
    def setup(s):
        """angular tables: for each sector list of (block i, block j, sw, l1,l3,kk, coef)"""
        s.tab={}
        for k,P in s.g.S.Ct.P.items():
            L=P.L;t=[]
            for i,(a,c) in enumerate(P.ch):
                for j,(d,e) in enumerate(P.ch):
                    for (l1,l2,l3,l4,sw) in ((a,c,d,e,0),(c,a,e,d,1)):
                        if l1>1 or l3>1: continue
                        for kk in ((0,) if (l1,l3)==(0,0) else (1,) if l1!=l3 else (0,2)):
                            an=ang(l1,l2,l3,l4,L,kk) if not sw else ang(l2,l1,l4,l3,L,kk)
                            if an: t.append((i,j,sw,l1,l2,l3,l4,kk,an*(np.sqrt(3) if kk==1 else 1.)))
            s.tab[k]=t
    # K components: 0:11 1:12 2:22 3:1p 4:2p 5:par 6:per  as arrays (n,7)
    def Kc(s,tv,grad=None):
        """tv[i_x,i_y]: values of tau(x-knot, y-knot) added to T_y ; returns comps and the solution vectors"""
        no=s.no;C=s.g.S.Cm;out=np.zeros((s.n,7));sol=[];low=9
        for iy in range(s.n):
            row=[]
            for m in (0,1):
                ls=list(range(m,LMX[0]+1));V=s.k.V[iy][m];sz=[len(C[l]) for l in ls];off=np.cumsum([0]+sz);q=np.concatenate([np.arange(off[j]+no[l],off[j+1]) for j,l in enumerate(ls)]);p=np.concatenate([np.arange(off[j],off[j]+no[l]) for j,l in enumerate(ls)]).astype(int);T=sl.block_diag(*[C[l][no[l]:,no[l]:]+np.tensordot(tv[:,iy],s.k.HU[l],1) for l in ls])-.5*V[np.ix_(q,q)]
                try: cf=sl.cho_factor(T-s.t0*np.eye(len(T)))
                except Exception: return None,None
                S=V[np.ix_(q,p)]-sl.block_diag(*[C[l][no[l]:,:no[l]] for l in ls]);X=sl.cho_solve(cf,S);KK=S.T@X;row.append((X,ls,[len(C[l])-no[l] for l in ls]))
                if m==0: out[iy,:6]=[KK[0,0],KK[0,1],KK[1,1],KK[0,2],KK[1,2],KK[2,2]]
                else: out[iy,6]=KK[0,0]
            sol.append(row)
        return out,sol
    def fr(s,Kc):
        f=np.array([np.interp(s.Q.r,s.ys,Kc[:,i]) for i in range(7)]);return dict(ss=np.array([[f[0],f[1]],[f[1],f[2]]]),sp=f[3:5],k0=(f[5]+2*f[6])/3,k2=5*(f[5]-f[6])/3)
    def KM(s,k,F):
        P=s.g.S.Ct.P[k];n=P.off[-1];K=np.zeros((n,n));no=s.no;b=s.g.A.bas;U=s.Q.U;w=s.Q.w
        for i,j,sw,l1,l2,l3,l4,kk,c in s.tab[k]:
            blk=np.zeros((b[l1].shape[1],b[l2].shape[1],b[l3].shape[1],b[l4].shape[1]))
            for p1 in range(no[l1]):
                for p3 in range(no[l3]):
                    h=F['ss'][p1,p3] if l1+l3==0 else F['sp'][p1] if (l1,l3)==(0,1) else F['sp'][p3] if (l1,l3)==(1,0) else F['k0'] if kk==0 else F['k2'];blk[p1,no[l2]:,p3,no[l4]:]=c*(U[l2][no[l2]:]*(h*w))@U[l4][no[l4]:].T
            if sw: blk=blk.transpose(1,0,3,2)
            K[P.off[i]:P.off[i+1],P.off[j]:P.off[j+1]]+=blk.reshape(P.dim[i],P.dim[j])
        return K
    def dens(s,k,Z,D):
        """add Z^T dKM/dK Z to D (7, nr)"""
        P=s.g.S.Ct.P[k];no=s.no;b=s.g.A.bas;U=s.Q.U;B=[Z[P.off[i]:P.off[i+1]].reshape(b[a].shape[1],b[c].shape[1]) for i,(a,c) in enumerate(P.ch)]
        for i,j,sw,l1,l2,l3,l4,kk,c in s.tab[k]:
            X=(B[i].T if sw else B[i])[:no[l1],no[l2]:]@U[l2][no[l2]:];Y=(B[j].T if sw else B[j])[:no[l3],no[l4]:]@U[l4][no[l4]:]
            if l1+l3==0: D[0]+=c*X[0]*Y[0];D[1]+=c*(X[0]*Y[1]+X[1]*Y[0]);D[2]+=c*X[1]*Y[1]
            elif l1!=l3:
                for p in (0,1): D[3+p]+=c*(X[p]*Y[0] if l1==0 else X[0]*Y[p])
            else:
                d=c*X[0]*Y[0]
                if kk==0: D[5]+=d/3;D[6]+=2*d/3
                else: D[5]+=5*d/3;D[6]-=5*d/3
    def sources(s):
        g=s.g;S=g.S;A=g.A;b=A.bas;C=S.Cm;iv=S.jp;no=s.no;out={}
        for k,P in S.Ct.P.items():
            W=S.W0[k];L=P.L;ys=[]
            if k!='1n':
                v_=np.zeros(P.off[-1]);i=P.ch.index((1,1));n1=len(C[1]);v_[P.off[i]:P.off[i+1]]=np.outer(np.eye(n1)[iv],np.eye(n1)[iv]).ravel();Wv=W@v_;phi=aL(1,1,L)*4*np.pi/(2*L+1)*A.Y(L,A.p**2);Jv=np.zeros(P.off[-1])
                for j,(a_,c) in enumerate(P.ch): Jv[P.off[j]:P.off[j+1]]=aL(a_,c,L)*((b[a_]*phi[:,None]).T@b[c]).ravel()
                aa=np.zeros(P.off[-1]);av=np.r_[np.zeros(no[1]),-S.m0];MM=np.zeros((n1,)*2);MM[:,iv]+=av;MM[iv,:]+=av;aa[P.off[i]:P.off[i+1]]=MM.ravel();pm=P.m;x0=pm*(Wv-2*Jv);x1=pm*Wv
                if L==0:
                    base=np.zeros(P.off[-1])
                    for j,(a_,c) in enumerate(P.ch): base[P.off[j]:P.off[j+1]]=(-1)**a_*np.sqrt(2*a_+1)*(S.Fb[a_]-S.Vb[a_]).ravel()
                    ys.append(((0,0),'fix',np.sqrt(2)*pm*base-(x0+aa)/np.sqrt(6)))
                else: ys.append(((L,0),'w',x0+aa))
                ys.append(((L,1),'w',x1+aa))
            out[k]=ys
        return out
    def val(s,Kc,want=True,tM=0.):
        F=s.fr(Kc);S=s.g.S;C=S.Cm;src=s.src;q={};Zs={};low={}
        for k,P in S.Ct.P.items():
            pp,qq=P.pp,P.qq;I=np.where(~qq)[0];Hx=P.one(C)-S.W0[k];H=(Hx-s.KM(k,F))[np.ix_(I,I)];iM=~pp[I];H[iM,iM]-=2*tM
            ee,uu=np.linalg.eigh(H);e=ee[0];low[k]=e
            if e<=2e-3:
                worst=min(low.items(),key=lambda q:q[1]) if False else (k,e);Zf=np.zeros(P.off[-1]);Zf[I]=uu[:,0];Zf[pp]=0;D=np.zeros((7,len(s.Q.r)));s.dens(k,Zf,D);bad=getattr(s,'_b',None)
                return -1+min(e,.002),dict(low=low),-(D*s.Q.w)@s.k.H.T
            for key,ty,y in src[k]: Z=np.linalg.solve(H,y[I]);q[key]=(ty,float(y[I]@Z));Zf=np.zeros(P.off[-1]);Zf[I]=Z;Zf[pp]=0;Zs[key]=(k,Zf)
        cs=[.5*sum(x if t_=='fix' else ww[key]*x for key,(t_,x) in q.items()) for ww in S.Ct.ws];iw=int(np.argmax(cs));ww=S.Ct.ws[iw];val=S.gap0-S.Dc-cs[iw]
        if not want: return val,dict(low=low,q={k:round(x[1],4) for k,x in q.items()}),None
        D=np.zeros((7,len(s.Q.r)))
        for key,(t_,x) in q.items():
            c=.5*(1. if t_=='fix' else ww[key]);d=np.zeros_like(D);s.dens(Zs[key][0],Zs[key][1],d);D+=c*d
        return val,dict(low={k:round(float(x),3) for k,x in low.items()},q={k:round(x[1],4) for k,x in q.items()},Dc=round(float(S.Dc),4)),-(D*s.Q.w)@s.k.H.T    # d val / d Kc (7,n)
    def full(s,tv,tM=0.):
        Kc,sol=s.Kc(tv)
        if Kc is None: return -2.,{},None
        v,o,gK=s.val(Kc,True,tM)
        if gK is None: return v,o,None
        # d K = - X^T dT X ;  dT/dtau(i,iy) = HU_i
        G=np.zeros((s.n,s.n));no=s.no
        for iy in range(s.n):
            for m in (0,1):
                X,ls,sz=sol[iy][m]
                if m==0: a=gK[:,iy];W=np.array([[a[0],a[1]/2,a[3]/2],[a[1]/2,a[2],a[4]/2],[a[3]/2,a[4]/2,a[5]]])
                else: W=np.array([[gK[6,iy]]])
                off=np.cumsum([0]+sz)
                for j,l in enumerate(ls): f=X[off[j]:off[j+1]].T@s.Q.U[l][no[l]:];G[:,iy]-=s.k.H@((W@f*f).sum(0)*s.Q.w)
        return v,o,G
def optimise(s,T0,it=60,t0=.004,tM=.002,verbose=True):
    """maximise over antisymmetric T by projected quasi-Newton (L-BFGS with a barrier through the objective)"""
    s.t0=t0;s.src=s.sources();n=s.n;iu=[(i,j) for i in range(n) for j in range(i)];I=np.array([a for a,_ in iu]);J=np.array([b for _,b in iu]);sc=1.
    def unp(z): T=np.zeros((n,n));T[I,J]=z;T[J,I]=-z;return T
    best=[-9,None]
    def f(z):
        v,o,G=s.full(unp(z),tM)
        if v>best[0]: best[:]=[v,z.copy()];best.append(o);del best[2:-1]
        if G is None: return 1e3*(1-v),np.zeros(len(z))
        return -v*100,-(G[I,J]-G[J,I])*100
    z=T0[I,J].copy();v0=f(z)[0]
    if v0>=1e3: return None,best
    r=minimize(f,z,jac=True,method='L-BFGS-B',options=dict(maxiter=it,maxcor=30));return unp(best[1]),best
if __name__=='__main__':
    s=KM2(sys.argv[1]);s.t0=.004;s.src=s.sources();ys=s.ys;rho=pickle.load(open('kq_rho.pkl','rb'))[1]
    for a in (1.,1.5,2.,3.):
        for R in (.5,1.,2.):
            rh=a*np.exp(-ys/R);T=rh[None,:]-rh[:,None];v,o,_=s.full(T,.002);print('rho=%.1f exp(-r/%.1f)'%(a,R),'val %.4f'%v,o,flush=True)
