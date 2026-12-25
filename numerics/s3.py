"""Scheme S3 (elementary): v' finite exact block; Y (R x R): V<=K_a(x)+K_a(y), C-K_a>=omega(r) on R (all l) ; coupling M-Y eliminated pointwise:
2N(x), N_{vv'}(x)=int [V(x-y)v(y)]_perp [..]_perp /(omega(x)+omega(y)) dy  (perp = orthogonal to v' in y, optimal weighted)."""
import sys,json,time,os,numpy as np,scipy.optimize as so
from pf4 import PF4,score
from gen_atom4 import *
from scipy.special import sph_harm_y,roots_legendre
xg,wg=roots_legendre(40)
from functools import lru_cache
@lru_cache(None)
def Aang(l,m,k,l2):  # int Y*_{l2 m} P_k(cos) Y_{l m}
    if abs(l-l2)>k or l+l2<k or (l+l2+k)%2 or l2<abs(m): return 0.
    f=lambda l_:np.real(sph_harm_y(l_,m,np.arccos(xg),0.));return float(2*np.pi*np.sum(wg*f(l)*f(l2)*np.polynomial.legendre.legval(xg,np.eye(k+1)[k])))
class S3(PF4):
    def __init__(s,name,lm,nb,nv,n=9,kmax=14):
        super().__init__(lm,nb,nv,n,name);A=s.A;s.kmax=kmax;r=A.r;s.gk=[np.minimum.outer(r,r)**k/np.maximum.outer(r,r)**(k+1) for k in range(kmax+1)]
        s.kn=np.log(np.array(dict(F=[.05,.2,.5,1.,1.8,3.,5.5,10.],Cl=[.05,.2,.6,1.3,2.5,4.,7.,13.])[name]));s.lh=[int(l) for l in range(lm+1,lm+7)]
        # radial derivative data for K_a
        from newk import quad
        s.rr,s.ww,s.fn=quad(A,10);s.lr=np.log(s.rr);s.lA=np.log(r)
    def setC(s,x):
        A=s.A;C,Dc,cp,kap=s.C(x);no=A.no;ph=[sum(a*v for a,v in zip(x[9:14],s.Ybj[l])) for l in range(A.lmax+1)];U=[]
        for l in range(A.lmax+1):
            n=len(C[l]);u=np.eye(n);q=slice(no[l],n)
            if s.nv[l]: u[q,q]=np.linalg.eigh((C[l]-ph[l])[q,q])[1]
            U.append(u)
        s.U=U;s.Cr=[U[l].T@C[l]@U[l] for l in range(A.lmax+1)];s.x=x;s.Dc=Dc;s.cp=cp;s.vb=[A.bas[l]@U[l] for l in range(A.lmax+1)];s.fnr=[(U[l].T@s.fn[l][0],U[l].T@s.fn[l][1]) for l in range(A.lmax+1)]
        s.Fbr=[U[l].T@s.Fb[l]@U[l] for l in range(A.lmax+1)];s.Vbr=[U[l].T@s.Vb[l]@U[l] for l in range(A.lmax+1)]
        # local potential part for very high l :  1/2p^2 + W(r) with W = -Z/r+J_P-(1+th)U-V_eta+mu  (exchange K_P bounded separately ~ small for high l)
        VV=sum(e*y for e,y in zip(x[:6],s.Ct.YB));s.Wloc=-A.Z/A.r+A.V0-(1+x[8])*A.U-VV+x[6]
        s.WT={}
        for k,P in s.Ct.P.items():
            T=np.zeros_like(s.W0[k])
            for i,(a,c) in enumerate(P.ch): o=slice(P.off[i],P.off[i+1]);T[o,o]=np.kron(U[a],U[c])
            s.WT[k]=T.T@s.W0[k]@T
    def omega(s,y):
        """y=[log a knots(8), log omega knots(8)] -> a, omega on grid after subtracting the violation"""
        A=s.A;K=len(s.kn);a=np.exp(-np.logaddexp(0,-np.interp(s.lr,s.kn,y[:K])));om=np.exp(np.interp(s.lr,s.kn,y[K:2*K]));mn=1e9;s.viol=[]
        for l in range(A.lmax+1):
            Uu,Gd=s.fnr[l];K_=.5*(Gd*(a*s.ww))@Gd.T+(Uu*(s.ww*(l*(l+1)*a/(2*s.rr**2)+1/(8*a)+om)))@Uu.T;m=s.rm[l];e=np.linalg.eigvalsh((s.Cr[l]-K_)[np.ix_(m,m)])[0];s.viol.append(float(e));mn=min(mn,e)
        # l>lmax: use the l=lmax style operator with larger centrifugal term, no exchange help; check on lmax radial basis r^{l+1}
        l=A.lmax+1;Uu,Gd=s.fnr[A.lmax];Wl=np.interp(s.rr,A.r,s.Wloc);H=.5*(Gd*((1-a)*s.ww))@Gd.T+(Uu*(s.ww*(l*(l+1)*(1-a)/(2*s.rr**2)+Wl-1/(8*a)-om)))@Uu.T;e=np.linalg.eigvalsh(H)[0];s.viol.append(float(e));mn=min(mn,e)
        ag=np.exp(-np.logaddexp(0,-np.interp(s.lA,s.kn,y[:K])));og=np.exp(np.interp(s.lA,s.kn,y[K:2*K]))+min(0,mn);return ag,og,mn
    def pre(s,y0,b=200.,p=None,it=300):
        """gradient pre-optimisation: minimise int p/omega subject to C-K_a-omega>=0 on R (soft)"""
        A=s.A;K=len(s.kn);H=np.array([np.interp(s.lr,s.kn,np.eye(K)[i]) for i in range(K)]);rr,ww=s.rr,s.ww
        dens=sum((s.fnr[l][0][j]**2)*(2*l+1) for l,j in s.sh[:2])/4 if p is None else p
        blocks=[(l,s.fnr[l][0][s.rm[l]],s.fnr[l][1][s.rm[l]],s.Cr[l][np.ix_(s.rm[l],s.rm[l])]) for l in range(A.lmax+1)]
        l=A.lmax+1;Uu,Gd=s.fnr[A.lmax];Wl=np.interp(rr,A.r,s.Wloc);blocks.append((l,Uu,Gd,.5*(Gd*ww)@Gd.T+(Uu*(ww*(l*(l+1)/(2*rr**2)+Wl)))@Uu.T))
        def f(y,b,pen):
            a=np.exp(-np.logaddexp(0,-(y[:K]@H)));da=a*(1-a);om=np.exp(y[K:]@H);g=np.zeros(2*K);es=[]
            for l,U,G,C in blocks: es.append(np.linalg.eigh(C-.5*(G*(a*ww))@G.T-(U*(ww*(l*(l+1)*a/(2*rr**2)+1/(8*a)+om)))@U.T))
            mn=min(e[0] for e,_ in es);Z=sum(np.exp(-b*(e-mn)).sum() for e,_ in es);lam=mn-np.log(Z)/b;ex=max(0,.0-lam)
            F=np.sum(ww*dens/om)+pen*ex**2+pen*.2*ex;g[K:]-=H@(ww*dens/om)
            c=-(2*pen*ex+.2*pen*(ex>0))
            for (l,U,G,C),(e,u) in zip(blocks,es):
                rho=(u*(np.exp(-b*(e-mn))/Z))@u.T;t=((rho@G)*G).sum(0);n=((rho@U)*U).sum(0);g[:K]+=c*-(H@(ww*da*(.5*t+l*(l+1)/(2*rr**2)*n-n/(8*a*a))));g[K:]+=c*-(H@(ww*om*n))
            s._lam=mn;return F,g
        y=y0
        for bb,pen in ((30,30),(100,100),(300,300),(1000,1000)): y=so.minimize(f,y,args=(bb,pen),jac=True,method='L-BFGS-B',bounds=[(-8,6)]*K+[(np.log(.003),3)]*K,options=dict(maxiter=it)).x
        return y,s._lam
    def Npot(s,om):
        """N_{ij}(r;m) for shells i,j of v'"""
        A=s.A;sh=s.sh;n=len(sh);r=A.r;N=A.N;out={};Vd={}
        lmx=max(l for l,_ in sh);w=1/(om[:,None]+om[None])  # w[x,y]
        vr=[s.vb[l][:,j] for l,j in sh]
        for m in range(lmx+1):
            Nm=np.zeros((N,n,n));Vm=np.zeros((N,n,n))
            for l2 in range(m,s.kmax+1):
                # functions F_i(x,y)=sum_k A g_k(x,y) v_i(y)  for output l2
                F=[]
                for i,(l,j) in enumerate(sh):
                    f=np.zeros((N,N))
                    if l>=m:
                        for k in range(abs(l-l2),min(l+l2,s.kmax)+1,2): f+=Aang(l,m,k,l2)*s.gk[k]*vr[i][None]
                    F.append(f)
                F=np.array(F)   # i,x,y
                vp=[i for i,(l,_) in enumerate(sh) if l==l2]
                B=np.array([vr[i] for i in vp]).reshape(-1,N)
                for i in vp: Vm[:,:,i]+=np.einsum('ixy,y->xi',F,vr[i])
                G=np.einsum('ixy,jxy,xy->xij',F,F,w)
                if len(vp):
                    X=np.einsum('ixy,by,xy->xib',F,B,w);S=np.einsum('by,cy,xy->xbc',B,B,w);G-=np.einsum('xib,xbc,xjc->xij',X,np.linalg.inv(S),X)
                Nm+=G
            out[m]=Nm;Vd[m]=Vm
        return out,Vd
    def ev(s,y,full=False):
        A=s.A;Ct=s.Ct;lm=A.lmax;no=A.no;ag,om,mn=s.omega(y)
        if om.min()<=1e-3: return dict(eig=float(om.min())-1,cost=None,viol=s.viol,Dc=float(s.Dc))
        N,Vd=s.Npot(om);s.N=N;s.om=om;s.ag=ag;sh=s.sh;out={};costs={};th=s.x[8];C=s.Cr;iv=s.jp;b=s.vb
        # N as an operator on (v shell i, l_i) x (x, l_x) in sector L : N couples (i,l_i;l_x) with rotation-invariant kernel: expand N(x) = sum over helicity m
        for k,P in Ct.P.items():
            vv,mm,rr=s.ix[k];W=s.WT[k];pp,qq=P.pp,P.qq;L=P.L;add=np.zeros_like(W);val=np.zeros(len(pp),bool)
            for i,(a,c) in enumerate(P.ch):
                na,nc=b[a].shape[1],b[c].shape[1];o=slice(P.off[i],P.off[i+1]);va=np.zeros(na,bool);vc=np.zeros(nc,bool)
                if a<2: va[no[a]-1]=1
                if c<2: vc[no[c]-1]=1
                val[o]=(va[:,None]&vc[None]).ravel()
            # second index = x (R), first = v' :  channel (a=l_v, c=l_x)
            hel=lambda l,lx,m:np.sqrt((2*lx+1)/(2*L+1))*cg(l,m,lx,0,L,m)
            for i,(a,c) in enumerate(P.ch):
                for j,(d,e) in enumerate(P.ch):
                    for ii,(l1,j1) in enumerate(sh):
                        if l1!=a: continue
                        for jj,(l2,j2) in enumerate(sh):
                            if l2!=d: continue
                            f=np.zeros(A.N)
                            for m in range(-min(a,d),min(a,d)+1):
                                h=hel(a,c,m)*hel(d,e,m)
                                if h: f+=h*N[abs(m)][:,ii,jj]
                            M=(b[c]*f[:,None]).T@b[e];n1,n2=b[a].shape[1],b[c].shape[1];p1,p2=b[d].shape[1],b[e].shape[1]
                            Bk=np.zeros((n1,n2,p1,p2));Bk[j1,:,j2,:]=M;add[P.off[i]:P.off[i+1],P.off[j]:P.off[j+1]]+=2*Bk.reshape(n1*n2,p1*p2)
            # symmetric partner (first index = x): exchange (a,c)->(c,a) with sign (-1)^{a+c-L}
            Sw=np.zeros_like(W)
            for i,(a,c) in enumerate(P.ch):
                j=P.ch.index((c,a));n1,n2=b[a].shape[1],b[c].shape[1];X=np.zeros((n1,n2,n2,n1))
                for p in range(n1):
                    for q in range(n2): X[p,q,q,p]=(-1)**(a+c-L)
                Sw[P.off[i]:P.off[i+1],P.off[j]:P.off[j+1]]=X.reshape(n1*n2,n2*n1)
            add=add+Sw@add@Sw.T
            Wd=W.copy();Wd[np.ix_(val,qq)]=0;Wd[np.ix_(qq,val)]=0;H=P.one(C)-Wd;ii_=vv|mm
            if full: out['Malone'+k]=float(np.linalg.eigvalsh(H[np.ix_(mm,mm)])[0])
            H2=H.copy();H2[np.ix_(mm,mm)]-=add[np.ix_(mm,mm)];out[k]=float(np.linalg.eigvalsh(H2[np.ix_(ii_,ii_)])[0]);out['M'+k]=float(np.linalg.eigvalsh(H2[np.ix_(mm,mm)])[0])
            if k=='1n' or min(out[j] for j in Ct.P if j in out)<=.002: continue
            H3=H2.copy();H3[np.ix_(ii_,rr)]=0;H3[np.ix_(rr,ii_)]=0;v=np.zeros(P.off[-1]);i=P.ch.index((1,1));v[P.off[i]:P.off[i+1]]=np.outer(np.eye(len(C[1]))[iv],np.eye(len(C[1]))[iv]).ravel()
            Wv=W@v;phi=aL(1,1,L)*4*np.pi/(2*L+1)*A.Y(L,A.p**2);Jv=np.zeros(P.off[-1])
            for j,(a,c) in enumerate(P.ch): Jv[P.off[j]:P.off[j+1]]=aL(a,c,L)*((b[a]*phi[:,None]).T@b[c]).ravel()
            aa=np.zeros(P.off[-1]);av=np.r_[np.zeros(no[1]),-(s.U[1][no[1]:,no[1]:].T@s.m0)];MM=np.zeros((len(C[1]),)*2);MM[:,iv]+=av;MM[iv,:]+=av;aa[P.off[i]:P.off[i+1]]=MM.ravel();pm=P.m
            sol=lambda y_:float(y_@np.linalg.solve(H3,y_));x0=(1+th)*pm*(Wv-2*Jv);x1=(1+th)*pm*Wv
            if L==0:
                base=np.zeros(P.off[-1])
                for j,(a,c) in enumerate(P.ch): base[P.off[j]:P.off[j+1]]=(-1)**a*np.sqrt(2*a+1)*(s.Fbr[a]-s.Vbr[a]).ravel()
                costs[0,0]=('fix',sol(np.sqrt(2)*pm*base-(x0+aa)/np.sqrt(6)))
            else: costs[L,0]=('w',sol(x0+aa))
            costs[L,1]=('w',sol(x1+aa))
        em=min(out[k] for k in Ct.P);o=dict(eig=em,viol=round(float(mn),3),sec={k:round(v,3) for k,v in out.items()},cp=round(float(s.cp),3),Dc=round(float(s.Dc),4),allowed=round(float(s.gap0-A.eps*th),4),cost=None)
        if em>.002: o['cost']=round(float(max(.5*sum(q_ if t=='fix' else ww[k]*q_ for k,(t,q_) in costs.items()) for ww in Ct.ws)+s.Dc),4)
        return o
@lru_cache(None)
def cg(l,m,lx,mx,L,ML): return float(CG(l,m,lx,mx,L,ML).doit())
if __name__=='__main__':
    name,tag,lim,lm,nb,nv,src=sys.argv[1],sys.argv[2],float(sys.argv[3]),int(sys.argv[4]),int(sys.argv[5]),eval(sys.argv[6]),sys.argv[7];S=S3(name,lm,nb,nv);t0=time.time()
    x=np.array(json.load(open(src))['x'])[:14];S.setC(x);K=len(S.kn);fn=f's3_{tag}.json'
    rk=np.exp(S.kn);y=np.r_[np.log(np.clip(.12*rk,.01,2.)),np.log(np.clip(1.2/rk,.05,3.))]
    y,lam=S.pre(y);print('pre',lam,'a',np.round(np.exp(-np.logaddexp(0,-y[:K])),3),'om',np.round(np.exp(y[K:]),3),flush=True)
    if os.path.exists(fn): y=np.array(json.load(open(fn))['y'])
    o=S.ev(y,True);print('start',o,'viol',np.round(S.viol,3),round(time.time()-t0,2),flush=True)
    sc=lambda o:(-1+o['eig']) if o['cost'] is None else min(o['eig'],o['allowed']-o['cost'])
    best=sc(o);rng=np.random.default_rng(0);w=.3
    while time.time()-t0<lim:
        z=y+w*rng.normal(size=2*K)*(rng.random(2*K)<.3)
        o=S.ev(z);q=sc(o)
        if q>best: best,y=q,z;w=min(1.5,w*1.3);json.dump(dict(x=x.tolist(),y=y.tolist(),out=str(o)),open(fn,'w'));print(round(time.time()-t0),'%.4f'%best,o.get('sec'),o['viol'],o['cost'],flush=True)
        else: w=max(.03,w*.97)
    o=S.ev(y,True);print('END',o,'a',S.ag[::8].round(3),'om',S.om[::8].round(3),'r',S.A.r[::8].round(2))
