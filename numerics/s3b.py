"""Scheme S3 on large one-particle bases.  v' = all occupied shells P + nv[l] virtual shells; R = rest (all of it in Q).  Only the blocks v'v' and v'R are formed."""
import sys,json,time,os,numpy as np,scipy.optimize as so
from s3 import *
class B3:
    def __init__(s,name,lm,nb,nv,n=9,kmax=16,zr=None,kn=None):
        a=dict(AT[name]);s.name=name
        if zr: a['zr']=zr
        s.A=A=At(a['Z'],a['ns'],a['np'],a['edges'],n,lm,nb,a['zr']);s.lm=lm;s.nv=nv;no=A.no;s.gap0=dict(Cl=.0948,F=.05)[name];s.jp=no[1]-1
        nz=lambda f:f/f.sum();r=A.r;p2=A.p**2;s2=A.S[:,-1]**2;core=nz((A.S[:,:-1]**2).sum(1))
        s.DB=[p2,s2,core,nz(p2*r**2),nz(p2/r),nz(p2*r**4)];s.YB=[A.Y(0,f) for f in s.DB];s.DD=np.array([[f@y for y in s.YB] for f in s.DB])
        s.DW=[p2,s2,nz(p2*r*r),nz(p2/r),nz(p2*r**4)];s.YW=[A.Y(0,f) for f in s.DW]
        b=A.bas;s.Fb=[b[l].T@A.FP[l]@b[l] for l in range(lm+1)];mul=lambda f:[(b[l]*f[:,None]).T@b[l] for l in range(lm+1)];s.mul=mul
        s.Ub=mul(A.U);s.Vbj=[mul(y) for y in s.YB];s.Wbj=[mul(y) for y in s.YW]
        from newk import quad
        s.rr,s.ww,s.fn=quad(A,10);s.lr=np.log(s.rr);s.lA=np.log(r)
        s.kn=np.log(np.array(kn or dict(F=[.05,.2,.5,1.,1.8,3.,5.5,10.],Cl=[.05,.2,.6,1.3,2.5,4.,7.,13.])[name]));s.kmax=kmax;s.gk=[np.minimum.outer(r,r)**k/np.maximum.outer(r,r)**(k+1) for k in range(kmax+1)]
        s.sh=[(l,j) for l in range(lm+1) for j in range(no[l]+nv[l])];s.nP=[j<no[l] for l,j in s.sh];s.rm=[np.arange(b[l].shape[1])>=no[l]+nv[l] for l in range(lm+1)];s.ws=rand_weights(60,np.random.default_rng(3))
    def setC(s,x):
        A=s.A;lm=s.lm;no=A.no;et,mu,kx,th,w=x[:6],x[6],x[7],x[8],x[9:14];iv=s.jp;p=A.p;s.x=x;s.th=th;s.Dc=.5*et@s.DD@et
        Vb=[sum(e*v[l] for e,v in zip(et,s.Vbj)) for l in range(lm+1)];ph=[sum(e*v[l] for e,v in zip(w,s.Wbj)) for l in range(lm+1)];Vpp=Vb[1][iv,iv];Fb,Ub=s.Fb,s.Ub
        cp=(1+th)*(A.F0-.2*A.F2)-A.eps+Vpp-mu;kap=cp-(A.eps-Vpp+mu)+kx;s.cp=cp;C=[]
        for l in range(lm+1):
            n=len(Fb[l]);c=np.zeros((n,n));q=slice(no[l],n);c[q,q]=(Fb[l]-(1+th)*Ub[l]-Vb[l])[q,q]+mu*np.eye(n-no[l])
            if l==0:
                S=A.S;o=slice(0,no[0]);c[o,o]=-Fb[0][o,o]+(1+th)*((S*A.Y0[:,None]).T@S-(S*p[:,None]).T@A.G[1]@(S*p[:,None])/3)+Vb[0][o,o]-(mu+kap)*np.eye(no[0])
            if l==1: o=slice(0,iv);c[o,o]=-Fb[1][o,o]+Vb[1][o,o]-(mu+kap)*np.eye(iv);c[iv,iv]=cp
            if l<2: o=slice(0,no[l]);c[o,q]=ph[l][o,q];c[q,o]=c[o,q].T
            if l==1: m0=(Fb[1]-Vb[1])[no[1]:,iv];m=m0-c[iv,no[1]:];c[q,q]-=np.outer(m,m)/kx;s.m0=m0
            C.append(c)
        U=[]
        for l in range(lm+1):
            n=len(C[l]);u=np.eye(n);q=slice(no[l],n);u[q,q]=np.linalg.eigh((C[l]-ph[l])[q,q])[1];U.append(u)
        s.U=U;s.Cr=[U[l].T@C[l]@U[l] for l in range(lm+1)];s.vb=[A.bas[l]@U[l] for l in range(lm+1)];s.fnr=[(U[l].T@s.fn[l][0],U[l].T@s.fn[l][1]) for l in range(lm+1)]
        s.FV=[U[l].T@(s.Fb[l]-Vb[l])@U[l] for l in range(lm+1)];VV=sum(e*y for e,y in zip(et,s.YB));s.Wloc=-A.Z/A.r+A.V0-(1+th)*A.U-VV+mu
        # two-electron integrals
        vb=s.vb;sh=s.sh;ns=len(sh);kM=2*lm;v=np.array([vb[l][:,j] for l,j in sh]);s.v=v
        s.dirp=np.array([[[A.G[k]@(v[i]*v[j]) if (sh[i][0]+sh[j][0]+k)%2==0 and abs(sh[i][0]-sh[j][0])<=k<=sh[i][0]+sh[j][0] else np.zeros(A.N) for k in range(kM+1)] for j in range(ns)] for i in range(ns)])
        s.xg=[[None]*(kM+1) for _ in range(ns)]
        for i in range(ns):
            for k in range(kM+1): s.xg[i][k]={lx:(vb[lx]*v[i][:,None]).T@A.G[k] for lx in range(lm+1) if (lx+sh[i][0]+k)%2==0 and abs(lx-sh[i][0])<=k<=lx+sh[i][0]}
    pre=S3.pre
    def omega(s,y):
        return S3.omega(s,y)
    def Npot(s,om): 
        return S3.Npot(s,om)
    def sector(s,L,par,sg,N):
        """basis: v'R: (i,lx) channels; v'v': pairs i<=j ; exchange symmetry sg (function(1,2) -> sg function(2,1)) ; returns H, masks"""
        A=s.A;sh=s.sh;lm=s.lm;C=s.Cr;vb=s.vb;ns=len(sh);kM=2*lm
        ch=[(i,lx) for i in range(ns) for lx in range(lm+1) if abs(sh[i][0]-lx)<=L<=sh[i][0]+lx and (sh[i][0]+lx+L)%2==par];nx=[vb[lx].shape[1] for _,lx in ch];off=np.cumsum([0]+nx);n=off[-1]
        D=np.zeros((n,n));X=np.zeros((n,n));Nm=np.zeros((n,n));hel=lambda l,lx,m:np.sqrt((2*lx+1)/(2*L+1))*cg(l,m,lx,0,L,m)
        for a,(i,lx) in enumerate(ch):
            for b,(j,ly) in enumerate(ch):
                li,lj=sh[i][0],sh[j][0];o1,o2=slice(off[a],off[a+1]),slice(off[b],off[b+1])
                if b>=a:
                    f=sum(ang(li,lx,lj,ly,L,k)*s.dirp[i,j,k] for k in range(kM+1) if ang(li,lx,lj,ly,L,k)!=0) if True else 0
                    if not np.isscalar(f): D[o1,o2]=(vb[lx]*f[:,None]).T@vb[ly];D[o2,o1]=D[o1,o2].T
                    if N is not None:
                        f=np.zeros(A.N)
                        for m in range(-min(li,lj),min(li,lj)+1):
                            h=hel(li,lx,m)*hel(lj,ly,m)
                            if h: f+=h*N[abs(m)][:,i,j]
                        Nm[o1,o2]=2*(vb[lx]*f[:,None]).T@vb[ly];Nm[o2,o1]=Nm[o1,o2].T
                # exchange: <i(1) x(2)|V| y(1) j(2)> with phase (-1)^{lj+ly-L} for swapping the coupling order
                e=0
                for k in range(kM+1):
                    g=ang(li,lx,ly,lj,L,k)
                    if g: e=e+g*(s.xg[i][k][ly]@(vb[lx]*s.v[j][:,None])).T
                if not np.isscalar(e): X[o1,o2]=(-1)**(lj+ly-L)*e
        Cm=np.zeros((n,n));
        for a,(i,lx) in enumerate(ch):
            for b,(j,ly) in enumerate(ch):
                li,lj=sh[i][0],sh[j][0];o1,o2=slice(off[a],off[a+1]),slice(off[b],off[b+1])
                if lx==ly and li==lj: Cm[o1,o2]+=C[li][sh[i][1],sh[j][1]]*np.eye(nx[a])
                if i==j and lx==ly: Cm[o1,o2]+=C[lx]
        # swapped one-body terms: <k x|C1+C2|swap(i j)> , (i j) in v'v'
        pos={}
        for a,(i,lx) in enumerate(ch): pos[i,lx]=off[a]
        shi={c:t for t,c in enumerate(sh)}
        for b,(i,ly) in enumerate(ch):
            for q in range(nx[b]):
                j=shi.get((ly,q))
                if j is None: continue
                ph=sg*(-1)**(sh[i][0]+ly-L);col=off[b]+q;li,qi=sh[i]
                for a,(k,lx) in enumerate(ch):
                    if lx!=li: continue
                    if sh[k][0]==ly: Cm[off[a]+qi,col]+=ph*C[ly][sh[k][1],q]
                    if k==j: Cm[off[a]:off[a+1],col]+=ph*C[li][:,qi]
        F=Cm-D-sg*X;R=np.concatenate([s.rm[lx] for _,lx in ch]);sel=[];sc=[];pp=[];qq=[];isR=[]
        for a,(i,lx) in enumerate(ch):
            for q in range(nx[a]):
                if s.rm[lx][q]: sel.append(off[a]+q);sc.append(1.);isR.append(True)
                else:
                    j=shi[lx,q];ph=sg*(-1)**(sh[i][0]+lx-L)
                    if j<i or (j==i and ph<0): continue
                    sel.append(off[a]+q);sc.append(1/np.sqrt(2) if i==j else 1.);isR.append(False)
                pp.append(s.nP[i] and q<A.no[lx]);qq.append((not s.nP[i]) and q>=A.no[lx])
        sel=np.array(sel);sc=np.array(sc);pp=np.array(pp);qq=np.array(qq);isR=np.array(isR);H=F[np.ix_(sel,sel)]*sc[:,None]*sc[None];H[np.ix_(pp,qq)]=0;H[np.ix_(qq,pp)]=0
        Nm=Nm[np.ix_(sel,sel)]*isR[:,None]*isR[None];return H,Nm,isR,pp,qq,(ch,off,sel,sc,D,X)
    def lin(s,L,S,info):
        """linear term in the symmetric sector (real symmetric delta): vector on the selected states; returns list of (type, vector)"""
        ch,off,sel,sc,D,X=info;A=s.A;iv=s.jp;sh=s.sh;n=off[-1];th=s.th;p3=sh.index((1,iv));b=s.vb;no=A.no
        Wv=np.zeros(n);Jv=np.zeros(n);aa=np.zeros(n);base=np.zeros(n);phi=aL(1,1,L)*4*np.pi/(2*L+1)*A.Y(L,A.p**2)
        for a,(i,lx) in enumerate(ch):
            li,qi=sh[i];o=slice(off[a],off[a+1])
            # W v : <i x|V|p p>_L
            for k in range(0,2*s.lm+1):
                g=ang(li,lx,1,1,L,k)
                if g: Wv[o]+=g*((b[lx]*s.v[p3][:,None]).T@(A.G[k]@(s.v[i]*s.v[p3])))
            Jv[o]=aL(li,lx,L)*(b[lx].T@(phi*s.v[i]))
            m=np.r_[np.zeros(no[1]),-(s.U[1][no[1]:,no[1]:].T@s.m0)]
            if li==1 and lx==1:
                if i==p3: aa[o]+=m
                aa[off[a]+iv]+=m[qi]
            if L==0 and li==lx: base[o]=(-1)**li*np.sqrt(2*li+1)*s.FV[li][qi]
        pq=np.array([s.nP[i]!=(q<no[lx]) for a,(i,lx) in enumerate(ch) for q in range(off[a+1]-off[a])])
        x0=(1+th)*pq*(Wv-2*Jv);x1=(1+th)*pq*Wv;f=lambda y:np.sqrt(2)*y[sel]*sc
        if L==0: y=f(np.sqrt(2)*pq*base-(x0+aa)/np.sqrt(6)) if S==0 else f(x1+aa)
        else: y=f((x0 if S==0 else x1)+aa)
        return y
    def ev(s,y,secs=((0,0,1),(1,0,1),(1,0,-1),(1,1,1),(1,1,-1),(2,0,1),(2,0,-1)),parts=False):
        ag,om,mn=s.omega(y)
        if om.min()<=1e-3: return dict(eig=1e4*(float(om.min())-.01)-100,cost=None,viol=[round(v,3) for v in s.viol],Dc=float(s.Dc))
        N,Vd=s.Npot(om);s.N=N;s.om=om;s.ag=ag;out={};q={};cost=None
        for L,par,sg in secs:
            H,Nm,isR,pp,qq,info=s.sector(L,par,sg,N);H2=H-Nm;e=float(np.linalg.eigvalsh(H2)[0]);k=f"{L}{'nu'[par]}{'+' if sg>0 else '-'}";out[k]=round(e,4)
            if parts: out['M'+k]=round(float(np.linalg.eigvalsh(H2[np.ix_(isR,isR)])[0]),3);out['M0'+k]=round(float(np.linalg.eigvalsh(H[np.ix_(isR,isR)])[0]),3)
            if sg>0 and par==0 and L in (0,2) and e>.0015:
                for S in (0,1): l=s.lin(L,S,info);q[L,S]=float(l@np.linalg.solve(H2,l))
        em=min(v for k,v in out.items() if k[0]!='M');s.q=q
        if em>.0015 and len(q)==4: cost=round(max(.5*(q[0,0]+w[0,1]*q[0,1]+w[2,0]*q[2,0]+w[2,1]*q[2,1]) for w in s.ws)+float(s.Dc),4)
        return dict(eig=em,sec=out,viol=round(float(mn),3),cost=cost,Dc=round(float(s.Dc),4),cp=round(float(s.cp),3),allowed=round(float(s.gap0-s.A.eps*s.th),4))
if __name__=='__main__':
    # comparison with the old evaluator
    x=np.array(json.load(open('s3j_Fa.json'))['x']);y=np.array(json.load(open('s3j_Fa.json'))['y'])
    t=time.time();S=S3('F',4,8,(3,3,3,2,1));S.setC(x);print(S.ev(y,True),round(time.time()-t,2))
    t=time.time();B=B3('F',4,8,(3,3,3,2,1),kmax=14);B.setC(x);t1=time.time();print(B.ev(y,parts=True),round(t1-t,2),round(time.time()-t1,2));print(B.q)
