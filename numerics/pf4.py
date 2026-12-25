"""PF scheme with (1) a few virtual shells added to the exactly treated set v, (2) separate weights q[shell,k] for each multipole k."""
import sys,json,time,os,numpy as np
from pf3 import *
def Kopk(A,Gs,kmax):
    lm=A.lmax;Gr=[A.bas[l]@Gs[l]@A.bas[l].T for l in range(lm+1)];out=[[None]*(lm+1) for _ in range(kmax+1)]
    for k in range(kmax+1):
        for l in range(lm+1):
            K=np.zeros((A.N,A.N))
            for m in range(abs(l-k),min(lm,l+k)+1):
                if (l+k+m)%2==0: K+=(2*m+1)*c3(l,k,m)*Gr[m]*A.G[k]
            out[k][l]=A.bas[l].T@K@A.bas[l]
    return out
class PF4(PF):
    def __init__(s,lm,nb,nv,n=9,name='Cl',kq=4):
        super().__init__(lm,nb,n,name);s.nv=nv;s.kq=kq;no=s.A.no;s.sh=[(0,s.js),(1,s.jp)]+[(l,no[l]+j) for l in range(lm+1) for j in range(nv[l])]
        s.rm=[np.ones(b.shape[1],bool) for b in s.A.bas]
        for l,j in s.sh: s.rm[l][j]=0
        s.base0=[b.copy() for b in s.A.bas];s.nq=len(s.sh)*kq;s.val={}
        for k,P in s.Ct.P.items():
            N=len(P.W);vv=np.zeros(N,bool);rr=np.zeros(N,bool);val=np.zeros(N,bool)
            for i,(a,c) in enumerate(P.ch):
                ra,rc=s.rm[a],s.rm[c];o=slice(P.off[i],P.off[i+1]);vv[o]=((~ra)[:,None]&(~rc)[None]).ravel();rr[o]=(ra[:,None]&rc[None]).ravel()
            s.ix[k]=(vv,~(vv|rr),rr)
        s.W0={k:P.W.copy() for k,P in s.Ct.P.items()}
        # undo the dropped PP-QQ of W? P.W is the full Coulomb matrix
    def ev(s,x,lq):
        A=s.A;Ct=s.Ct;lm=A.lmax;no=A.no;C,Dc,cp,kap=s.C(x);w=x[9:14];ph=[sum(a*v for a,v in zip(w,s.Ybj[l])) for l in range(lm+1)]
        # rotate the virtual space: first nv[l] virtuals = lowest eigenvectors of q(C-phi)q
        U=[]
        for l in range(lm+1):
            n=len(C[l]);u=np.eye(n);q=slice(no[l],n)
            if s.nv[l]: u[q,q]=np.linalg.eigh((C[l]-ph[l])[q,q])[1]
            U.append(u)
        rot=lambda X:[U[l].T@X[l]@U[l] for l in range(lm+1)]
        C=rot(C);ph=rot(ph);Fb=rot(s.Fb);Vb=rot(s.Vb);bas0=A.bas;A.bas=[bas0[l]@U[l] for l in range(lm+1)]
        try:
            q=np.exp(lq.reshape(len(s.sh),s.kq));Ts={k:None for k in Ct.P};W={}
            for k,P in Ct.P.items():
                T=np.zeros_like(s.W0[k])
                for i,(a,c) in enumerate(P.ch): o=slice(P.off[i],P.off[i+1]);T[o,o]=np.kron(U[a],U[c])
                W[k]=T.T@s.W0[k]@T;P.W=W[k]
            src=[np.zeros_like(c) for c in C]
            for kk in range(s.kq):
                Q=[np.zeros_like(c) for c in C]
                for i,(l,j) in enumerate(s.sh): Q[l][j,j]=q[i,kk]
                KK=Kopk(A,Q,kk)[kk]
                for l in range(lm+1): src[l]=src[l]+KK[l]
            # multipoles k>=kq use the weights of the last k
            for kk in range(s.kq,2*lm+1):
                Q=[np.zeros_like(c) for c in C]
                for i,(l,j) in enumerate(s.sh): Q[l][j,j]=q[i,-1]
                KK=Kopk(A,Q,kk)[kk]
                for l in range(lm+1): src[l]=src[l]+KK[l]
            P0=Ct.P['0'];G,e=solveT(A,P0,C,src,s.rm)
            if e<=.01: return dict(eig=min(e,0)-.5,rr=e,cost=None,Dc=float(Dc))
            KG=Kopk(A,G,2*lm);d=w@s.DDw@w
            KG[0]=[KG[0][l]-ph[l]@G[l]-G[l]@ph[l]+d*G[l] for l in range(lm+1)]
            Kh=[sum(KG[kk][l] for kk in range(s.kq-1,2*lm+1)) for l in range(lm+1)];KK=KG[:s.kq-1]+[Kh]
            add1={}
            for i,(l,j) in enumerate(s.sh): add1[l,j]=[2*sum(KK[kk][m]/q[i,kk] for kk in range(s.kq)) for m in range(lm+1)]
            out={};costs={};th=x[8];b=A.bas;iv=s.jp
            for k,P in Ct.P.items():
                vv,m,rr=s.ix[k];add=np.zeros_like(P.W);Wd=P.W.copy();pp,qq=P.pp,P.qq
                val=np.zeros(len(pp),bool)
                for i,(a,c) in enumerate(P.ch):
                    na,nc=b[a].shape[1],b[c].shape[1];o=slice(P.off[i],P.off[i+1]);t=np.zeros((na*nc,)*2)
                    for (l,j) in s.sh:
                        if l==a: E=np.zeros((na,na));E[j,j]=1;t+=np.kron(E,add1[l,j][c])
                        if l==c: E=np.zeros((nc,nc));E[j,j]=1;t+=np.kron(add1[l,j][a],E)
                    add[o,o]=t;va=np.zeros(na,bool);vc=np.zeros(nc,bool)
                    if a<2: va[no[a]-1]=1
                    if c<2: vc[no[c]-1]=1
                    val[o]=(va[:,None]&vc[None]).ravel()
                Wd[np.ix_(val,qq)]=0;Wd[np.ix_(qq,val)]=0
                H=P.one(C)-Wd;ii=vv|m;H2=H.copy();H2[np.ix_(m,m)]-=add[np.ix_(m,m)];out[k]=float(np.linalg.eigvalsh(H2[np.ix_(ii,ii)])[0]);out['M'+k]=float(np.linalg.eigvalsh(H2[np.ix_(m,m)])[0])
                if k=='1n' or min(out[j] for j in Ct.P if j in out)<=.004: continue
                H3=H2.copy();H3[np.ix_(ii,rr)]=0;H3[np.ix_(rr,ii)]=0;L=P.L;v=np.zeros(P.off[-1]);i=P.ch.index((1,1));v[P.off[i]:P.off[i+1]]=np.outer(np.eye(len(C[1]))[iv],np.eye(len(C[1]))[iv]).ravel()
                Wv=P.W@v;phi=aL(1,1,L)*4*np.pi/(2*L+1)*A.Y(L,A.p**2);Jv=np.zeros(P.off[-1])
                for j,(a,c) in enumerate(P.ch): Jv[P.off[j]:P.off[j+1]]=aL(a,c,L)*((b[a]*phi[:,None]).T@b[c]).ravel()
                aa=np.zeros(P.off[-1]);av=np.r_[np.zeros(no[1]),-(U[1][no[1]:,no[1]:].T@s.m0)];MM=np.zeros((len(C[1]),)*2);MM[:,iv]+=av;MM[iv,:]+=av;aa[P.off[i]:P.off[i+1]]=MM.ravel();pm=P.m
                sol=lambda y:float(y@np.linalg.solve(H3,y));x0=(1+th)*pm*(Wv-2*Jv);x1=(1+th)*pm*Wv
                if L==0:
                    base=np.zeros(P.off[-1])
                    for j,(a,c) in enumerate(P.ch): base[P.off[j]:P.off[j+1]]=(-1)**a*np.sqrt(2*a+1)*(Fb[a]-Vb[a]).ravel()
                    costs[0,0]=('fix',sol(np.sqrt(2)*pm*base-(x0+aa)/np.sqrt(6)))
                else: costs[L,0]=('w',sol(x0+aa))
                costs[L,1]=('w',sol(x1+aa))
        finally: A.bas=bas0
        em=min(out[k] for k in Ct.P);o=dict(eig=em,rr=round(float(e),3),sec={k:round(v,3) for k,v in out.items()},cp=round(float(cp),3),Dc=round(float(Dc),4),th=round(float(th),3),allowed=round(float(s.gap0-A.eps*th),4),cost=None)
        if em>.004: o['cost']=round(float(max(.5*sum(q_ if t=='fix' else ww[k]*q_ for k,(t,q_) in costs.items()) for ww in Ct.ws)+Dc),4)
        return o
def score(o):
    if o['cost'] is None: return -1+o['eig']-max(0,o.get('Dc',0)-.04)*3
    return min(o['eig'],o['allowed']-o['cost'])
if __name__=='__main__':
    nm,seed,lim,lm,nb,nv=sys.argv[1],int(sys.argv[2]),float(sys.argv[3]),int(sys.argv[4]),int(sys.argv[5]),eval(sys.argv[6]);S=PF4(lm,nb,nv);fn=f'pf4_{nm}.json';rng=np.random.default_rng(seed);t0=time.time()
    if os.path.exists(fn): best=np.array(json.load(open(fn))['x'])
    else:
        x0=json.load(open('pf3_b.json'))['x'];lq=np.full((len(S.sh),S.kq),-.4);lq[0]=x0[14];lq[1]=0.;x0[:6]=[.024,.165,-.023,-.039,-.032,-.005];x0[6]=.24;x0[8]=.19;best=np.r_[x0[:14],lq.ravel()]
    N=len(best);f=lambda y:S.ev(y[:14],y[14:]);o=f(best);bs=score(o);print('start',round(bs,4),o,round(time.time()-t0,2),flush=True);sig=np.r_[np.full(6,.05),.03,.02,.1,np.full(5,.1),np.full(S.nq,.3)];w=1.;last=t0
    while time.time()-t0<lim:
        y=best+w*sig*rng.normal(size=N)*(rng.random(N)<rng.choice([.1,.3,.6]))
        if y[7]<.008 or y[8]<0: continue
        try: o=f(y)
        except np.linalg.LinAlgError: continue
        q=score(o)
        if q>bs:
            bs,best=q,y;w=min(2,w*1.25);json.dump(dict(x=y.tolist(),out=str(o),s=q,nv=nv),open(fn,'w'))
            if time.time()-last>20: last=time.time();print(round(time.time()-t0),'%.4f'%bs,o,flush=True)
        else: w=max(.05,w*.985)
    print('END',round(bs,4),f(best),best.round(3).tolist(),flush=True)
