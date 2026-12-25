"""E-scheme.  Q = virt + R.  exact: PP, P x Q, virt x virt.  Y = QQ minus virt x virt, weight Lam_a+Lam_b from the one-body criterion on QQ."""
import sys
from dsch import *
class ES(S2):
    def __init__(s,lm,nb,nv,name='F',lpf=None):
        super().__init__(lm,nb,'F');s.nv=nv;A=s.A;no=A.no;s.W0={k:P.W.copy() for k,P in s.Ct.P.items()}
        s.vm=[(np.arange(b.shape[1])>=no[l])&(np.arange(b.shape[1])<no[l]+nv[l]) for l,b in enumerate(A.bas)];s.ne=sum(nv)
        P=s.Ct.P['0'];Sy=[];n=len(P.W)
        for i,(a,c) in enumerate(P.ch):
            m=A.bas[a].shape[1]
            for p in range(no[a],m):
                for q in range(p,m): v=np.zeros(n);v[P.off[i]+p*m+q]+=1;v[P.off[i]+q*m+p]+=1;Sy.append(v/np.linalg.norm(v))
        s.SyQ=np.array(Sy).T
    def split(s,v): return v[:14],v[14:14+s.ne],v[14+s.ne],v[15+s.ne]
    def ev(s,v,full=False):
        A=s.A;no=A.no;lm=A.lmax;b=A.bas;x,lv,lf,lc=s.split(v);x=np.r_[x,0.];x[7]=np.exp(x[7]);x[8]=abs(x[8]);s.prep(x);C=s.Cm;th=x[8];U=[]
        for l in range(lm+1):
            n=len(C[l]);u=np.eye(n);q=slice(no[l],n);u[q,q]=np.linalg.eigh(C[l][q,q])[1];U.append(u)
        rot=lambda X:[U[l].T@X[l]@U[l] for l in range(lm+1)];C=rot(C);Fb=rot(s.Fb);Vb=rot(s.Vb);out={};costs={};Ct=s.Ct;iv=s.jp;m0=U[1][no[1]:,no[1]:].T@s.m0;bb=[b[l]@U[l] for l in range(lm+1)];W={};f=1/(1+np.exp(-lf));Lam=[];t=0
        for l in range(lm+1):
            d=np.diag(C[l]).copy();L=f*d+lc
            for j in range(s.nv[l]): L[no[l]+j]=d[no[l]+j]/(1+np.exp(-lv[t]));t+=1
            L[:no[l]]=0;Lam.append(L)
        if min(L[no[l]:].min() for l,L in enumerate(Lam))<.004: return -5.,dict(bad=1)
        P0=s.P0;T={}
        for k,P in Ct.P.items():
            M=np.zeros_like(s.W0[k])
            for i,(a,c) in enumerate(P.ch): o=slice(P.off[i],P.off[i+1]);M[o,o]=np.kron(U[a],U[c])
            W[k]=M.T@s.W0[k]@M
        Sy=s.SyQ;pf=float(np.linalg.eigvalsh(Sy.T@(P0.one([c-np.diag(L) for c,L in zip(C,Lam)])-W['0'])@Sy)[0])
        for k,P in Ct.P.items():
            pp,qq=P.pp,P.qq;vv=np.zeros(len(pp),bool);w=np.zeros(len(pp))
            for i,(a,c) in enumerate(P.ch): o=slice(P.off[i],P.off[i+1]);vv[o]=(s.vm[a][:,None]&s.vm[c][None]).ravel();w[o]=(Lam[a][:,None]+Lam[c][None]).ravel()+min(pf,0)
            Y=qq&~vv;ii=~Y;Wd=W[k].copy();Wd[np.ix_(pp,qq)]=0;Wd[np.ix_(qq,pp)]=0;H=P.one(C)-Wd;X=H[np.ix_(Y,ii)]
            if w[Y].min()<=.003: return -5+w[Y].min(),dict(pf=pf)
            Hi=H[np.ix_(ii,ii)]-X.T@(X/w[Y][:,None]);out[k]=float(np.linalg.eigvalsh(Hi)[0])
            if full: out['ex'+k]=float(np.linalg.eigvalsh(H)[0])
            if k=='1n' or min(out[j] for j in Ct.P if j in out)<=.002: continue
            L=P.L;v_=np.zeros(P.off[-1]);i=P.ch.index((1,1));v_[P.off[i]:P.off[i+1]]=np.outer(np.eye(len(C[1]))[iv],np.eye(len(C[1]))[iv]).ravel();Wv=W[k]@v_;phi=aL(1,1,L)*4*np.pi/(2*L+1)*A.Y(L,A.p**2);Jv=np.zeros(P.off[-1])
            for j,(a,c) in enumerate(P.ch): Jv[P.off[j]:P.off[j+1]]=aL(a,c,L)*((bb[a]*phi[:,None]).T@bb[c]).ravel()
            aa=np.zeros(P.off[-1]);av=np.r_[np.zeros(no[1]),-m0];MM=np.zeros((len(C[1]),)*2);MM[:,iv]+=av;MM[iv,:]+=av;aa[P.off[i]:P.off[i+1]]=MM.ravel();pm=P.m;sol=lambda y:float(y[ii]@np.linalg.solve(Hi,y[ii]));x0=(1+th)*pm*(Wv-2*Jv);x1=(1+th)*pm*Wv
            if L==0:
                base=np.zeros(P.off[-1])
                for j,(a,c) in enumerate(P.ch): base[P.off[j]:P.off[j+1]]=(-1)**a*np.sqrt(2*a+1)*(Fb[a]-Vb[a]).ravel()
                costs[0,0]=('fix',sol(np.sqrt(2)*pm*base-(x0+aa)/np.sqrt(6)))
            else: costs[L,0]=('w',sol(x0+aa))
            costs[L,1]=('w',sol(x1+aa))
        em=min(out[k] for k in Ct.P);alw=s.gap0-A.eps*th;o=dict(pf=round(pf,4),sec={k:round(q,3) for k,q in out.items()},cp=round(float(s.cp),3),lam=[np.round(L[no[l]:no[l]+3],2).tolist() for l,L in enumerate(Lam)],Dc=round(float(s.Dc),4),allowed=round(float(alw),4),cost=None)
        if em<=.002: return -1+em-3*max(0,s.Dc-.05),o
        c=max(.5*sum(q if t=='fix' else ww[k]*q for k,(t,q) in costs.items()) for ww in Ct.ws)+s.Dc;o['cost']=round(float(c),4);return min(em,alw-c),o
if __name__=='__main__':
    tag,seed,lim,lm,nb,nv=sys.argv[1],int(sys.argv[2]),float(sys.argv[3]),int(sys.argv[4]),int(sys.argv[5]),eval(sys.argv[6]);t=time.time();S=ES(lm,nb,nv);x=np.array(json.load(open('pf4F_w2.json'))['x'])[:14];x[7]=np.log(max(x[7],.01));n=S.ne
    for f0,c0 in ((0.,0.),(1.,-.1),(1.5,-.12),(0.,-.05)): t=time.time();print(f0,c0,S.ev(np.r_[x,np.full(n,0.),f0,c0],True),round(time.time()-t,2),flush=True)
    v=np.r_[x,np.full(n,0.),0.,-.03];sc=np.r_[np.full(6,.12),.05,.4,.0,np.full(5,.2),np.full(n,.4),.4,.04];st=cma(S.ev,v,sc,lim,f'eschF_{tag}.pkl',seed);print('END',st['best'],S.ev(st['bv'],True),st['bv'].round(3).tolist())
