"""E-scheme, virt=0, weight on QQ = LOCAL function Lam(r) (plus optional f*C).  PF condition (C-Lam)+(C-Lam)-V >= pf on QQ, weight Lam_a+Lam_b+min(pf,0)."""
import sys,pickle
from esch import *
import esch as M0
KN=dict(F=[.02,.08,.25,.6,1.2,2.5,5.,10.],Cl=[.015,.05,.15,.4,.9,1.8,3.5,7.])
class LW:
    def __init__(s,name,lm,nb,fC=False):
        import eschF
        s.S=(M0 if name=='Cl' else eschF).ES(lm,nb,(0,)*(lm+1));s.name=name;s.kn=np.array(KN[name]);s.fC=fC;s.n=14+len(s.kn)+1
    def lamr(s,y): return np.exp(np.interp(np.log(s.S.A.r),np.log(s.kn),y))
    def ev(s,v,full=False):
        S=s.S;A=S.A;no=A.no;lm=A.lmax;b=A.bas;x=np.r_[v[:14],0.];x[7]=np.exp(x[7]);x[8]=abs(x[8]) if s.name=='Cl' else 0.;S.prep(x);C=S.Cm;th=x[8];f=1/(1+np.exp(-v[-1])) if s.fC else 0.;lr=s.lamr(v[14:-1]);U=[];Lam=[]
        for l in range(lm+1):
            n=len(C[l]);u=np.eye(n);q=slice(no[l],n);Q=b[l][:,no[l]:];m=(Q*lr[:,None]).T@Q+f*C[l][q,q];e,uu=np.linalg.eigh(m);u[q,q]=uu;U.append(u);Lam.append(np.r_[np.zeros(no[l]),e])
        rot=lambda X:[U[l].T@X[l]@U[l] for l in range(lm+1)];C=rot(C);Fb=rot(S.Fb);Vb=rot(S.Vb);out={};costs={};Ct=S.Ct;iv=S.jp;m0=U[1][no[1]:,no[1]:].T@S.m0;bb=[b[l]@U[l] for l in range(lm+1)];W={};P0=S.P0
        for k,P in Ct.P.items():
            M=np.zeros_like(S.W0[k])
            for i,(a,c) in enumerate(P.ch): o=slice(P.off[i],P.off[i+1]);M[o,o]=np.kron(U[a],U[c])
            W[k]=M.T@S.W0[k]@M
        Sy=S.SyQ;pf=float(np.linalg.eigvalsh(Sy.T@(P0.one([c-np.diag(L) for c,L in zip(C,Lam)])-W['0'])@Sy)[0])
        for k,P in Ct.P.items():
            pp,Y=P.pp,P.qq;w=np.zeros(len(pp))
            for i,(a,c) in enumerate(P.ch): o=slice(P.off[i],P.off[i+1]);w[o]=(Lam[a][:,None]+Lam[c][None]).ravel()+min(pf,0)
            ii=~Y;Wd=W[k].copy();Wd[np.ix_(pp,Y)]=0;Wd[np.ix_(Y,pp)]=0;H=P.one(C)-Wd;X=H[np.ix_(Y,ii)]
            if w[Y].min()<=.003: return -5+w[Y].min(),dict(pf=pf,w=w[Y].min())
            Hi=H[np.ix_(ii,ii)]-X.T@(X/w[Y][:,None]);out[k]=float(np.linalg.eigvalsh(Hi)[0])
            if full: out['ex'+k]=float(np.linalg.eigvalsh(H[np.ix_(ii,ii)])[0])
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
        em=min(out[k] for k in Ct.P);alw=S.gap0-A.eps*th;o=dict(pf=round(pf,4),sec={k:round(q,3) for k,q in out.items()},cp=round(float(S.cp),3),lr=np.exp(v[14:-1]).round(3).tolist(),f=round(float(f),2),Dc=round(float(S.Dc),4),allowed=round(float(alw),4),cost=None)
        if em<=.002: return -1+max(em,-3)-3*max(0,S.Dc-.05),o
        c=max(.5*sum(q if t=='fix' else ww[k]*q for k,(t,q) in costs.items()) for ww in Ct.ws)+S.Dc;o['cost']=round(float(c),4);return min(em,alw-c),o
if __name__=='__main__':
    name,lim,lm,nb,fC,tag=sys.argv[1],float(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]),int(sys.argv[5]),sys.argv[6]
    S=LW(name,lm,nb,bool(fC));bv=pickle.load(open('e0_%s_v0.pkl'%name,'rb'))['bv'];best=None
    for c0 in (.03,.06,.1,.2,.3):
        for c2 in (.05,.1,.2,.4):
            for p in (1.,1.5,2.):
                v=np.r_[bv[:14],np.log(c0+c2/S.kn**p),-1.5];e=S.ev(v)
                if best is None or e[0]>best[0]: best=(e[0],v,(c0,c2,p));print(name,(c0,c2,p),e,flush=True)
    sc=np.r_[np.full(6,.06),.03,.2,.06,np.full(5,.1),np.full(len(S.kn),.4),.6]
    st=cma(S.ev,best[1],sc,lim,f'lw_{name}_{tag}.pkl',3);print('END',st['best'],S.ev(st['bv'],True))
