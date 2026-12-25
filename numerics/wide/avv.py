"""E-scheme, virt=0, weight one-sided: for Hermitian Y, <Y,(Lam_L+Lam_R)Y>=<Y,(al Lam_L+(2-al)Lam_R)Y>.  Hermiticity of Y dropped afterwards.
Lam = f*C + s*T + local(r) (matrix on Q).  px=1: keep the projection of x on Q;  px=0: drop it (needs al=0)."""
import sys,pickle
from esch import *
import esch as M0
KN=dict(F=[.05,.2,.6,1.5,4.,10.],Cl=[.03,.12,.4,1.,2.5,7.])
class AV:
    def __init__(s,name,lm,nb,px,nv=None):
        import eschF
        nv=nv or (0,)*(lm+1);s.nv=nv;s.S=(M0 if name=='Cl' else eschF).ES(lm,nb,(0,)*(lm+1));s.name=name;s.px=px;s.kn=np.array(KN[name]);A=s.S.A
        s.T=[A.bas[l].T@(.5*A.T+np.diag(l*(l+1)/(2*A.r**2)))@A.bas[l] for l in range(lm+1)];s.nl=len(s.kn);s.n=14+3+len(s.kn)+sum(nv)
    def ev(s,v,full=False):
        S=s.S;A=S.A;no=A.no;lm=A.lmax;b=A.bas;x=np.r_[v[:14],0.];x[7]=np.exp(x[7]);x[8]=abs(x[8]) if s.name=='Cl' else 0.;S.prep(x);C=S.Cm;th=x[8]
        f=1/(1+np.exp(-v[14]));sT=(1-f)/(1+np.exp(-v[15]));al=2/(1+np.exp(-v[16])) if s.px else 0.;lr=np.interp(np.log(A.r),np.log(s.kn),v[17:17+s.nl]);U=[];lv=v[17+s.nl:];t_=0;Lam=[]
        for l in range(lm+1):
            n=len(C[l]);u=np.eye(n);q=slice(no[l],n);Q=b[l][:,no[l]:];m=(Q*lr[:,None]).T@Q+f*C[l][q,q]+sT*s.T[l][q,q];ec,uc=np.linalg.eigh(C[l][q,q]);nvl=s.nv[l];m=uc.T@m@uc
            e,ur=np.linalg.eigh(m[nvl:,nvl:]);uu=uc.copy();uu[:,nvl:]=uc[:,nvl:]@ur;u[q,q]=uu;U.append(u);Lam.append(np.r_[np.zeros(no[l]),[ec[j]/(1+np.exp(-lv[t_+j])) for j in range(nvl)],e]);t_+=nvl
        vm=[(np.arange(len(L))>=no[l])&(np.arange(len(L))<no[l]+s.nv[l]) for l,L in enumerate(Lam)];rot=lambda X:[U[l].T@X[l]@U[l] for l in range(lm+1)];C=rot(C);Fb=rot(S.Fb);Vb=rot(S.Vb);out={};costs={};Ct=S.Ct;iv=S.jp;m0=U[1][no[1]:,no[1]:].T@S.m0;bb=[b[l]@U[l] for l in range(lm+1)];W={};P0=S.P0
        for k,P in Ct.P.items():
            M=np.zeros_like(S.W0[k])
            for i,(a,c) in enumerate(P.ch): o=slice(P.off[i],P.off[i+1]);M[o,o]=np.kron(U[a],U[c])
            W[k]=M.T@S.W0[k]@M
        Sy=S.SyQ;pf=float(np.linalg.eigvalsh(Sy.T@(P0.one([c-np.diag(L) for c,L in zip(C,Lam)])-W['0'])@Sy)[0]);lam0=min(L[no[l]:].min() for l,L in enumerate(Lam))+pf/2
        if lam0<=.003: return -5+lam0,dict(pf=pf,lam0=lam0)
        for k,P in Ct.P.items():
            pp,qqa=P.pp,P.qq;n=len(pp);wa=np.zeros(n);wc=np.zeros(n);q1=np.zeros(n,bool);q2=np.zeros(n,bool);vv=np.zeros(n,bool)
            for i,(a,c) in enumerate(P.ch):
                o=slice(P.off[i],P.off[i+1]);na,nc=len(Lam[a]),len(Lam[c]);wa[o]=np.repeat(Lam[a]+pf/2,nc);wc[o]=np.tile(Lam[c]+pf/2,na);q1[o]=np.repeat(np.arange(na)>=no[a],nc);q2[o]=np.tile(np.arange(nc)>=no[c],na);vv[o]=(vm[a][:,None]&vm[c][None]).ravel()
            Y=qqa&~vv;ii=~Y;Wd=W[k].copy();Wd[np.ix_(pp,qqa)]=0;Wd[np.ix_(qqa,pp)]=0;Hi=P.one(C)-Wd
            if full: out['ex'+k]=float(np.linalg.eigvalsh(Hi[np.ix_(ii,ii)])[0])
            for co,ro,wm,wp in ((q1&~q2,q2,wa,wc),(q2&~q1,q1,wc,wa)):
                r=Y if s.px else (ro&~vv);hv=np.where(vv,.5,1.);cv=co|vv;X=W[k][np.ix_(r,cv)]*hv[cv];w=(al*wm+(2-al)*wp)[r];Hi[np.ix_(cv,cv)]-=2*X.T@(X/w[:,None])
            Hi=Hi[np.ix_(ii,ii)];out[k]=float(np.linalg.eigvalsh(Hi)[0])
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
        em=min(out[k] for k in Ct.P);alw=S.gap0-A.eps*th;o=dict(pf=round(pf,4),lam0=round(lam0,3),sec={k:round(q,3) for k,q in out.items()},cp=round(float(S.cp),3),f=round(float(f),2),sT=round(float(sT),2),al=round(float(al),2),lr=v[17:17+s.nl].round(2).tolist(),Dc=round(float(S.Dc),4),allowed=round(float(alw),4),cost=None)
        if em<=.002: return -1+max(em,-3)-3*max(0,S.Dc-.05),o
        c=max(.5*sum(q if t=='fix' else ww[k]*q for k,(t,q) in costs.items()) for ww in Ct.ws)+S.Dc;o['cost']=round(float(c),4);return min(em,alw-c),o
if __name__=='__main__':
    name,lim,lm,nb,px,tag=sys.argv[1],float(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]),int(sys.argv[5]),sys.argv[6];nv=eval(sys.argv[7])
    S=AV(name,lm,nb,px,nv);fp=f'av_{name}_{tag}.pkl';best=None
    if not os.path.exists(fp):
        bv=pickle.load(open('e0_%s_v0.pkl'%name,'rb'))['bv']
        for f in (-1.5,0.,1.5):
            for st_ in (-3.,0.):
                for c0 in (-.05,0.,.1,.2,.3):
                    v=np.r_[bv[:14],f,st_,0.,np.full(len(S.kn),c0),np.zeros(sum(nv))];e=S.ev(v)
                    if best is None or e[0]>best[0]: best=(e[0],v);print(name,(f,st_,c0),e,flush=True)
        v=best[1]
    else: v=pickle.load(open(fp,'rb'))['bv']
    sc=np.r_[np.full(6,.06),.03,.2,.06,np.full(5,.1),.4,.4,.5,np.full(len(S.kn),.05),np.full(sum(nv),.4)]
    st=cma(S.ev,v,sc,lim,fp,3);print('END',st['best'],S.ev(st['bv'],True))
