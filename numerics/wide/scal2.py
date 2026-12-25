"""Valid scheme ("scaling trick", kappa=1).  Unknowns: x(14) , eps2, lam_core, lam_3s, lam_3p, s, tq.
 PF condition: lowest L=0 eigenvalue of H'(C-Lam) >= 0 ;  then q(zeta) >= 2 tr Lam zeta^2 - 2(1-eps2) tr M* K_P M.
 final: PP block exact (PP-QQ dropped) coupled to PQ with the simple diagonal weight."""
import sys,json,os,pickle,time,numpy as np
from scal import *
class S2(SC):
    def __init__(s,lm,nb,name='Cl'):
        super().__init__(lm,nb,9,name);A=s.A;no=A.no;lmx=A.lmax;b=A.bas;S=A.S;Pp=A.Pp
        s.KP=[]
        for l in range(lmx+1):
            K=np.zeros((A.N,A.N))
            for j in range(no[0]): K+=np.outer(S[:,j],S[:,j])*A.G[l]/(2*l+1)
            for j in range(no[1]):
                for kk in range(abs(l-1),l+2,2): K+=3*np.outer(Pp[:,j],Pp[:,j])*A.G[kk]*c3(l,kk,1)
            s.KP.append(b[l].T@K@b[l])
        P=s.Ct.P['0'];n=len(P.W);Sy=[]
        for i,(a,c) in enumerate(P.ch):
            m=b[a].shape[1]
            for p in range(m):
                for q in range(p,m): v=np.zeros(n);v[P.off[i]+p*m+q]+=1;v[P.off[i]+q*m+p]+=1;Sy.append(v/np.linalg.norm(v))
        s.Sy=np.array(Sy).T
    def H0(s,e2,Lam):
        P=s.P0;t=s.t;W=P.W;f=np.ones_like(W);PP=t==3;QQ=t==0;PQ=t==1;QP=t==2
        def setb(a,b,v): f[np.ix_(a,b)]=v
        setb(QQ,QQ,1/e2);setb(PP,PP,e2);setb(PP,QQ,e2);setb(QQ,PP,e2)
        for X in (PQ,QP): setb(PP,X,e2);setb(X,PP,e2)
        setb(PQ,QP,e2);setb(QP,PQ,e2);return P.one([c-l for c,l in zip(s.Cm,Lam)])-f*W
    def ev(s,v):
        x=np.r_[v[:14],0.].copy();x[7]=np.exp(x[7]);x[8]=abs(x[8]);e2=1/(1+np.exp(-v[14]));lc,l3s,l3p=np.exp(v[15:18]);sf=1/(1+np.exp(-v[18]));tq=v[19];s.prep(x);A=s.A;no=A.no;lm=A.lmax;C=s.Cm;Lam=[]
        for l in range(lm+1):
            n=len(C[l]);L=np.zeros((n,n));q=slice(no[l],n);L[q,q]=sf*C[l][q,q]+tq*np.eye(n-no[l])
            if l==0:
                for j in range(no[0]): L[j,j]=l3s if j==no[0]-1 else lc
            if l==1:
                for j in range(no[1]): L[j,j]=l3p if j==no[1]-1 else lc
            Lam.append(L)
        H=s.Sy.T@s.H0(e2,Lam)@s.Sy;pf=float(np.linalg.eigvalsh(H)[0]);th=x[8];Ct=s.Ct;b=A.bas;iv=s.jp;out={};costs={};R=[Lam[l]-(1-e2)*s.KP[l] for l in range(lm+1)];mw=min(np.linalg.eigvalsh(R[l][no[l]:,no[l]:])[0] for l in range(lm+1))+min(l3s,l3p,lc)
        if mw<=.005: return -5+mw,dict(mw=mw,pf=pf)
        # use pf<0 as an additive penalty: q >= 2 tr Lam zeta^2 + 2*pf/2... : subtract |pf|/2 from both sides of the weight
        sh=min(pf,0)/2
        for k,P in Ct.P.items():
            pp,qq=P.pp,P.qq;m=~(pp|qq);ii=pp|m;H=P.one(C)-P.W;D=np.zeros_like(H)
            for i,(a,c) in enumerate(P.ch):
                na,nc=b[a].shape[1],b[c].shape[1];Ra=R[a]+sh*np.eye(na);Rc=R[c]+sh*np.eye(nc);La=np.zeros((na,na));Lc=np.zeros((nc,nc))
                if a<2: La[:no[a],:no[a]]=Lam[a][:no[a],:no[a]]
                if c<2: Lc[:no[c],:no[c]]=Lam[c][:no[c],:no[c]]
                Qa=np.zeros((na,na));Qa[no[a]:,no[a]:]=Ra[no[a]:,no[a]:];Qc=np.zeros((nc,nc));Qc[no[c]:,no[c]:]=Rc[no[c]:,no[c]:];pa=np.diag((np.arange(na)<no[a])*1.);pc=np.diag((np.arange(nc)<no[c])*1.);qa=np.eye(na)-pa;qc=np.eye(nc)-pc
                o=slice(P.off[i],P.off[i+1]);D[o,o]=np.kron(La+sh*pa,qc)+np.kron(pa,Qc)+np.kron(Qa,pc)+np.kron(qa,Lc+sh*pc)
            H2=H.copy();H2[np.ix_(m,m)]=D[np.ix_(m,m)];Hi=H2[np.ix_(ii,ii)];e=np.linalg.eigvalsh(Hi);out[k]=float(e[0])
            if k=='1n' or min(out.values())<=.002: continue
            L=P.L;v_=np.zeros(P.off[-1]);i=P.ch.index((1,1));v_[P.off[i]:P.off[i+1]]=np.outer(np.eye(len(C[1]))[iv],np.eye(len(C[1]))[iv]).ravel();Wv=P.W@v_;phi=aL(1,1,L)*4*np.pi/(2*L+1)*A.Y(L,A.p**2);Jv=np.zeros(P.off[-1])
            for j,(a,c) in enumerate(P.ch): Jv[P.off[j]:P.off[j+1]]=aL(a,c,L)*((b[a]*phi[:,None]).T@b[c]).ravel()
            aa=np.zeros(P.off[-1]);av=np.r_[np.zeros(no[1]),-s.m0];MM=np.zeros((len(C[1]),)*2);MM[:,iv]+=av;MM[iv,:]+=av;aa[P.off[i]:P.off[i+1]]=MM.ravel();pm=P.m;sol=lambda y:float(y[ii]@np.linalg.solve(Hi,y[ii]));x0=(1+th)*pm*(Wv-2*Jv);x1=(1+th)*pm*Wv
            if L==0:
                base=np.zeros(P.off[-1])
                for j,(a,c) in enumerate(P.ch): base[P.off[j]:P.off[j+1]]=(-1)**a*np.sqrt(2*a+1)*(s.Fb[a]-s.Vb[a]).ravel()
                costs[0,0]=('fix',sol(np.sqrt(2)*pm*base-(x0+aa)/np.sqrt(6)))
            else: costs[L,0]=('w',sol(x0+aa))
            costs[L,1]=('w',sol(x1+aa))
        em=min(out.values());al=s.gap0-A.eps*th;o=dict(pf=round(pf,4),mw=round(mw,3),sec={k:round(v,3) for k,v in out.items()},cp=round(float(s.cp),3),e2=round(float(e2),3),lam=[round(float(q),3) for q in (lc,l3s,l3p,sf,tq)],Dc=round(float(s.Dc),4),allowed=round(float(al),4))
        if em<=.002: return -1+em-3*max(0,s.Dc-.05),o
        c=max(.5*sum(q if t=='fix' else ww[k]*q for k,(t,q) in costs.items()) for ww in Ct.ws)+s.Dc;o['cost']=round(float(c),4);return min(em,al-c),o
def cma(f,x0,scale,lim,fp,seed=1,s0=.3,pop=None):
    n=len(x0);rng=np.random.default_rng(seed);t0=time.time()
    st=pickle.load(open(fp,'rb')) if os.path.exists(fp) else dict(m=np.array(x0,float),s=s0,C=np.eye(n),pc=np.zeros(n),ps=np.zeros(n),best=-1e9,bv=np.array(x0,float),g=0)
    lam=pop or 4+int(3*np.log(n))+4;mu=lam//2;w=np.log(mu+.5)-np.log(np.arange(1,mu+1));w/=w.sum();me=1/np.sum(w**2);cc=(4+me/n)/(n+4+2*me/n);cs=(me+2)/(n+me+5);c1=2/((n+1.3)**2+me);cmu=min(1-c1,2*(me-2+1/me)/((n+2)**2+me));ds=1+2*max(0,np.sqrt((me-1)/(n+1))-1)+cs;chi=np.sqrt(n)*(1-1/(4*n)+1/(21*n*n));last=0
    while time.time()-t0<lim:
        D,Q=np.linalg.eigh(st['C']);D=np.sqrt(np.maximum(D,1e-14));Y=(rng.normal(size=(lam,n))*D)@Q.T;fs=[]
        for y_ in Y:
            try: fs.append(f(st['m']+st['s']*scale*y_)[0])
            except np.linalg.LinAlgError: fs.append(-1e6)
        fs=np.array(fs);o=np.argsort(-fs);Y=Y[o]
        if fs[o[0]]>st['best']: st['best']=fs[o[0]];st['bv']=st['m']+st['s']*scale*Y[0]
        dy=w@Y[:mu];st['m']=st['m']+st['s']*scale*dy;st['ps']=(1-cs)*st['ps']+np.sqrt(cs*(2-cs)*me)*(Q@((Q.T@dy)/D));hs=np.linalg.norm(st['ps'])/np.sqrt(1-(1-cs)**(2*(st['g']+1)))<(1.4+2/(n+1))*chi
        st['pc']=(1-cc)*st['pc']+hs*np.sqrt(cc*(2-cc)*me)*dy;st['C']=(1-c1-cmu)*st['C']+c1*(np.outer(st['pc'],st['pc'])+(1-hs)*cc*(2-cc)*st['C'])+cmu*(Y[:mu].T*w)@Y[:mu];st['s']*=np.exp(cs/ds*(np.linalg.norm(st['ps'])/chi-1));st['g']+=1
        if time.time()-last>40: last=time.time();pickle.dump(st,open(fp+'.t','wb'));os.replace(fp+'.t',fp);print(round(time.time()-t0),st['g'],'sig %.3f best %.4f'%(st['s'],st['best']),f(st['bv'])[1],flush=True)
    return st
if __name__=='__main__':
    tag,seed,lim,lm,nb=sys.argv[1],int(sys.argv[2]),float(sys.argv[3]),int(sys.argv[4]),int(sys.argv[5]);S=S2(lm,nb);x=np.array(json.load(open('pf4_w.json'))['x'])[:14];x[7]=np.log(x[7]);v=np.r_[x,2.,np.log([2.,.15,.1]),-1.,0.];t=time.time();print(S.ev(v),round(time.time()-t,2),flush=True)
    sc=np.r_[np.full(6,.12),.05,.4,.12,np.full(5,.25),.6,np.full(3,.4),.6,.05];st=cma(S.ev,v,sc,lim,f'scal2_{tag}.pkl',seed);print('END',st['best'],S.ev(st['bv']),st['bv'].round(3).tolist())
