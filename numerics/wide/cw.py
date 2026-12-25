"""E-scheme, virt=0, weight on QQ = one constant w0 = lowest eigenvalue of (C+C-V) on QQ.
mode 0: exact elimination with constant weight;  mode 1: no symmetrisation gain (factor 2);  mode 2: also drop the projection of the x coordinate."""
import sys,pickle
name=sys.argv[1];mode=int(sys.argv[2]);lim=float(sys.argv[3]);lm=int(sys.argv[4]);nb=int(sys.argv[5])
import esch as M
if name=='F': import eschF as M
from esch import *
class CW(M.ES):
    def __init__(s,lm,nb): 
        if name=='Cl': super().__init__(lm,nb,(0,)*(lm+1))
        else: super().__init__(lm,nb,(0,)*(lm+1))
    def ev(s,v,full=False):
        A=s.A;no=A.no;lm=A.lmax;b=A.bas;x=np.r_[v[:14],0.];x[7]=np.exp(x[7]);x[8]=abs(x[8]);s.prep(x);C=s.Cm;th=x[8];Fb=s.Fb;Vb=s.Vb;bb=b;out={};costs={};Ct=s.Ct;iv=s.jp;m0=s.m0;P0=s.P0;Sy=s.SyQ
        w0=float(np.linalg.eigvalsh(Sy.T@(P0.one(C)-s.W0['0'])@Sy)[0])
        if w0<.02: return -5+w0,dict(w0=w0)
        for k,P in Ct.P.items():
            W=s.W0[k];pp,qq=P.pp,P.qq;ii=~qq;Wd=W.copy();Wd[np.ix_(pp,qq)]=0;Wd[np.ix_(qq,pp)]=0;H=P.one(C)-Wd;H0=H[np.ix_(ii,ii)]
            if mode==0: X=H[np.ix_(qq,ii)];Hi=H0-X.T@X/w0
            else:
                q1=np.zeros(len(pp),bool);q2=np.zeros(len(pp),bool)
                for i,(a,c) in enumerate(P.ch):
                    o=slice(P.off[i],P.off[i+1]);na=b[a].shape[1];nc=b[c].shape[1];ia=np.arange(na)>=no[a];ic=np.arange(nc)>=no[c];q1[o]=np.repeat(ia,nc);q2[o]=np.tile(ic,na)
                Hi=H.copy()
                for (co,ro) in ((q1&~q2,q2),(q2&~q1,q1)):
                    r=qq if mode==1 else ro;X=W[np.ix_(r,co)];Hi[np.ix_(co,co)]-=2*X.T@X/w0
                Hi=Hi[np.ix_(ii,ii)]
            out[k]=float(np.linalg.eigvalsh(Hi)[0])
            if full: out['ex'+k]=float(np.linalg.eigvalsh(H0)[0])
            if k=='1n' or min(out[j] for j in Ct.P if j in out)<=.002: continue
            L=P.L;v_=np.zeros(P.off[-1]);i=P.ch.index((1,1));v_[P.off[i]:P.off[i+1]]=np.outer(np.eye(len(C[1]))[iv],np.eye(len(C[1]))[iv]).ravel();Wv=W@v_;phi=aL(1,1,L)*4*np.pi/(2*L+1)*A.Y(L,A.p**2);Jv=np.zeros(P.off[-1])
            for j,(a,c) in enumerate(P.ch): Jv[P.off[j]:P.off[j+1]]=aL(a,c,L)*((bb[a]*phi[:,None]).T@bb[c]).ravel()
            aa=np.zeros(P.off[-1]);av=np.r_[np.zeros(no[1]),-m0];MM=np.zeros((len(C[1]),)*2);MM[:,iv]+=av;MM[iv,:]+=av;aa[P.off[i]:P.off[i+1]]=MM.ravel();pm=P.m;sol=lambda y:float(y[ii]@np.linalg.solve(Hi,y[ii]));x0=(1+th)*pm*(Wv-2*Jv);x1=(1+th)*pm*Wv
            if L==0:
                base=np.zeros(P.off[-1])
                for j,(a,c) in enumerate(P.ch): base[P.off[j]:P.off[j+1]]=(-1)**a*np.sqrt(2*a+1)*(Fb[a]-Vb[a]).ravel()
                costs[0,0]=('fix',sol(np.sqrt(2)*pm*base-(x0+aa)/np.sqrt(6)))
            else: costs[L,0]=('w',sol(x0+aa))
            costs[L,1]=('w',sol(x1+aa))
        em=min(out[k] for k in Ct.P);alw=s.gap0-A.eps*th;o=dict(w0=round(w0,4),sec={k:round(q,3) for k,q in out.items()},cp=round(float(s.cp),3),Dc=round(float(s.Dc),4),allowed=round(float(alw),4),cost=None)
        if em<=.002: return -1+em-3*max(0,s.Dc-.05),o
        c=max(.5*sum(q if t=='fix' else ww[k]*q for k,(t,q) in costs.items()) for ww in Ct.ws)+s.Dc;o['cost']=round(float(c),4);return min(em,alw-c),o
if __name__=='__main__':
    S=CW(lm,nb);pk,ne=('eschF_v332.pkl',11) if name=='F' else ('esch_v221.pkl',7);bv=pickle.load(open(pk,'rb'))['bv'];v=bv[:14]
    t=time.time();print(name,mode,S.ev(v,True),round(time.time()-t,2),flush=True)
    sc=np.r_[np.full(6,.08),.04,.3,.08,np.full(5,.12)];st=cma(S.ev,v,sc,lim,f'cw_{name}_{mode}.pkl',3);print('END',st['best'],S.ev(st['bv'],True))
