"""Finite-rank bound scheme: H''=K+K-V+om+om >= S (Schur complement) on (P+B)^2, zero elsewhere; one-body D=C-K-om >= Chat_B + 0."""
import sys,pickle,time
from sosb import *
import gen_atom4,eschF
import scipy.linalg as sl
ROT={}
_old=gen_atom4.At.__init__
def _new(s,*a,**k):
    _old(s,*a,**k)
    if 'B' in ROT:
        s.lmax=k.get('lmax',s.lmax);s.bas=[]
        for l in range(s.lmax+1):
            O=s.occ[l] if l<len(s.occ) else np.zeros((s.N,0));cols=[]
            for z in list(ROT['B'][l])+list(ROT['W'][l]): cols.append(s.r**(l+1)*np.exp(-s.r*z)*s.sw)
            M=np.array(cols).T;M/=np.linalg.norm(M,axis=0)
            for _ in (0,1): M-=O@(O.T@M)
            q=[];cnt=[0,0];nB=len(ROT['B'][l])
            for j in range(M.shape[1]):
                u=M[:,j].copy();n0=np.linalg.norm(u)
                for _ in (0,1,2):
                    if q: Qm=np.array(q).T;u-=Qm@(Qm.T@u)
                    u-=O@(O.T@u)
                n=np.linalg.norm(u)
                if n>1e-4*n0: q.append(u/n);cnt[0 if j<nB else 1]+=1
            s.bas.append(np.concatenate([O,np.array(q).T],1));ROT.setdefault('nB',{})[l]=cnt[0]
    elif ROT:
        for l,u in ROT.items():
            n0=s.no[l];s.bas[l]=np.concatenate([s.bas[l][:,:n0],s.bas[l][:,n0:]@u],1)
gen_atom4.At.__init__=_new
KNA=dict(Cl=np.array([.01,.04,.1,.2,.4,.7,1.2,2.,3.5,6.,12.]),F=np.array([.02,.06,.15,.3,.55,.9,1.5,2.5,4.,7.,14.]))
def getx(name,v): x=np.r_[v[:14],0.];x[7]=np.exp(x[7]);x[8]=abs(x[8]) if name=='Cl' else 0.;return x
class FRB:
    def __init__(s,name,lm,nb,nB,v0):
        global ROT
        ROT.clear();mk=lambda:(M0 if name=='Cl' else eschF).ES(lm,nb,(0,)*(lm+1))
        if isinstance(nB,dict): ROT.update(nB);S=mk();nB=[ROT['nB'][l] for l in range(lm+1)];ROT.clear()
        else: S=mk();S.prep(getx(name,v0));no=S.A.no;ROT.update({l:np.linalg.eigh(S.Cm[l][no[l]:,no[l]:])[1] for l in range(lm+1)});S=mk();ROT.clear()
        no=S.A.no
        s.S=S;s.name=name;s.nB=nB;A=s.A=S.A;s.Q=KQ(A);s.kn=KNA[name];lr=np.log(s.Q.r);lk=np.log(s.kn);n=len(lk);s.idx=np.clip(np.searchsorted(lk,lr)-1,0,n-2);s.t=np.clip((lr-lk[s.idx])/(lk[s.idx+1]-lk[s.idx]),0,1);s.sec={}
        for k,P in S.Ct.P.items():
            N=len(P.pp);bb=np.zeros(N,bool);q1=np.zeros(N,bool);q2=np.zeros(N,bool)
            for i,(a,c) in enumerate(P.ch):
                o=slice(P.off[i],P.off[i+1]);na,nc=A.bas[a].shape[1],A.bas[c].shape[1];ba=np.arange(na)<no[a]+nB[a];bc=np.arange(nc)<no[c]+nB[c];bb[o]=(ba[:,None]&bc[None]).ravel()
            s.sec[k]=bb
    def simpleK(s,p):
        A_,k,ep=np.exp(p);r=s.Q.r;a=A_*(1-np.exp(-k*r));b=(1+ep)**2/(8*A_)*(1+1/(k*r));return s.Q.K(a,b-1/(8*a))
    def itp(s,y): return np.exp((1-s.t)*y[s.idx]+s.t*y[s.idx+1])
    def ev(s,v,full=False):
        S=s.S;A=s.A;no=A.no;lm=A.lmax;b=A.bas;x=getx(s.name,v);S.prep(x);C=S.Cm;th=x[8];nk=len(s.kn);K=s.simpleK(v[14:17]) if len(v)==17 else s.Q.K(s.itp(v[14:14+nk]),s.itp(v[14+nk:14+2*nk]));Ch=[];dw=[]
        for l in range(lm+1):
            D=C[l]-K[l];m=no[l]+s.nB[l];Dw=D[m:,m:]
            if len(Dw):
                e=np.linalg.eigvalsh(Dw)[0];dw.append(float(e))
                if e<=.002: continue
                h=D[:m,:m]-D[:m,m:]@np.linalg.solve(Dw,D[m:,:m])
            else: h=D
            H=np.zeros_like(D);H[:m,:m]=h;Ch.append(H)
        if min(dw+[1])<=.002: return -5+min(dw),dict(dw=np.round(dw,3))
        out={};costs={};Ct=S.Ct;iv=S.jp;Fb=S.Fb;Vb=S.Vb;m0=S.m0
        for k,P in Ct.P.items():
            W=S.W0[k];bb=s.sec[k];pp=P.pp;qq=P.qq;H2=P.one(K)-W;z=~bb;cz=sl.cho_factor(H2[np.ix_(z,z)],lower=True,overwrite_a=True,check_finite=False);Hb=H2[np.ix_(bb,bb)];X=H2[np.ix_(z,bb)];Y=sl.solve_triangular(cz[0],X,lower=True,check_finite=False);SS=Hb-Y.T@Y
            F=P.one(Ch)[np.ix_(bb,bb)]+SS;Ex=(P.one(C)-W)[np.ix_(bb,bb)];p=pp[bb];q=qq[bb];m=~p&~q;F[p]=0;F[:,p]=0
            F[np.ix_(p,p)]=Ex[np.ix_(p,p)];F[np.ix_(p,m)]=Ex[np.ix_(p,m)];F[np.ix_(m,p)]=Ex[np.ix_(m,p)]
            eq=np.linalg.eigvalsh(F[np.ix_(q,q)])[0]
            if eq<=.002: out[k]=eq-1;out['q'+k]=eq;continue
            ii=~q;Hi=F[np.ix_(ii,ii)]-F[np.ix_(ii,q)]@np.linalg.solve(F[np.ix_(q,q)],F[np.ix_(q,ii)]);out[k]=float(np.linalg.eigvalsh(Hi)[0])
            if full:
                out['q'+k]=float(eq);ex=Ex.copy();ex[np.ix_(p,q)]=0;ex[np.ix_(q,p)]=0;out['ex'+k]=float(np.linalg.eigvalsh(ex[np.ix_(ii,ii)]-ex[np.ix_(ii,q)]@np.linalg.solve(ex[np.ix_(q,q)],ex[np.ix_(q,ii)]))[0])
            if k=='1n' or min(out[j] for j in Ct.P if j in out)<=.002: continue
            L=P.L;v_=np.zeros(P.off[-1]);i=P.ch.index((1,1));n1=len(C[1]);v_[P.off[i]:P.off[i+1]]=np.outer(np.eye(n1)[iv],np.eye(n1)[iv]).ravel();Wv=W@v_;phi=aL(1,1,L)*4*np.pi/(2*L+1)*A.Y(L,A.p**2);Jv=np.zeros(P.off[-1])
            for j,(a_,c) in enumerate(P.ch): Jv[P.off[j]:P.off[j+1]]=aL(a_,c,L)*((b[a_]*phi[:,None]).T@b[c]).ravel()
            aa=np.zeros(P.off[-1]);av=np.r_[np.zeros(no[1]),-m0];MM=np.zeros((n1,)*2);MM[:,iv]+=av;MM[iv,:]+=av;aa[P.off[i]:P.off[i+1]]=MM.ravel();pm=P.m;sol=lambda y:float(y[bb][ii]@np.linalg.solve(Hi,y[bb][ii]));x0=(1+th)*pm*(Wv-2*Jv);x1=(1+th)*pm*Wv
            if L==0:
                base=np.zeros(P.off[-1])
                for j,(a_,c) in enumerate(P.ch): base[P.off[j]:P.off[j+1]]=(-1)**a_*np.sqrt(2*a_+1)*(Fb[a_]-Vb[a_]).ravel()
                costs[0,0]=('fix',sol(np.sqrt(2)*pm*base-(x0+aa)/np.sqrt(6)))
            else: costs[L,0]=('w',sol(x0+aa))
            costs[L,1]=('w',sol(x1+aa))
        em=min(out[k] for k in Ct.P);alw=S.gap0-A.eps*th;o=dict(sec={k:round(float(q),3) for k,q in out.items()},dw=np.round(dw,3).tolist(),cp=round(float(S.cp),3),Dc=round(float(S.Dc),4),allowed=round(float(alw),4),cost=None)
        if em<=.002: return -1+max(em,-3)-3*max(0,S.Dc-.05),o
        c=max(.5*sum(q if t=='fix' else ww[k]*q for k,(t,q) in costs.items()) for ww in Ct.ws)+S.Dc;o['cost']=round(float(c),4);return min(em,alw-c),o
def start(s,v0,om0=.01):
    """a(r) maximising the lowest eigenvalue of C-K on w"""
    from kaopt import opt
    S=s.S;S.prep(getx(s.name,v0));no2=[s.A.no[l]+s.nB[l] for l in range(s.A.lmax+1)];C=[c for c in S.Cm]
    y,e,el=opt(s.Q,C,no2,s.kn);print('min(C-K_a) on w: %.4f'%e,np.round(el,3),'a',np.exp(y).round(3).tolist(),flush=True);return y,e
if __name__=='__main__':
    name,lm,nb,nB=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),eval(sys.argv[4]);v0=pickle.load(open('e0_%s_v0.pkl'%name,'rb'))['bv'][:14]
    s=FRB(name,lm,nb,nB,v0);y,e=start(s,v0)
    for om in (.001,.01,.03,.06):
        if om>=e: break
        t=time.time();print(name,lm,nb,nB,'om',om,s.ev(np.r_[v0,y,np.full(len(s.kn),np.log(om))],True),round(time.time()-t,1),flush=True)
