"""final slack for F with the dual bound for the sources (A-M coupling and linear terms)"""
from frb import *
from frt import cfg
class FIN:
    def __init__(s,lm,nbB,rg,ext=(.12,60,8),v0=None):
        v0=pickle.load(open('e0_F_v0.pkl','rb'))['bv'][:14] if v0 is None else v0
        s.F=FRB('F',lm,8,cfg('F',lm,nbB,rg,ext),v0);s.S=s.F.S;s.A=s.F.A;s.lm=lm;s.no=[s.A.no[l] for l in range(lm+1)];s.T=[k*np.outer(np.arange(len(k))>=s.no[l],np.arange(len(k))>=s.no[l]) for l,k in enumerate(s.F.Q.K(np.ones(len(s.F.Q.r)),-1/8))]
    def ev(s,v,eps,t,tau,dual=True,full=False,th=0.,akap=(.8,.6)):
        S=s.S;A=s.A;no=s.no;b=A.bas;S.prep(getx('F',v));C=S.Cm;rq=s.F.Q.r;aa_=akap[0]*(1-np.exp(-akap[1]*rq/akap[0]));KA=s.F.Q.K(aa_,((1+eps)**2-1)/(8*aa_));out={};costs={};Ct=S.Ct;iv=S.jp;Fb=S.Fb;Vb=S.Vb;m0=S.m0;h0=[]
        for k,P in Ct.P.items():
            W=S.W0[k];bb=s.F.sec[k];pp=P.pp;qq=P.qq;Hx=P.one(C)-W;R=np.where(~pp)[0];G_=bb[R];ys=[];L=P.L
            if k!='1n':
                v_=np.zeros(P.off[-1]);i=P.ch.index((1,1));n1=len(C[1]);v_[P.off[i]:P.off[i+1]]=np.outer(np.eye(n1)[iv],np.eye(n1)[iv]).ravel();Wv=W@v_;phi=aL(1,1,L)*4*np.pi/(2*L+1)*A.Y(L,A.p**2);Jv=np.zeros(P.off[-1])
                for j,(a_,c) in enumerate(P.ch): Jv[P.off[j]:P.off[j+1]]=aL(a_,c,L)*((b[a_]*phi[:,None]).T@b[c]).ravel()
                aa=np.zeros(P.off[-1]);av=np.r_[np.zeros(no[1]),-m0];MM=np.zeros((n1,)*2);MM[:,iv]+=av;MM[iv,:]+=av;aa[P.off[i]:P.off[i+1]]=MM.ravel();pm=P.m;x0=pm*(Wv-2*Jv);x1=pm*Wv
                if L==0:
                    base=np.zeros(P.off[-1])
                    for j,(a_,c) in enumerate(P.ch): base[P.off[j]:P.off[j+1]]=(-1)**a_*np.sqrt(2*a_+1)*(Fb[a_]-Vb[a_]).ravel()
                    ys.append(((0,0),'fix',np.sqrt(2)*pm*base-(x0+aa)/np.sqrt(6)))
                else: ys.append(((L,0),'w',x0+aa))
                ys.append(((L,1),'w',x1+aa))
            LA=(W-P.one(C))[:,pp].copy();LA[qq]=0;src=np.c_[LA,np.array([y[2] for y in ys]).T] if ys else LA;LR=src[R];HR_=Hx[np.ix_(R,R)]
            if dual:
                WW=(eps*W+2*t*np.eye(len(W))+tau*P.one(s.T)+(th*(P.one(KA)-(1+eps)*W) if th else 0))[np.ix_(R,R)];H0=HR_-WW
                if full: h0.append(round(float(sl.eigh(H0,eigvals_only=True,subset_by_index=[0,0])[0]),4))
                HG=H0[:,G_];X=sl.solve(WW,np.c_[HG,LR],assume_a='pos');ng=HG.shape[1];M=H0[np.ix_(G_,G_)]+HG.T@X[:,:ng];rh=HG.T@X[:,ng:];G=LR.T@X[:,ng:]-rh.T@sl.solve(M,rh,assume_a='pos')
            else: G=LR.T@sl.solve(HR_,LR,assume_a='pos')
            na=int(pp.sum());Qp=(P.one(C)-W)[np.ix_(pp,pp)]-G[:na,:na]
            if na: e=float(np.linalg.eigvalsh(Qp)[0]);out[k]=e
            if out.get(k,1)<=.001: continue
            for q,(key,ty,y) in enumerate(ys):
                bA=y[pp]+G[:na,na+q];costs[key]=(ty,float(G[na+q,na+q]+bA@np.linalg.solve(Qp,bA)))
        em=min(out.values());alw=S.gap0;o=dict(sec={k:round(q,4) for k,q in out.items()},Dc=round(float(S.Dc),4),allowed=round(float(alw),4),h0=h0,cost=None)
        if em<=.001: return -1+max(em,-3),o
        c=max(.5*sum(q if t_=='fix' else ww[k]*q for k,(t_,q) in costs.items()) for ww in Ct.ws)+S.Dc;o['cost']=round(float(c),4);return min(em,alw-c),o
if __name__=='__main__':
    f=FIN(4,(8,8,7,6,5),(.25,40))
    for nm in ('e0_F_v0.pkl','frs_F_s1.pkl'):
        v=pickle.load(open(nm,'rb'))['bv'][:14];print(nm,'exact',f.ev(v,0,0,0,False),flush=True)
        for e,t,ta in ((.02,.015,.03),(.05,.01,.02),(.02,.005,.04)): print('  eps %g t %g tau %g'%(e,t,ta),f.ev(v,e,t,ta,True,True),flush=True)
