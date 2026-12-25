"""final slack with exact block Pi x Pi, Pi = P + nB functions; crude bound only on the rest"""
from e1n import *
from frb import *
class NF2(NF):
    def ev2(s,v,eps,t,th,nP,akap=(.8,.5),nG=None):
        """nP = extra functions per l in Pi (first ones of the basis after P); trial products from the B basis"""
        S=s.S;A=s.A;no=[A.no[l] if l<len(A.no) else 0 for l in range(s.lm+1)];b=A.bas;S.prep(getx('F',v));C=S.Cm;rq=s.F.Q.r;aa_=akap[0]*(1-np.exp(-akap[1]*rq/akap[0]));KA=s.F.Q.K(aa_,((1+eps)**2-1)/(8*aa_));out={};costs={};Ct=S.Ct;iv=S.jp;Fb=S.Fb;Vb=S.Vb;m0=S.m0;h0=[]
        for k,P in Ct.P.items():
            W=S.W0[k];bb=s.F.sec[k];pp=P.pp;qq=P.qq;Hx=P.one(C)-W;L=P.L;ys=[]
            pi=np.zeros(P.off[-1],bool)
            for j,(a_,c) in enumerate(P.ch): M_=np.zeros((b[a_].shape[1],b[c].shape[1]),bool);M_[:no[a_]+nP[a_],:no[c]+nP[c]]=1;pi[P.off[j]:P.off[j+1]]=M_.ravel()
            be=np.where(pi&~pp)[0];R=np.where(~pi)[0]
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
            LA=(W-P.one(C))[:,pp].copy();LA[qq]=0;src=np.c_[LA,np.array([y[2] for y in ys]).T] if ys else LA;SS=np.c_[src[R],-Hx[np.ix_(R,be)]];nl=src.shape[1]
            WW=(eps*W+2*t*np.eye(len(W))+th*(P.one(KA)-(1+eps)*W))[np.ix_(R,R)];H0=Hx[np.ix_(R,R)]-WW
            if getattr(s,'full',0): h0.append(round(float(sl.eigh(H0,eigvals_only=True,subset_by_index=[0,0])[0]),4))
            G_=bb[R];HG=H0[:,G_];X=sl.solve(WW,np.c_[HG,SS],assume_a='pos');ng=HG.shape[1];M=H0[np.ix_(G_,G_)]+HG.T@X[:,:ng];rh=HG.T@X[:,ng:];Gd=SS.T@X[:,ng:]-rh.T@sl.solve(M,rh,assume_a='pos')
            G=Gd[:nl,:nl]
            if len(be):
                Mb=Hx[np.ix_(be,be)]-Gd[nl:,nl:];eb=float(np.linalg.eigvalsh(Mb)[0]);out[k+'b']=eb
                if eb<=1e-4: continue
                Yb=src[be]+Gd[nl:,:nl];G=G+Yb.T@np.linalg.solve(Mb,Yb)
            na=int(pp.sum());Qp=(P.one(C)-W)[np.ix_(pp,pp)]-G[:na,:na]
            if na: e=float(np.linalg.eigvalsh(Qp)[0]);out[k]=e
            if out.get(k,1)<=.001: continue
            for q,(key,ty,y) in enumerate(ys):
                bA=y[pp]+G[:na,na+q];costs[key]=(ty,float(G[na+q,na+q]+bA@np.linalg.solve(Qp,bA)))
        em=min(out.values());alw=S.gap0;o=dict(sec={k:round(q,3) for k,q in out.items()},Dc=round(float(S.Dc),4),h0=h0,cost=None)
        if em<=1e-4: return -1+max(em,-3),o
        c=max(.5*sum(q if t_=='fix' else ww[k]*q for k,(t_,q) in costs.items()) for ww in Ct.ws)+S.Dc;o['cost']=round(float(c),4);return min(em,alw-c),o
if __name__=='__main__':
    st=pickle.load(open('snap_b1.pkl','rb'));v=st['bv'];w=np.zeros(14);w[:6]=v[:6];w[6]=v[6];w[7]=np.log(2e-4);w[9:14]=v[7:12];th=.05+.25/(1+np.exp(-v[12]));eps=np.exp(v[13])
    for nb,rg in (((2,2,2,2,2),(.6,4)),((3,3,3,3,3),(.6,6)),((4,4,4,4,3),(.5,9)),((6,6,5,4,4),(.3,15))):
        h=NF2(4,nb,rg,ext=(.12,60,6));h.fitW();h.mix={(1,0):'m0',(0,0):'zero'};h.full=1
        for t in (.003,.02,.035): print('trial basis',nb,rg,'t',t,h.ev2(w,eps,t,th,(2,2,0,0,0)),flush=True)
