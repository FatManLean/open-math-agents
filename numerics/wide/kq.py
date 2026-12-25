"""effective M problem: QxQ eliminated by the fixed-y inequality with sources"""
import sys
from pi5 import *
from lw import vec
from scipy.optimize import minimize
LMX=[4]
class KQ:
    def __init__(s,fn,nb=(4,)*5,rg=(.25,40),ext=(.12,60,8),ys=None,v=None):
        s.g=g=NF2(LMX[0],nb,rg,ext=ext);s.v=vec(fn) if v is None else v;g.vfit=None if v is None else np.r_[v[:7],np.log(1e3),v[8:]];g.fitW();g.mix={(1,0):'m0',(0,0):'zero'};g.S.prep(getx('F',s.v));s.Q=g.F.Q;s.no=list(g.no);s.ys=ys if ys is not None else np.r_[.03,.08,.14,.22,.32,.45,.62,.85,1.15,1.6,2.2,3.,4.2,6.,8.5,12.,18.,28.];s.n=len(s.ys);s.V=[[Vy(g.F,y,m) for m in (0,1)] for y in s.ys];s.H=np.array([np.interp(s.Q.r,s.ys,np.eye(s.n)[i]) for i in range(s.n)]);s.HU=[np.array([(s.Q.U[l][s.no[l]:]*(h*s.Q.w))@s.Q.U[l][s.no[l]:].T for h in s.H]) for l in range(LMX[0]+1)]
        # angular matrices of C^k between channels for the K operator are built in sector()
    def setC(s,v): s.v=v;s.g.S.prep(getx('F',v))
    def T(s,rho,iy,m,c=1.):
        no=s.no;C=s.g.S.Cm;ls=range(m,LMX[0]+1);D=[C[l][no[l]:,no[l]:]-np.tensordot(rho,s.HU[l],1)+rho[iy]*np.eye(len(C[l])-no[l]) for l in ls];sz=[len(C[l]) for l in ls];off=np.cumsum([0]+sz);q=np.concatenate([np.arange(off[j]+no[l],off[j+1]) for j,l in enumerate(ls)]);p=np.concatenate([np.arange(off[j],off[j]+no[l]) for j,l in enumerate(ls)]).astype(int);V=s.V[iy][m];return sl.block_diag(*D)-.5*c*V[np.ix_(q,q)],V[np.ix_(q,p)]
    def margin(s,rho): return np.array([[np.linalg.eigvalsh(s.T(rho,i,m)[0])[0] for m in (0,1)] for i in range(s.n)])
    def K(s,rho,t=0.):
        K0=[];K1=[]
        for i in range(s.n):
            for m,L in ((0,K0),(1,K1)):
                T,S=s.T(rho,i,m);e=np.linalg.eigvalsh(T)[0]
                if e<=t: return None
                L.append(S.T@np.linalg.solve(T-t*np.eye(len(T)),S))
        return np.array(K0),np.array(K1)       # K0: 3x3 (1s,2s,2p0), K1: 1x1
    def ev(s,rho,full=False,exactQQ=False,t=0.):
        g=s.g;S=g.S;A=s.g.A;no=[A.no[l] if l<len(A.no) else 0 for l in range(5)];b=A.bas;C=S.Cm;Ct=S.Ct;iv=S.jp;Fb=S.Fb;Vb=S.Vb;m0=S.m0;out={};costs={};Q=s.Q
        if not exactQQ:
            KK=s.K(rho,t)
            if KK is None: return -1.,{}
            K0,K1=KK;f=lambda a:np.array([np.interp(Q.r,s.ys,a[:,i]) for i in range(a.shape[1])]);kss=np.array([[np.interp(Q.r,s.ys,K0[:,i,j]) for j in range(2)] for i in range(2)]);ksp=np.array([np.interp(Q.r,s.ys,K0[:,i,2]) for i in range(2)]);kpar=np.interp(Q.r,s.ys,K0[:,2,2]);kper=np.interp(Q.r,s.ys,K1[:,0,0]);k0=(kpar+2*kper)/3;k2=5*(kpar-kper)/3   # p-p: K = k0 + k2 * (P2-tensor)
        for k,P in Ct.P.items():
            W=S.W0[k];pp=P.pp;qq=P.qq;Hx=P.one(C)-W;L=P.L;ys=[];M_=np.where(~pp&~qq)[0]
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
            LA=(W-P.one(C))[:,pp].copy();LA[qq]=0;src=np.c_[LA,np.array([y[2] for y in ys]).T] if ys else LA;qqs=max([np.abs(y[2][qq]).max() for y in ys]+[0])
            if exactQQ: R=np.where(~pp)[0];G=src[R].T@np.linalg.solve(Hx[np.ix_(R,R)],src[R])
            else:
                # K operator on PQ (x in P, y in Q) and QP
                n=P.off[-1];KM=np.zeros((n,n))
                for i,(a,c) in enumerate(P.ch):
                    for j,(d,e) in enumerate(P.ch):
                        na,nc,nd,ne=[b[z].shape[1] for z in (a,c,d,e)];blk=np.zeros((na,nc,nd,ne));hit=False
                        for (l1,l2,l3,l4,sw) in ((a,c,d,e,0),(c,a,e,d,1)):      # first index in P
                            if l1>1 or l3>1: continue
                            for kk in range(0,3):
                                if (l1,l3)==(0,0): fn=kss if kk==0 else None
                                elif (l1,l3) in ((0,1),(1,0)): fn=ksp if kk==1 else None
                                else: fn=k0 if kk==0 else k2 if kk==2 else None
                                if fn is None: continue
                                an=ang(l1,l2,l3,l4,L,kk) if not sw else ang(l2,l1,l4,l3,L,kk)
                                if an==0: continue
                                U2,U4=Q.U[l2],Q.U[l4];n1,n3=no[l1],no[l3]
                                for p1 in range(n1):
                                    for p3 in range(n3):
                                        if (l1,l3)==(0,0): h=kss[p1,p3];nf=1.
                                        elif l1==0 and l3==1: h=ksp[p1];nf=np.sqrt(3)
                                        elif l1==1 and l3==0: h=ksp[p3];nf=np.sqrt(3)
                                        else: h=fn;nf=1. if kk==0 else 1.
                                        # normalisation of tensor: see check()
                                        X=(U2*(h*Q.w))@U4.T;nrm=s.nrm(l1,l3,kk);X=X*an*nrm
                                        X[:no[l2],:]=0;X[:,:no[l4]]=0
                                        if not sw: blk[p1,:,p3,:]+=X
                                        else: blk[:,p1,:,p3]+=X
                                        hit=True
                        if hit: KM[P.off[i]:P.off[i+1],P.off[j]:P.off[j+1]]=blk.reshape(P.dim[i],P.dim[j])
                s.KM=getattr(s,'KM',{});s.KM[k]=KM;HM=(Hx-KM)[np.ix_(M_,M_)];e0=np.linalg.eigvalsh(HM)[0];out['M'+k]=float(e0)
                if e0<=1e-3: continue
                G=src[M_].T@np.linalg.solve(HM,src[M_])
            na=int(pp.sum());Qp=Hx[np.ix_(pp,pp)]-G[:na,:na]
            if na: out[k]=float(np.linalg.eigvalsh(Qp)[0])
            if out.get(k,1)<=.001: continue
            for q,(key,ty,y) in enumerate(ys): bA=y[pp]+G[:na,na+q];costs[key]=(ty,float(G[na+q,na+q]+bA@np.linalg.solve(Qp,bA)))
        em=min(out.values());o=dict(sec={k:round(q,3) for k,q in out.items()},Dc=round(float(S.Dc),4),qqsrc=round(float(qqs),4),cost=None)
        if em<=1e-3: return -1+max(em,-3),o
        c=max(.5*sum(q if t_=='fix' else ww[k]*q for k,(t_,q) in costs.items()) for ww in Ct.ws)+S.Dc;o['cost']=round(float(c),4);return min(em,S.gap0-c),o
    def nrm(s,l1,l3,kk):
        """tensor normalisation: <l1 0|C^k0|l3 0>-type factor so that K(y) for y along e3 is reproduced"""
        # operator sum_ij |p_i> K_ij(y) <p_j| with K = f(r) * (tensor of rank kk coupling index i,j)  = f * N * sum_q C^k_q(index) . C^k_q(yhat)
        # reduced element of C^k in l1,l3 at m=0 :
        a={(0,0,0):1.,(0,1,1):1/np.sqrt(3),(1,0,1):1/np.sqrt(3),(1,1,0):1.,(1,1,2):2/5.}[l1,l3,kk];return {0:1.,1:1.,2:1.}[kk]*(1/a if kk==1 else 1.)
