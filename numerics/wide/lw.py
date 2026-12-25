"""reserve W = tau(r) + kappa_l l(l+1)/2r^2 (one-body), eps=0: E1 margin and final slack with products only"""
import sys
from pi5 import *
from e1L import load
class NF5(NF3):
    def ev5(s,v,Wr,full=0):
        """Wr(l,r) one-body reserve"""
        S=s.S;A=s.A;no=[A.no[l] if l<len(A.no) else 0 for l in range(s.lm+1)];b=A.bas;S.prep(getx('F',v));C=S.Cm;Q=s.F.Q;W1=[(Q.U[l]*(Wr(l,Q.r)*Q.w))@Q.U[l].T for l in range(s.lm+1)];out={};costs={};Ct=S.Ct;iv=S.jp;Fb=S.Fb;Vb=S.Vb;m0=S.m0;h0=[]
        for k,P in Ct.P.items():
            W=S.W0[k];bb=s.F.sec[k];pp=P.pp;qq=P.qq;Hx=P.one(C)-W;L=P.L;ys=[];R=np.where(~pp)[0]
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
            LA=(W-P.one(C))[:,pp].copy();LA[qq]=0;src=np.c_[LA,np.array([y[2] for y in ys]).T] if ys else LA;SS=src[R]
            WW=P.one(W1)[np.ix_(R,R)];H0=Hx[np.ix_(R,R)]-WW
            if full: h0.append(round(float(sl.eigh(H0,eigvals_only=True,subset_by_index=[0,0])[0]),4))
            G_=bb[R];HG=H0[:,G_];X=sl.solve(WW,np.c_[HG,SS],assume_a='pos');ng=HG.shape[1];M=H0[np.ix_(G_,G_)]+HG.T@X[:,:ng];rh=HG.T@X[:,ng:];G=SS.T@X[:,ng:]-rh.T@sl.solve(M,rh,assume_a='pos')
            na=int(pp.sum());Qp=(P.one(C)-W)[np.ix_(pp,pp)]-G[:na,:na]
            if na: e=float(np.linalg.eigvalsh(Qp)[0]);out[k]=e
            if out.get(k,1)<=.001: continue
            for q,(key,ty,y) in enumerate(ys):
                bA=y[pp]+G[:na,na+q];costs[key]=(ty,float(G[na+q,na+q]+bA@np.linalg.solve(Qp,bA)))
        em=min(out.values());alw=S.gap0;o=dict(sec={k:round(q,3) for k,q in out.items()},Dc=round(float(S.Dc),4),h0=h0,cost=None)
        if em<=1e-3: return -1+max(em,-3),o
        c=max(.5*sum(q if t_=='fix' else ww[k]*q for k,(t_,q) in costs.items()) for ww in Ct.ws)+S.Dc;o['cost']=round(float(c),4);return min(em,alw-c),o
def vec(fn): v=pickle.load(open(fn,'rb'))['bv'];w=np.zeros(14);w[:6]=v[:6];w[6]=v[6];w[7]=np.log(2e-4);w[9:14]=v[7:12];return w
if __name__=='__main__':
    fn=sys.argv[1];w=vec(fn);ys=np.r_[.03,.08,.14,.22,.32,.45,.62,.85,1.15,1.6,2.2,3.,4.2,6.,8.5,12.,18.,28.];g,C=load(fn,4);e=E1(g,ys=ys);Q=g.F.Q;z=None;hs=[]
    for nb,rg in (((7,7,6,5,4),(.27,30)),((9,9,8,6,5),(.25,40))): h=NF5(4,nb,rg,ext=(.12,60,8));h.fitW();h.mix={(1,0):'m0',(0,0):'zero'};hs.append(h)
    for T,t0,ka in ((.1,.005,(0,0,0,0,0)),(.1,.005,(0,0,.1,.3,.5)),(.1,.005,(0,.05,.2,.4,.6)),(.1,.005,(0,.1,.3,.5,.7)),(.2,.005,(0,.05,.2,.4,.6)),(.05,.01,(0,.05,.2,.4,.6))):
        Wr=lambda l,r:T/(r*(1+r)**2)+t0+ka[l]*l*(l+1)/(2*r**2)
        D=[C[l]-(Q.U[l]*(Wr(l,Q.r)*Q.w))@Q.U[l].T for l in range(5)];b,up=e.solve(D,eps=0.,th=0.,tmax=25,init=z);z=b[1] if z is None else z
        print('T',T,'t0',t0,'kappa',ka,'E1 rest %.4f'%b[0],flush=True)
        for h in hs: o=h.ev5(w,Wr,1);print('     slack %.4f'%o[0],o[1]['sec'],'cost',o[1]['cost'],'h0',o[1]['h0'],flush=True)
