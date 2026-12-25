"""E1 with a general antisymmetric function tau(|x|,|y|) instead of rho(y)-rho(x):  C - (1+s)Q nu Q + nu(y) P + tau(x,y) - theta K_a - c V_y >= t"""
import sys
from e1n import *
class E1T(E1):
    def solve(s,C,eps=.02,th=.15,Aa=.8,ka=.5,s_=.05,tmax=60,init=None,tr=.1,cap=1.5):
        f=s.f;Q=s.Q;no=f.no;n=s.n;H=s.H;c=.5*(1+eps)*(1-th);aK=Aa*(1-np.exp(-ka*Q.r/Aa));KA=Q.K(aK,((1+eps)**2-1)/(8*aK));C=[C[l]-th*KA[l] for l in range(s.lm+1)]
        ij=[(i,j) for i in range(n) for j in range(i)];NT=len(ij);NV=n+NT   # tau(knot a,y_b)=T[a,b], T antisymmetric, var T[i,j], j<i
        II=np.zeros((n,n),int);SG=np.zeros((n,n))
        for q,(i,j) in enumerate(ij): II[i,j]=II[j,i]=q;SG[i,j]=1;SG[j,i]=-1
        HU=[np.array([(Q.U[l]*(H[i]*Q.w))@Q.U[l].T for i in range(n)]) for l in range(s.lm+1)];HN=[]
        for l in range(s.lm+1): h=HU[l].copy();h[:,:no[l],:]=0;h[:,:,:no[l]]=0;HN.append(h*(1+s_))
        P=[np.diag((np.arange(len(C[l]))<no[l])*1.) for l in range(s.lm+1)]
        def cuts(z,nc=2):
            D0=[C[l]-np.tensordot(z[:n],HN[l],1) for l in range(s.lm+1)];A_=[];R=[];low=[]
            for iy in range(n):
                tv=SG[:,iy]*z[n:][II[:,iy]];D=[D0[l]+np.tensordot(tv,HU[l],1)+z[iy]*P[l] for l in range(s.lm+1)]
                for im,m in enumerate(s.ms):
                    ls=list(range(m,s.lm+1));M=sl.block_diag(*[D[l] for l in ls])-c*s.V[iy][im];e,u=np.linalg.eigh(M);low.append(e[0]);off=np.cumsum([0]+[len(D[l]) for l in ls])
                    for k in range(nc):
                        g=np.zeros(NV)
                        for j,l in enumerate(ls):
                            uu=u[off[j]:off[j+1],k];g[iy]+=np.sum(uu[:no[l]]**2);g[:n]-=np.einsum('a,iab,b->i',uu,HN[l],uu);dd=np.einsum('a,iab,b->i',uu,HU[l],uu);np.add.at(g,n+II[:,iy],SG[:,iy]*dd)
                        A_.append(g);R.append(e[k]-g@z)
            return np.array(A_),np.array(R),np.array(low)
        if init is None:
            z=np.r_[.3*np.exp(-(s.ys/1.)**2),np.zeros(NT)];rh=.25*np.exp(-s.ys/3)
            for q,(i,j) in enumerate(ij): z[n+q]=rh[j]-rh[i]
        else: z=init.copy()
        z[n-1]=0;best=(-9,z,None);AA=np.zeros((0,NV));RR=np.zeros(0);t0=time.time();up=9;trr=tr
        while time.time()-t0<tmax:
            a,r,low=cuts(z);v=low.min()
            if v>best[0]+1e-5: best=(v,z.copy(),low);trr=min(trr*1.4,.5)
            else: trr=max(trr*.8,2e-3)
            AA=np.r_[AA,a][-5000:];RR=np.r_[RR,r][-5000:];zb=best[1];lo=zb-trr;hi=zb+trr;lo[:n]=np.maximum(lo[:n],0);lo[n:]=np.maximum(lo[n:],-cap);hi[n:]=np.minimum(hi[n:],cap);lo[n-1]=hi[n-1]=0
            q=np.zeros(NV+1);q[-1]=-1;so_=linprog(q,A_ub=np.c_[-AA,np.ones(len(AA))],b_ub=RR,bounds=[*zip(lo,hi),(None,None)],method='highs')
            if so_.x is None: break
            z=so_.x[:-1];up=so_.x[-1]
            if up-best[0]<1e-4 and trr>.05: break
        T=np.zeros((n,n))
        for q,(i,j) in enumerate(ij): T[i,j]=best[1][n+q];T[j,i]=-T[i,j]
        return best,up,T
if __name__=='__main__':
    from pi5 import pars
    w,th,eps=pars();ys=np.r_[.03,.08,.14,.22,.32,.45,.62,.85,1.15,1.6,2.2,3.,4.2,6.,8.5,12.,18.,28.]
    g=NF(4,(4,)*5,(.25,40),ext=(.12,60,8));g.fitW();g.mix={(1,0):'m0',(0,0):'zero'};g.S.prep(getx('F',w));C=[c.copy() for c in g.S.Cm];e=E1T(g,ys=ys)
    b,up,T=e.solve(C,eps=eps,th=th,tmax=float(sys.argv[1]));np.set_printoptions(linewidth=220);print('th %.3f t %.4f up %.4f'%(th,b[0],up),'nu',b[1][:len(ys)].round(2).tolist());print(T.round(2));print(b[2].reshape(-1,2).round(3).tolist());pickle.dump(dict(z=b[1],T=T,ys=ys,C=C),open('e1t.pkl','wb'))
