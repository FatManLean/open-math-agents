"""E1 (full, non spherical) for the new C.   C - nu-cost - rho(x) + rho(y) + nu(y) P - theta K_a - (1-theta) c0 V_y >= t,  c0=(1+eps)/2 ; knots of nu,rho = sampled y"""
from nf import *
from unif import Vy
import scipy.linalg as sl
from scipy.optimize import linprog
YS=np.r_[.03,.1,.2,.33,.5,.7,.95,1.3,1.75,2.4,3.3,4.6,6.5,9.,13.,19.,28.]
class E1:
    def __init__(s,f,ys=YS,ms=(0,1),lm=4):
        s.f=f;s.Q=f.F.Q;s.ys=ys;s.ms=ms;s.lm=lm;s.n=len(ys);r=s.Q.r;n=s.n;s.H=np.array([np.interp(r,ys,np.eye(n)[i]) for i in range(n)]);s.V=[[Vy(f.F,y,m) for m in ms] for y in ys]
    def solve(s,C,eps=.02,th=.15,Aa=.8,ka=.5,proj=True,s_=.05,tmax=60,init=None,tr=.1):
        f=s.f;Q=s.Q;no=f.no;n=s.n;H=s.H;c=.5*(1+eps)*(1-th);aK=Aa*(1-np.exp(-ka*Q.r/Aa));KA=Q.K(aK,((1+eps)**2-1)/(8*aK));C=[C[l]-th*KA[l] for l in range(s.lm+1)];NV=2*n
        # precompute hats
        HU=[np.array([(Q.U[l]*(H[i]*Q.w))@Q.U[l].T for i in range(n)]) for l in range(s.lm+1)]
        HN=[]
        for l in range(s.lm+1):
            h=HU[l].copy()
            if proj: h[:,:no[l],:]=0;h[:,:,:no[l]]=0;h*=(1+s_)
            HN.append(h)
        P=[np.diag((np.arange(len(C[l]))<no[l])*1.) for l in range(s.lm+1)]
        def cuts(z,nc=2):
            D=[C[l]-np.tensordot(z[:n],HN[l],1)-np.tensordot(z[n:],HU[l],1) for l in range(s.lm+1)];A_=[];R=[];low=[]
            for iy in range(n):
                for im,m in enumerate(s.ms):
                    ls=list(range(m,s.lm+1));M=sl.block_diag(*[D[l]+z[iy]*P[l] for l in ls])-c*s.V[iy][im];M=M+z[n+iy]*np.eye(len(M));e,u=np.linalg.eigh(M);low.append(e[0]);off=np.cumsum([0]+[len(D[l]) for l in ls])
                    for k in range(nc):
                        g=np.zeros(NV);g[n+iy]=1
                        for j,l in enumerate(ls):
                            uu=u[off[j]:off[j+1],k];g[iy]+=np.sum(uu[:no[l]]**2);g[:n]-=np.einsum('a,iab,b->i',uu,HN[l],uu);g[n:]-=np.einsum('a,iab,b->i',uu,HU[l],uu)
                        A_.append(g);R.append(e[k]-g@z)
            return np.array(A_),np.array(R),np.array(low)
        z=np.r_[.3*np.exp(-(s.ys/1.)**2),.25*np.exp(-s.ys/3)] if init is None else init.copy();z[n-1]=z[2*n-1]=0;best=(-9,z,None);AA=np.zeros((0,NV));RR=np.zeros(0);t0=time.time();up=9;trr=tr
        while time.time()-t0<tmax:
            a,r,low=cuts(z);v=low.min()
            if v>best[0]+1e-5: best=(v,z.copy(),low);trr=min(trr*1.4,.5)
            else: trr=max(trr*.8,2e-3)
            AA=np.r_[AA,a][-4000:];RR=np.r_[RR,r][-4000:];zb=best[1];lo=zb-trr;hi=zb+trr;lo[:n]=np.maximum(lo[:n],0);lo[[n-1,2*n-1]]=hi[[n-1,2*n-1]]=0
            q=np.zeros(NV+1);q[-1]=-1;so_=linprog(q,A_ub=np.c_[-AA,np.ones(len(AA))],b_ub=RR,bounds=[*zip(lo,hi),(None,None)],method='highs')
            if so_.x is None: break
            z=so_.x[:-1];up=so_.x[-1]
            if up-best[0]<1e-4 and trr>.05: break
        return best,up
if __name__=='__main__':
    f=NF(4,(4,4,4,4,4),(.25,40),ext=(.12,60,9));f.fitW();e=E1(f);base={(1,0):'m0',(0,0):'zero'}
    for nm in ('e0_F_v0.pkl','frs_F_s1.pkl'):
        v=pickle.load(open(nm,'rb'))['bv'][:14].copy();v[7]-=4.6
        for lab,mx in (('2s phi',{}),('2s 1.3phi',{(0,1):1.3})):
            f.mix=dict(base,**mx);f.S.prep(getx('F',v));C=[c.copy() for c in f.S.Cm]
            for proj,th in ((True,0.),(True,.15),(False,0.),(False,.15)):
                b,up=e.solve(C,th=th,proj=proj);print(nm,lab,'nu projected' if proj else 'nu local','theta',th,'t %.4f up %.4f'%(b[0],up),'nu',b[1][:e.n].round(2).tolist()[:9],'rho',b[1][e.n:].round(2).tolist(),flush=True)
