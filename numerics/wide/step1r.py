"""E1 with extra antisymmetric freedom rho(y)-rho(x):  C - (1+s)Q nu Q - rho(x) + rho(y) + nu(y)P - (1+eps)/2 V_y - tau T_Q >= t"""
from locLP import *
import argparse
ap=argparse.ArgumentParser();ap.add_argument('--s',type=float,default=.05);ap.add_argument('--eps',type=float,default=.02);ap.add_argument('--dm',type=float,default=0.);ap.add_argument('--tau',type=float,default=0.);ap.add_argument('--rho',type=int,default=1);ap.add_argument('--lm',type=int,default=4);ap.add_argument('--src',default='e0_F_v0.pkl');ap.add_argument('--out',default='')
a_=ap.parse_args();lm=a_.lm;s_=a_.s;eps=a_.eps
v=pickle.load(open(a_.src,'rb'))['bv'].copy();v[6]+=a_.dm;F,C=setup('F',lm,(.12,60,9),v);Q=F.Q;A=F.A;no=[A.no[l] if l<len(A.no) else 0 for l in range(lm+1)]
if a_.tau: C=[c-a_.tau*k*np.outer(np.arange(len(k))>=no[l],np.arange(len(k))>=no[l]) for l,(c,k) in enumerate(zip(C,Q.K(np.ones(len(Q.r)),-1/8)))]
kn=np.r_[0,.05,.1,.2,.35,.5,.7,.95,1.3,1.8,2.5,3.5,5.,7.,10.,40.];n=len(kn);H=np.array([np.interp(Q.r,kn,np.eye(n)[i]) for i in range(n)])
ys=np.r_[.01,.05,.1,.15,.2,.27,.35,.42,.5,.6,.7,.82,.95,1.1,1.3,1.55,1.8,2.1,2.5,3.,3.5,4.2,5.,6.,7.,9.,12.,20.];hy=np.array([np.interp(ys,kn,np.eye(n)[i]) for i in range(n)]);ms=(0,1);VV=[[.5*(1+eps)*Vy(F,y,m) for m in ms] for y in ys]
nPQ=[(l,i,j) for l in range(2) for i in range(no[l]) for j in range(no[l],C[l].shape[0])]
HU=[[None]]
def cuts(z,nc=2):
    nu=z[:n]@H;rh=z[n:2*n]@H;D=[]
    for l in range(lm+1):
        U=Q.U[l];N=(U*(Q.w*rh))@U.T;D0=C[l]-N;Uq=U[no[l]:];D0[no[l]:,no[l]:]-=(1+s_)*(Uq*(Q.w*nu))@Uq.T;D.append(D0)
    for q,(l,i,j) in enumerate(nPQ): D[l][i,j]+=z[2*n+q];D[l][j,i]+=z[2*n+q]
    A_=[];R=[];low=[]
    for iy,y in enumerate(ys):
        ny=float(z[:n]@hy[:,iy]);ry=float(z[n:2*n]@hy[:,iy])
        for im,m in enumerate(ms):
            ls=list(range(m,lm+1));M=sl.block_diag(*[D[l]+np.diag((np.arange(D[l].shape[0])<no[l])*ny+ry) for l in ls])-VV[iy][im];e,u=np.linalg.eigh(M);off=np.cumsum([0]+[D[l].shape[0] for l in ls]);low.append(e[0])
            for k in range(nc):
                g=np.zeros(len(z));pw=0
                for i,l in enumerate(ls):
                    uu=u[off[i]:off[i+1],k];pw+=np.sum(uu[:no[l]]**2);f=uu[no[l]:]@Q.U[l][no[l]:];g[:n]-=(1+s_)*(H@(f**2*Q.w));fa=uu@Q.U[l];g[n:2*n]-=H@(fa**2*Q.w)
                    for q,(l2,a,b) in enumerate(nPQ):
                        if l2==l: g[2*n+q]+=2*uu[a]*uu[b]
                g[:n]+=pw*hy[:,iy];g[n:2*n]+=hy[:,iy];A_.append(g);R.append(e[k]-g@z)
    return np.array(A_),np.array(R),np.array(low)
z=np.r_[.25*np.exp(-(kn/1.3)**2),np.zeros(n),np.zeros(len(nPQ))];best=(-9,z,None);AA=np.zeros((0,len(z)));RR=np.zeros(0);tr=.1;t0=time.time()
for it in range(600):
    a,r,low=cuts(z);val=low.min()
    if val>best[0]+1e-5: best=(val,z.copy(),low);tr=min(tr*1.4,.5)
    else: tr*=.7
    AA=np.r_[AA,a];RR=np.r_[RR,r];zb=best[1];lo=zb-tr;hi=zb+tr;lo[:n]=np.maximum(lo[:n],0)
    if not a_.rho: lo[n:2*n]=0;hi[n:2*n]=0
    lo[2*n-1]=hi[2*n-1]=0
    c=np.zeros(len(z)+1);c[-1]=-1;so_=linprog(c,A_ub=np.c_[-AA,np.ones(len(AA))],b_ub=RR,bounds=[*zip(lo,hi),(None,None)],method='highs')
    if so_.x is None: break
    z=so_.x[:-1];up=so_.x[-1]
    if (up-best[0]<1e-4 and tr>.05) or tr<1e-5 or time.time()-t0>150: break
print(vars(a_),'t* %.4f upper %.4f it %d %ds'%(best[0],up,it,time.time()-t0));print('  nu',best[1][:n].round(3).tolist());print('  rho',best[1][n:2*n].round(3).tolist());print('  m0',best[2][0::2].round(3).tolist(),flush=True)
if a_.out: pickle.dump(dict(z=best[1],kn=kn,ys=ys,low=best[2],args=vars(a_),nPQ=nPQ),open(a_.out,'wb'))
