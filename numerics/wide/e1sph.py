"""E1 with spherical K^y (general ar,at,b >=0 per y): max t, C' - K^y + rho(y)+nu(y)P >= t per l,  K^y - (1+eps)/2 V_y >= 0"""
from locLP import *
import argparse
ap=argparse.ArgumentParser();ap.add_argument('--s',type=float,default=.05);ap.add_argument('--eps',type=float,default=.02);ap.add_argument('--tau',type=float,default=0.);ap.add_argument('--lm',type=int,default=4);ap.add_argument('--time',type=float,default=400);ap.add_argument('--iso',type=int,default=0);ap.add_argument('--init',default='');ap.add_argument('--out',default='e1sph.pkl')
ap.add_argument('--ys',default='[.05,.25,.5,.8,1.2,1.8,2.7,4.,6.5]');a_=ap.parse_args();lm=a_.lm;s_=a_.s;eps=a_.eps
v=pickle.load(open('e0_F_v0.pkl','rb'))['bv'].copy();F,C=setup('F',lm,(.12,60,9),v);Q=F.Q;A=F.A;no=[A.no[l] if l<len(A.no) else 0 for l in range(lm+1)]
if a_.tau: C=[c-a_.tau*k*np.outer(np.arange(len(k))>=no[l],np.arange(len(k))>=no[l]) for l,(c,k) in enumerate(zip(C,Q.K(np.ones(len(Q.r)),-1/8)))]
kn=np.r_[0,.06,.15,.3,.5,.75,1.1,1.6,2.4,3.6,5.5,9.,40.];n=len(kn);H=np.array([np.interp(Q.r,kn,np.eye(n)[i]) for i in range(n)]);Hb=H*(1+.05/Q.r)
ys=np.array(eval(a_.ys));ny_=len(ys);hy=np.array([np.interp(ys,kn,np.eye(n)[i]) for i in range(n)]);ms=(0,1);VV=[[.5*(1+eps)*Vy(F,y,m) for m in ms] for y in ys]
nPQ=[(l,i,j) for l in range(2) for i in range(no[l]) for j in range(no[l],C[l].shape[0])];n0=2*n+len(nPQ);NV=n0+3*n*ny_
def Kl(ar,at,b): return [.5*(g*(ar*Q.w))@g.T+(U*(Q.w*(l*(l+1)*at/(2*Q.r**2)+b)))@U.T for l,(U,g) in enumerate(zip(Q.U,Q.G))]
def cuts(z,nc=2):
    nu=z[:n]@H;rh=z[n:2*n]@H;D=[]
    for l in range(lm+1):
        U=Q.U[l];N=(U*(Q.w*rh))@U.T;D0=C[l]-N;Uq=U[no[l]:];D0[no[l]:,no[l]:]-=(1+s_)*(Uq*(Q.w*nu))@Uq.T;D.append(D0)
    for q,(l,i,j) in enumerate(nPQ): D[l][i,j]+=z[2*n+q];D[l][j,i]+=z[2*n+q]
    A_=[];R=[];low=[];T=[]
    for iy,y in enumerate(ys):
        ny=float(z[:n]@hy[:,iy]);ry=float(z[n:2*n]@hy[:,iy]);o=n0+3*n*iy;K=Kl(z[o:o+n]@H,z[o+n:o+2*n]@H,z[o+2*n:o+3*n]@Hb)
        for l in range(lm+1):
            M=D[l]-K[l]+np.diag((np.arange(D[l].shape[0])<no[l])*ny+ry);e,u=np.linalg.eigh(M);low.append(e[0])
            for k in range(nc):
                g=np.zeros(NV);uu=u[:,k];f=uu[no[l]:]@Q.U[l][no[l]:];fa=uu@Q.U[l];ga=uu@Q.G[l];g[:n]=-(1+s_)*(H@(f**2*Q.w))+np.sum(uu[:no[l]]**2)*hy[:,iy];g[n:2*n]=-H@(fa**2*Q.w)+hy[:,iy]
                for q,(l2,a,b) in enumerate(nPQ):
                    if l2==l: g[2*n+q]=2*uu[a]*uu[b]
                g[o:o+n]=-H@(.5*ga**2*Q.w);g[o+n:o+2*n]=-H@(l*(l+1)/(2*Q.r**2)*fa**2*Q.w);g[o+2*n:o+3*n]=-Hb@(fa**2*Q.w);A_.append(g);R.append(e[k]-g@z);T.append(1.)
        for im,m in enumerate(ms):
            ls=list(range(m,lm+1));M=sl.block_diag(*[K[l] for l in ls])-VV[iy][im];e,u=np.linalg.eigh(M);off=np.cumsum([0]+[K[l].shape[0] for l in ls]);low.append(e[0]+1e3*0)
            for k in range(nc):
                g=np.zeros(NV)
                for i,l in enumerate(ls):
                    uu=u[off[i]:off[i+1],k];fa=uu@Q.U[l];ga=uu@Q.G[l];g[o:o+n]+=H@(.5*ga**2*Q.w);g[o+n:o+2*n]+=H@(l*(l+1)/(2*Q.r**2)*fa**2*Q.w);g[o+2*n:o+3*n]+=Hb@(fa**2*Q.w)
                A_.append(g);R.append(e[k]-g@z);T.append(1.)
    return np.array(A_),np.array(R),np.array(low),np.array(T)
if a_.init: z=pickle.load(open(a_.init,'rb'))['z']
else:
    a=np.clip(.4*kn,.01,.85);b=1/(8*np.maximum(a,.01))/(1+.05/np.maximum(kn,.02));z=np.r_[.2*np.exp(-(kn/1.3)**2),.3*np.exp(-kn/3),np.zeros(len(nPQ)),np.tile(np.r_[a,a,b],ny_)]
KEEP=.4;best=(-9,z,None);AA=np.zeros((0,NV));RR=np.zeros(0);TT=np.zeros(0);tr=.15;t0=time.time();last=0
for it in range(3000):
    a,r,low,T=cuts(z);val=low.min()
    if val>best[0]+1e-5: best=(val,z.copy(),low);tr=min(tr*1.4,.5)
    else: tr*=.75
    AA=np.r_[AA,a];RR=np.r_[RR,r];TT=np.r_[TT,T];zb=best[1];sc=np.ones(NV);sc[n0:]=np.maximum(np.abs(zb[n0:]),.03);lo=zb-tr*sc;hi=zb+tr*sc;lo[:n]=np.maximum(lo[:n],0);lo[2*n-1]=hi[2*n-1]=0;lo[n0:]=np.maximum(lo[n0:],0)
    for iy in range(ny_): o=n0+3*n*iy;hi[o:o+2*n]=np.minimum(hi[o:o+2*n],1.)
    if a_.iso: pass
    sl_=RR+AA@zb;keep=(sl_<best[0]+KEEP);AA=AA[keep];RR=RR[keep];TT=TT[keep]
    KEEP=.4 if best[0]<-.2 else .12 if best[0]<-.02 else .05
    c=np.zeros(NV+1);c[-1]=-1;so_=linprog(c,A_ub=np.c_[-AA,TT],b_ub=RR,bounds=[*zip(lo,hi),(None,None)],method='highs-ipm' if len(AA)>1500 else 'highs')
    if so_.x is None: print('lp',so_.message);break
    z=so_.x[:-1];up=so_.x[-1]
    if time.time()-last>40: last=time.time();pickle.dump(dict(z=best[1],kn=kn,ys=ys,low=best[2],args=vars(a_)),open(a_.out,'wb'));print(it,'t %.4f up %.4f tr %.3f cuts %d %ds'%(best[0],up,tr,len(AA),time.time()-t0),flush=True)
    if (up-best[0]<2e-4 and tr>.05) or tr<1e-5 or time.time()-t0>a_.time: break
pickle.dump(dict(z=best[1],kn=kn,ys=ys,low=best[2],args=vars(a_)),open(a_.out,'wb'));L=best[2].reshape(ny_,-1)
print(vars(a_),'t* %.4f upper %.4f it %d'%(best[0],up,it));print(np.c_[ys,L].round(3))
