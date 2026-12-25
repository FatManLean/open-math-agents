"""E1gen with spherical K^y:  C - (1+s)Q_B nu Q_B - rho(x) + rho(y) + nu(y) Pi - theta K_a - K^y >= t (per l),  K^y >= (1-theta)(1+eps)/2 V_y"""
from locLP import *
import argparse
ap=argparse.ArgumentParser()
for k_,d_ in dict(s=.05,eps=.02,theta=.15,A=.8,ka=.5,time=400.).items(): ap.add_argument('--'+k_,type=float,default=d_)
ap.add_argument('--lm',type=int,default=4);ap.add_argument('--nB',default='(2,2,1,0,0)');ap.add_argument('--init',default='');ap.add_argument('--out',default='e1gen.pkl');ap.add_argument('--ys',default='[.05,.25,.5,.8,1.2,1.8,2.7,4.,6.5]');ap.add_argument('--src',default='e0_F_v0.pkl');ap.add_argument('--maxc',type=int,default=1500);ap.add_argument('--full',type=int,default=0);ap.add_argument('--R0',type=float,default=4.);ap.add_argument('--grp',type=int,default=1)
a_=ap.parse_args();lm=a_.lm;s_=a_.s;eps=a_.eps;th=a_.theta;nB=eval(a_.nB);ys=np.array(eval(a_.ys));ny_=len(ys)
v=pickle.load(open(a_.src,'rb'))['bv'].copy();F,C=setup('F',lm,(.12,60,9),v);Q=F.Q;A=F.A;no=[A.no[l] if l<len(A.no) else 0 for l in range(lm+1)]
for l in range(lm+1):   # rotate to eigenvectors of C on Q
    e,u=np.linalg.eigh(C[l][no[l]:,no[l]:]);R_=sl.block_diag(np.eye(no[l]),u);C[l]=R_.T@C[l]@R_;Q.U[l]=R_.T@Q.U[l];Q.G[l]=R_.T@Q.G[l]
np_=[no[l]+nB[l] for l in range(lm+1)]
aK=a_.A*(1-np.exp(-a_.ka*Q.r/a_.A));KA=Q.K(aK,((1+eps)**2-1)/(8*aK));C=[c-th*k for c,k in zip(C,KA)]
kn=np.r_[0,.04,.1,.18,.28,.4,.55,.75,1.,1.3,1.7,2.2,2.9,3.8,5.,6.5,9.,13.,18.,40.];n=len(kn);H=np.array([np.interp(Q.r,kn,np.eye(n)[i]) for i in range(n)]);Hb=H*(1+.05/Q.r)
hy=np.array([np.interp(ys,kn,np.eye(n)[i]) for i in range(n)]);ms=(0,1);fac=.5*(1+eps)*(1-th);VV=[[fac*Vy(F,y,m) for m in ms] for y in ys]
nPQ=[(l,i,j) for l in range(2) for i in range(no[l]) for j in range(no[l],C[l].shape[0])];grp=np.array([0 if y<=a_.R0 else 1 for y in ys]) if a_.grp else np.arange(ny_);nG=grp.max()+1;n0=2*n+len(nPQ);nk=0 if a_.full else 3*n;NV=n0+nk*nG
def Kl(ar,at,b): return [.5*(g*(ar*Q.w))@g.T+(U*(Q.w*(l*(l+1)*at/(2*Q.r**2)+b)))@U.T for l,(U,g) in enumerate(zip(Q.U,Q.G))]
def cuts(z,nc=2):
    nu=z[:n]@H;rh=z[n:2*n]@H;D=[];A_=[];R=[];low=[]
    for l in range(lm+1):
        U=Q.U[l];D0=C[l]-(U*(Q.w*rh))@U.T;Uq=U[np_[l]:];D0[np_[l]:,np_[l]:]-=(1+s_)*(Uq*(Q.w*nu))@Uq.T;D.append(D0)
    for q,(l,i,j) in enumerate(nPQ): D[l][i,j]+=z[2*n+q];D[l][j,i]+=z[2*n+q]
    def gD(parts,k,iy):
        g=np.zeros(NV);g[n:2*n]+=hy[:,iy]
        for l,uu in parts:
            f=uu[np_[l]:]@Q.U[l][np_[l]:];fa=uu@Q.U[l];g[:n]+=-(1+s_)*(H@(f**2*Q.w))+np.sum(uu[:np_[l]]**2)*hy[:,iy];g[n:2*n]-=H@(fa**2*Q.w)
            for q,(l2,a,b) in enumerate(nPQ):
                if l2==l: g[2*n+q]+=2*uu[a]*uu[b]
        return g
    for iy,y in enumerate(ys):
        ny=float(z[:n]@hy[:,iy]);ry=float(z[n:2*n]@hy[:,iy]);DD=[D[l]+np.diag((np.arange(D[l].shape[0])<np_[l])*ny+ry) for l in range(lm+1)]
        if a_.full:
            for im,m in enumerate(ms):
                ls=list(range(m,lm+1));e,u=np.linalg.eigh(sl.block_diag(*[DD[l] for l in ls])-VV[iy][im]);off=np.cumsum([0]+[len(DD[l]) for l in ls]);low.append(e[0])
                for k in range(nc): g=gD([(l,u[off[i]:off[i+1],k]) for i,l in enumerate(ls)],k,iy);A_.append(g);R.append(e[k]-g@z)
            continue
        o=n0+nk*grp[iy];K=Kl(z[o:o+n]@H,z[o+n:o+2*n]@H,z[o+2*n:o+3*n]@Hb)
        for l in range(lm+1):
            e,u=np.linalg.eigh(DD[l]-K[l]);low.append(e[0])
            for k in range(nc):
                uu=u[:,k];g=gD([(l,uu)],k,iy);fa=uu@Q.U[l];ga=uu@Q.G[l];g[o:o+n]=-H@(.5*ga**2*Q.w);g[o+n:o+2*n]=-H@(l*(l+1)/(2*Q.r**2)*fa**2*Q.w);g[o+2*n:o+3*n]=-Hb@(fa**2*Q.w);A_.append(g);R.append(e[k]-g@z)
        if a_.grp and grp[iy]==0: low.append(9.);low.append(9.);continue
        for im,m in enumerate(ms):
            ls=list(range(m,lm+1));e,u=np.linalg.eigh(sl.block_diag(*[K[l] for l in ls])-VV[iy][im]);off=np.cumsum([0]+[len(K[l]) for l in ls]);low.append(e[0]*KW)
            for k in range(nc):
                g=np.zeros(NV)
                for i,l in enumerate(ls):
                    uu=u[off[i]:off[i+1],k];fa=uu@Q.U[l];ga=uu@Q.G[l];g[o:o+n]+=H@(.5*ga**2*Q.w);g[o+n:o+2*n]+=H@(l*(l+1)/(2*Q.r**2)*fa**2*Q.w);g[o+2*n:o+3*n]+=Hb@(fa**2*Q.w)
                g*=KW;A_.append(g);R.append(KW*e[k]-g@z)
    return np.array(A_),np.array(R),np.array(low)
KW=3.   # weight: the second inequality needs only a third of the margin
if a_.init: z=pickle.load(open(a_.init,'rb'))['z']
else:
    a=np.clip(.4*kn,.01,.85);b=1/(8*np.maximum(a,.01))/(1+.05/np.maximum(kn,.02));z=np.r_[.3*np.exp(-(kn/2.)**2),.25*np.exp(-kn/3)*(kn<17),np.zeros(len(nPQ)),np.tile(np.r_[a,a,b],nG if nk else 0)]
rf=np.r_[.01,.03,np.geomspace(.06,30,60)];Hf=np.array([np.interp(rf,kn,np.eye(n)[i]) for i in range(n)]);cc=fac**2/2
def tang(z):
    o=n0;a=np.maximum(z[o:o+n]@Hf,1e-3);b=(z[o+2*n:o+3*n]@Hf)*(1+.05/rf);A_=[];R=[]   # b - c^2/(2a) >= 0 ; tangent of 1/a at a0: 1/a >= 2/a0 - a/a0^2 (convex) -> need upper cut: b >= cc*(2/a0 - a/a0^2)
    for j in range(len(rf)):
        g=np.zeros(NV);g[o+2*n:o+3*n]=Hf[:,j]*(1+.05/rf[j]);g[o:o+n]=cc/a[j]**2*Hf[:,j];A_.append(g);R.append(-2*cc/a[j])
    return np.array(A_),np.array(R),float(np.min((b-cc/a)*np.minimum(1,rf)))
TA=np.zeros((0,NV));TR=np.zeros(0)
EQ=None;EB=None
if a_.grp:
    EQ=np.zeros((n,NV+1));EQ[:,n0:n0+n]=np.eye(n);EQ[:,n0+n:n0+2*n]=-np.eye(n);EB=np.zeros(n)
best=(-9,z,None);AA=np.zeros((0,NV));RR=np.zeros(0);tr=.15;t0=time.time();last=0;up=9
while time.time()-t0<a_.time:
    a,r,low=cuts(z);val=low.min()
    if a_.grp: ta,tr_,vi=tang(z);TA=np.r_[TA,ta][-60*62:];TR=np.r_[TR,tr_][-60*62:];val=min(val,3*vi+.0 if vi<0 else 9)
    if val>best[0]+1e-5: best=(val,z.copy(),low);tr=min(tr*1.6,.5)
    else: tr=max(tr*.88,3e-3)
    KEEP=.6 if best[0]<-.2 else .25 if best[0]<-.02 else .12
    AA=np.r_[AA,a];RR=np.r_[RR,r];zb=best[1];sc=np.ones(NV);sc[n0:]=np.maximum(np.abs(zb[n0:]),.03);lo=zb-tr*sc;hi=zb+tr*sc;lo[:n]=np.maximum(lo[:n],0);hi[:n]=np.minimum(hi[:n],3.);lo[2*n-2:2*n]=0;hi[2*n-2:2*n]=0;lo[n0:]=np.maximum(lo[n0:],0)
    if nk:
        for iy in range(nG): o=n0+nk*iy;hi[o:o+2*n]=np.minimum(hi[o:o+2*n],1.)
    sl_=RR+AA@zb;nw=len(a);age=np.arange(len(sl_))>=len(sl_)-4*nw;ok=sl_<best[0]+KEEP;idx=np.where(ok&~age)[0];idx=idx[np.argsort(sl_[idx])[:a_.maxc]];keep=np.sort(np.r_[idx,np.where(ok&age)[0]]);AA=AA[keep];RR=RR[keep];c=np.zeros(NV+1);c[-1]=-1;so_=linprog(c,A_ub=np.r_[np.c_[-AA,np.ones(len(AA))],np.c_[-TA,np.zeros(len(TA))]],b_ub=np.r_[RR,TR],A_eq=EQ,b_eq=EB,bounds=[*zip(lo,hi),(None,None)],method='highs')
    if so_.x is None: print('lp',so_.message);tr*=.5;continue
    z=so_.x[:-1];up=so_.x[-1]
    if time.time()-last>60: last=time.time();pickle.dump(dict(z=best[1],kn=kn,ys=ys,low=best[2],args=vars(a_)),open(a_.out,'wb'));print('t %.4f up %.4f tr %.3f rows %d %ds'%(best[0],up,tr,len(AA),time.time()-t0),flush=True)
    if (up-best[0]<2e-4 and tr>.03) : break
pickle.dump(dict(z=best[1],kn=kn,ys=ys,low=best[2],args=vars(a_)),open(a_.out,'wb'))
print(a_.nB,'theta',th,'full' if a_.full else 'spherical','t* %.4f up %.4f %ds'%(best[0],up,time.time()-t0));print('  nu',best[1][:n].round(2).tolist());print('  rho',best[1][n:2*n].round(3).tolist(),flush=True)
