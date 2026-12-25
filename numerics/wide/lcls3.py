"""fixed nu,rho,C_PQ (from step1r); for each y separately:  max t with C'-K>=t, K>=V_y(1+eps)/2, K local with coefficients depending on the class of l"""
import sys,pickle,argparse
sys.argv=[sys.argv[0]]+sys.argv[1:]
from locLP import *
d=pickle.load(open(sys.argv[1],'rb'));ar_=d['args'];lm=4;s_=ar_['s'];eps=ar_['eps'];th=ar_['theta'];nB=eval(ar_['nB']);zz=d['z'];yk=np.array(d['ys']);kr=np.r_[yk,2.5*yk[-1]];nr=len(kr)
v=pickle.load(open('e0_F_v0.pkl','rb'))['bv'].copy();F,C=setup('F',lm,(.12,60,9),v);Q=F.Q;A=F.A;no=[A.no[l] if l<len(A.no) else 0 for l in range(lm+1)]
for l in range(lm+1):
    e,u=np.linalg.eigh(C[l][no[l]:,no[l]:]);R_=sl.block_diag(np.eye(no[l]),u);C[l]=R_.T@C[l]@R_;Q.U[l]=R_.T@Q.U[l];Q.G[l]=R_.T@Q.G[l]
np_=[no[l]+nB[l] for l in range(lm+1)];aK=ar_['A']*(1-np.exp(-ar_['ka']*Q.r/ar_['A']));C=[c-th*k for c,k in zip(C,Q.K(aK,((1+eps)**2-1)/(8*aK)))]
nPQ=[(l,i,j) for l in range(2) for i in range(no[l]) for j in range(no[l],C[l].shape[0])]
nu=np.interp(Q.r,kr,zz[:nr]);rh=np.interp(Q.r,kr,zz[nr:2*nr]);D=[]
for l in range(lm+1):
    U=Q.U[l];D0=C[l]-(U*(Q.w*rh))@U.T;Uq=U[np_[l]:];D0[np_[l]:,np_[l]:]-=(1+s_)*(Uq*(Q.w*nu))@Uq.T;D.append(D0)
for q,(l,i,j) in enumerate(nPQ): D[l][i,j]+=zz[2*nr+q];D[l][j,i]+=zz[2*nr+q]
kn=np.r_[0,.06,.15,.3,.5,.75,1.1,1.6,2.4,3.6,5.5,9.,40.];n=len(kn);H=np.array([np.interp(Q.r,kn,np.eye(n)[i]) for i in range(n)]);Hb=H*(1+.05/Q.r);ms=(0,1)
def run(yl,cls,tmax=60):
    nc_=max(cls)+1;NV=3*n*nc_;yl=np.atleast_1d(yl);VL=[[.5*(1+eps)*(1-th)*Vy(F,y,m) for m in ms] for y in yl];DL=[[D[l]+np.diag((np.arange(len(D[l]))<np_[l])*np.interp(y,kr,zz[:nr])+np.interp(y,kr,zz[nr:2*nr])) for l in range(lm+1)] for y in yl]
    ref=min(np.linalg.eigvalsh(sl.block_diag(*[DD[l] for l in range(m,lm+1)])-V[i])[0] for DD,V in zip(DL,VL) for i,m in enumerate(ms))
    def fn(z): 
        K=[]
        for l in range(lm+1):
            o=3*n*cls[l];ar,at,b=z[o:o+n]@H,z[o+n:o+2*n]@H,z[o+2*n:o+3*n]@Hb;g,U=Q.G[l],Q.U[l];K.append(.5*(g*(ar*Q.w))@g.T+(U*(Q.w*(l*(l+1)*at/(2*Q.r**2)+b)))@U.T)
        return K
    def cuts(z,nc=2):
        K=fn(z);A_=[];R=[];T=[];low=[]
        def add(parts,k,sg,e,t):
            g=np.zeros(NV)
            for l,uu in parts:
                o=3*n*cls[l];fa=uu@Q.U[l];ga=uu@Q.G[l];g[o:o+n]+=H@(.5*ga**2*Q.w);g[o+n:o+2*n]+=H@(l*(l+1)/(2*Q.r**2)*fa**2*Q.w);g[o+2*n:o+3*n]+=Hb@(fa**2*Q.w)
            g*=sg;A_.append(g);R.append(e-g@z);T.append(t)
        for DD in DL:
         for l in range(lm+1):
            e,u=np.linalg.eigh(DD[l]-K[l]);low.append(e[0])
            for k in range(nc): add([(l,u[:,k])],k,-1,e[k],1.)
        for V in VL:
         for i,m in enumerate(ms):
            ls=list(range(m,lm+1));e,u=np.linalg.eigh(sl.block_diag(*[K[l] for l in ls])-V[i]);off=np.cumsum([0]+[len(K[l]) for l in ls]);low.append(3*e[0])
            for k in range(nc): add([(l,u[off[j]:off[j+1],k]) for j,l in enumerate(ls)],k,1,e[k],1/3.)
        return np.array(A_),np.array(R),np.array(T),np.array(low)
    a=np.clip(.4*kn,.01,.85);b=1/(8*np.maximum(a,.01))/(1+.05/np.maximum(kn,.02));z=np.tile(np.r_[a,a,b],nc_);best=(-9,z,None);AA=np.zeros((0,NV));RR=np.zeros(0);TT=np.zeros(0);tr=.3;t0=time.time()
    for it in range(1500):
        a,r,T,low=cuts(z);val=low.min()
        if val>best[0]+1e-5: best=(val,z.copy(),low);tr=min(tr*1.4,.8)
        else: tr*=.75
        AA=np.r_[AA,a];RR=np.r_[RR,r];TT=np.r_[TT,T];zb=best[1];keep=(RR+AA@zb)<best[0]+(.5 if best[0]<-.05 else .1);AA=AA[keep];RR=RR[keep];TT=TT[keep]
        sc=np.maximum(np.abs(zb),.03);lo=np.maximum(zb-tr*sc,0);hi=zb+tr*sc
        for c in range(nc_): o=3*n*c;hi[o:o+2*n]=np.minimum(hi[o:o+2*n],1.5)
        c=np.zeros(NV+1);c[-1]=-1;so_=linprog(c,A_ub=np.c_[-AA,TT],b_ub=RR,bounds=[*zip(lo,hi),(None,None)],method='highs')
        if so_.x is None: break
        z=so_.x[:-1];up=so_.x[-1]
        if (up-best[0]<2e-4 and tr>.05) or tr<1e-5 or time.time()-t0>tmax: break
    return ref,best[0],up,it
if __name__=='__main__':
    for c in eval(sys.argv[2]):
        yl=np.linspace(c[0],c[1],4);r=run(yl,(0,1,2,2,2),float(sys.argv[3]));print('cell',c,'ref %.4f t %.4f up %.4f it %d'%r,flush=True)
