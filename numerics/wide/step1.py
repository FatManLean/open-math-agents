"""(i): find nu(r)>=0 (and C_PQ) with  C - (1+s) Q nu Q - (1+eps)/2 V_y + nu(y) P >= t for all y"""
from locLP import *
name=sys.argv[1];lm=int(sys.argv[2]);src=sys.argv[3];s_=float(sys.argv[4]);eps=float(sys.argv[5]);dm=float(sys.argv[6]) if len(sys.argv)>6 else 0.;tau=float(sys.argv[7]) if len(sys.argv)>7 else 0.
v=pickle.load(open(src,'rb'))['bv'].copy();v[6]+=dm;F,C=setup(name,lm,(.12,60,9) if name=='F' else (.1,80,9),v);Q=F.Q;A=F.A;TQ=[k*((np.arange(len(k))>=(A.no[l] if l<len(A.no) else 0))[:,None])*((np.arange(len(k))>=(A.no[l] if l<len(A.no) else 0))[None]) for l,k in enumerate(Q.K(np.ones(len(Q.r)),-1/8))];C=[c-tau*k for c,k in zip(C,TQ)];no=[A.no[l] if l<len(A.no) else 0 for l in range(lm+1)]
kn=np.r_[0,.05,.1,.2,.35,.5,.7,.95,1.3,1.8,2.5,3.5,5.,7.,40.] if name=='F' else np.r_[0,.05,.12,.22,.35,.5,.7,.95,1.3,1.8,2.5,3.5,5.,7.,40.];n=len(kn);H=np.array([np.interp(Q.r,kn,np.eye(n)[i]) for i in range(n)])
ys=np.r_[.01,.05,.1,.15,.2,.27,.35,.42,.5,.6,.7,.82,.95,1.1,1.3,1.55,1.8,2.1,2.5,3.,3.5,4.2,5.,6.,7.,9.,12.];hy=np.array([np.interp(ys,kn,np.eye(n)[i]) for i in range(n)]);ms=(0,1);VV=[[.5*(1+eps)*Vy(F,y,m) for m in ms] for y in ys]
# free parameters: nu nodal values (n), C_PQ entries (first few virtual functions)
nPQ=[(l,i,j) for l in range(2) for i in range(no[l]) for j in range(no[l],C[l].shape[0])]
def mats(z):
    nu=z[:n]@H;out=[]
    for l in range(lm+1):
        U=Q.U[l][no[l]:];N=(U*(Q.w*nu))@U.T;D=C[l].copy();D[no[l]:,no[l]:]-=(1+s_)*N;out.append(D)
    for q,(l,i,j) in enumerate(nPQ): out[l][i,j]+=z[n+q];out[l][j,i]+=z[n+q]
    return out
def cuts(z,nc=2):
    D=mats(z);A_=[];R=[];low=[]
    for iy,y in enumerate(ys):
        ny=float(z[:n]@hy[:,iy])
        for im,m in enumerate(ms):
            ls=list(range(m,lm+1));M=sl.block_diag(*[D[l]+np.diag((np.arange(D[l].shape[0])<no[l])*ny) for l in ls])-VV[iy][im];e,u=np.linalg.eigh(M);off=np.cumsum([0]+[D[l].shape[0] for l in ls]);low.append(e[0])
            for k in range(nc):
                g=np.zeros(len(z));pw=0
                for i,l in enumerate(ls):
                    uu=u[off[i]:off[i+1],k];pw+=np.sum(uu[:no[l]]**2);f=uu[no[l]:]@Q.U[l][no[l]:];g[:n]-=(1+s_)*(H@(f**2*Q.w))
                    for q,(l2,a,b) in enumerate(nPQ):
                        if l2==l: g[n+q]+=2*uu[a]*uu[b]
                g[:n]+=pw*hy[:,iy];A_.append(g);R.append(e[k]-g@z)
    return np.array(A_),np.array(R),np.array(low)
z=np.r_[.25*np.exp(-(kn/1.3)**2),np.zeros(len(nPQ))];best=(-9,z,None);AA=np.zeros((0,len(z)));RR=np.zeros(0);tr=.15;t0=time.time()
for it in range(400):
    a,r,low=cuts(z);val=low.min()
    if val>best[0]+1e-5: best=(val,z.copy(),low);tr=min(tr*1.4,.6)
    else: tr*=.7
    AA=np.r_[AA,a];RR=np.r_[RR,r];zb=best[1];lo=zb-tr;hi=zb+tr;lo[:n]=np.maximum(lo[:n],0);c=np.zeros(len(z)+1);c[-1]=-1
    so_=linprog(c,A_ub=np.c_[-AA,np.ones(len(AA))],b_ub=RR,bounds=[*zip(lo,hi),(None,None)],method='highs')
    if so_.x is None: break
    z=so_.x[:-1];up=so_.x[-1]
    if (up-best[0]<1e-4 and tr>.1) or tr<1e-4 or time.time()-t0>200: break
print(name,src,'s',s_,'eps',eps,'dmu',dm,'tau',tau,'t* %.4f upper %.4f it %d %ds'%(best[0],up,it,time.time()-t0));print(' nu',dict(zip(kn.tolist(),best[1][:n].round(3).tolist())));print(' m0',best[2][0::2].round(3).tolist());print(' m1',best[2][1::2].round(3).tolist(),flush=True)
