"""convergence in l of the QQ criterion (L=0 lowest eigenvalue of (C-Lam)+(C-Lam)-V on QQ) at the optimised parameters"""
import sys,pickle,time
name,pk,nv,nb=sys.argv[1],sys.argv[2],eval(sys.argv[3]),int(sys.argv[4])
if name=='F': import eschF as M
else: import esch as M
from scal2 import *
bv=pickle.load(open(pk,'rb'))['bv']
for lm in eval(sys.argv[5]):
    t=time.time();A=make(name,9,lm,nb);no=A.no
    class T: pass
    S=T();S.A=A;S.Ct=T();nz=lambda f:f/f.sum();p2=A.p**2;s2=A.S[:,-1]**2;r=A.r
    DB=[p2,s2,nz((A.S[:,:-1]**2).sum(1)),nz(p2*r**2),nz(p2/r),nz(p2*r**4)];S.Ct.YB=[A.Y(0,f) for f in DB];S.Ct.DD=np.array([[f@y for y in S.Ct.YB] for f in DB]);S.Y=[A.Y(0,f) for f in [p2,s2,nz(p2*r*r),nz(p2/r),nz(p2*r**4)]]
    b=A.bas;S.Fb=[b[l].T@A.FP[l]@b[l] for l in range(lm+1)];S.Ub=[(b[l]*A.U[:,None]).T@b[l] for l in range(lm+1)];S.Vbj=[[(b[l]*y[:,None]).T@b[l] for y in S.Ct.YB] for l in range(lm+1)];S.Ybj=[[(b[l]*y[:,None]).T@b[l] for y in S.Y] for l in range(lm+1)]
    ne=sum(nv);x=np.r_[bv[:14],0.];x[7]=np.exp(x[7]);x[8]=abs(x[8]) if name=='Cl' else 0.;lv=bv[14:14+ne];lf=1/(1+np.exp(-bv[14+ne]));lc=bv[15+ne]
    C=PF.C(S,x)[0];CQ=[];k=0
    for l in range(lm+1):
        e,u=np.linalg.eigh(C[l][no[l]:,no[l]:]);L=lf*e+lc
        for j in range(nv[l] if l<len(nv) else 0): L[j]=e[j]/(1+np.exp(-lv[k]));k+=1
        CQ.append((b[l][:,no[l]:]@u,e,L))
    dim=[c[0].shape[1] for c in CQ];iu=[np.triu_indices(d) for d in dim];off=np.cumsum([0]+[len(i[0]) for i in iu]);n=off[-1];W=np.zeros((n,n));nrm=[np.where(i[0]==i[1],1/np.sqrt(2),1.) for i in iu]
    ds=[(CQ[l][0][:,None,:]*0) for l in range(0)]
    for l in range(lm+1):
        for m in range(l,lm+1):
            Bl,Bm=CQ[l][0],CQ[m][0];f=np.einsum('ra,rc->acr',Bl,Bm).reshape(-1,A.N);bl=0
            for kk in range(m-l,l+m+1,2):
                g=ang(l,l,m,m,0,kk)
                if g: bl=bl+g*(f@A.G[kk]@f.T)
            bl=bl.reshape(dim[l],dim[m],dim[l],dim[m]).transpose(0,2,1,3);i,j=iu[l];p,q=iu[m]
            M_=(bl[i,j][:,p,q]+bl[i,j][:,q,p])*nrm[l][:,None]*nrm[m][None];W[off[l]:off[l+1],off[m]:off[m+1]]=M_;W[off[m]:off[m+1],off[l]:off[l+1]]=M_.T
    D0=np.concatenate([c[1][i]+c[1][j] for c,(i,j) in zip(CQ,iu)]);DL=np.concatenate([c[2][i]+c[2][j] for c,(i,j) in zip(CQ,iu)])
    print(name,'lmax',lm,'dim',n,'QQ lowest %.4f'%np.linalg.eigvalsh(np.diag(D0)-W)[0],'with Lam: pf %.4f'%np.linalg.eigvalsh(np.diag(D0-DL)-W)[0],'min 2Lam %.3f'%(2*min(c[2].min() for c in CQ)),'lowest C',[round(float(c[1][0]),3) for c in CQ],round(time.time()-t),flush=True)
