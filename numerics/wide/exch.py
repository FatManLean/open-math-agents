"""how much is lost if the exchange operator K_P on Q is replaced by a local W_x(r) + finite rank on few functions?"""
from frb import *
from frt import cfg
from scipy.optimize import minimize
v=pickle.load(open('e0_F_v0.pkl','rb'))['bv'][:14];s=FRB('F',4,8,cfg('F',4,(8,8,7,6,5),(.25,40),(.12,60,8)),v);S=s.S;A=s.A;Q=s.Q;no=A.no
KP=[]
for l in range(5):
    K=np.zeros((A.N,A.N));Sx=A.S;Pp=A.Pp
    for j in range(no[0]): K+=np.outer(Sx[:,j],Sx[:,j])*A.G[l]/(2*l+1)
    for j in range(no[1]):
        for kk in range(abs(l-1),l+2,2): K+=3*np.outer(Pp[:,j],Pp[:,j])*A.G[kk]*c3(l,kk,1)
    KP.append(A.bas[l].T@K@A.bas[l])
S.prep(getx('F',v));C=S.Cm
for l in range(5):
    q=slice(no[l],None);e,u=np.linalg.eigh(C[l][q,q]);print('l',l,'C',e[:4].round(3),'<K_P> on low states',np.diag(u.T@KP[l][q,q]@u)[:4].round(4),'if K dropped',np.linalg.eigvalsh((C[l]+KP[l])[q,q])[:2].round(3),flush=True)
# best local majorant: minimise sum_l tr(W rho_l) s.t. W >= K on every l (l>=2 without finite rank), rho_l = low thermal density
kn=np.geomspace(.03,15,16);lr=np.log(Q.r);lk=np.log(kn);n=16;idx=np.clip(np.searchsorted(lk,lr)-1,0,n-2);t=np.clip((lr-lk[idx])/(lk[idx+1]-lk[idx]),0,1)
from scipy.optimize import linprog
Hh=np.zeros((n,len(Q.r)));Hh[idx,np.arange(len(Q.r))]=1-t;Hh[idx+1,np.arange(len(Q.r))]=t
def local(ls,nfr):
    """min  sum_l <W>_rho s.t. W - K >= 0 on Q minus the first nfr[l] low states"""
    c=0;P0={}
    for l in ls:
        q=slice(no[l],None);e,u=np.linalg.eigh(C[l][q,q]);w=np.exp(-(e-e[0])/.15);f=(u.T@Q.U[l][q]);c=c+(Hh*Q.w)@(w@f**2)/len(ls);P0[l]=u[:,nfr[l]:]
    AA=[];bb=[];z=np.full(n,2.)
    for it in range(200):
        new=0
        for l in ls:
            q=slice(no[l],None);U=P0[l].T@Q.U[l][q];M=(U*((z@Hh)*Q.w))@U.T-P0[l].T@KP[l][q,q]@P0[l];e,u=np.linalg.eigh(M)
            for k in range(3):
                if e[k]<1e-5 or it==0: f=u[:,k]@U;AA.append((Hh*Q.w)@f**2);bb.append(u[:,k]@(P0[l].T@KP[l][q,q]@P0[l])@u[:,k]);new+=e[k]<-1e-4
        if it and not new: break
        z=linprog(c,A_ub=-np.array(AA),b_ub=-np.array(bb),bounds=[(0,60)]*n,method='highs').x
    return z,float(c@z)
for ls,nf in (((2,3,4),{2:0,3:0,4:0}),((0,),{0:0}),((1,),{1:0}),((0,),{0:2}),((1,),{1:2}),((0,1,2,3,4),{0:0,1:0,2:0,3:0,4:0}),((0,1,2,3,4),{0:2,1:2,2:0,3:0,4:0}),((0,1,2,3,4),{0:3,1:3,2:1,3:0,4:0})):
    z,val=local(ls,nf);W=z@Hh;out=[]
    for l in ls:
        q=slice(no[l],None);U=Q.U[l][q];e,u=np.linalg.eigh(C[l][q,q]);P1=u[:,:nf[l]]@u[:,:nf[l]].T;R=np.eye(len(e))-P1;Kn=P1@KP[l][q,q]@P1*1.1+R@((U*(W*Q.w))@U.T)@R;out.append((round(float(np.linalg.eigvalsh((C[l]+KP[l])[q,q]-(U*(W*Q.w))@U.T)[0]),3)))
    print('classes',ls,'finite rank',nf,'avg W on low %.4f'%val,'lowest C with W instead of K:',out,'W',z.round(3).tolist(),flush=True)
