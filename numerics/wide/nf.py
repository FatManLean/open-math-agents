"""new formulation for F:  C_QQ = 1/2p^2 + U(r) - |m><m|/kx,  U = -Z/r + J_P - U_v - V_eta + mu - W_x (local);  C_PQ = (1/2p^2+U)_PQ + optional;  P-block as before"""
from final1 import *
KW_=np.geomspace(.03,15,16)
class NF(FIN):
    def __init__(s,*a,**k):
        super().__init__(*a,**k);A=s.A;s.KP=[]
        for l in range(s.lm+1):
            K=np.zeros((A.N,A.N))
            for j in range(s.no[0]): K+=np.outer(A.S[:,j],A.S[:,j])*A.G[l]/(2*l+1)
            for j in range(s.no[1]):
                for kk in range(abs(l-1),l+2,2): K+=3*np.outer(A.Pp[:,j],A.Pp[:,j])*A.G[kk]*c3(l,kk,1)
            s.KP.append(A.bas[l].T@K@A.bas[l])
        S=s.S;S._prep=S.prep;S.prep=s.prep2
    def fitW(s,scale=1.):
        """smallest local W (in the low states) with W>=K_P on Q for all l"""
        from scipy.optimize import linprog
        A=s.A;Q=s.F.Q;S=s.S;lr=np.log(Q.r);lk=np.log(KW_);n=len(KW_);idx=np.clip(np.searchsorted(lk,lr)-1,0,n-2);t=np.clip((lr-lk[idx])/(lk[idx+1]-lk[idx]),0,1);H=np.zeros((n,len(Q.r)));H[idx,np.arange(len(Q.r))]=1-t;H[idx+1,np.arange(len(Q.r))]=t
        S._prep(getx('F',getattr(s,'vfit',None) if getattr(s,'vfit',None) is not None else pickle.load(open('e0_F_v0.pkl','rb'))['bv']));C=S.Cm;c=0
        for l in range(s.lm+1):
            q=slice(s.no[l],None);e,u=np.linalg.eigh(C[l][q,q]);w=np.exp(-(e-.15)/.2);c=c+(H*Q.w)@(w@(u.T@Q.U[l][q])**2)
        AA=[];bb=[];z=np.full(n,2.)
        for it in range(300):
            new=0
            for l in range(s.lm+1):
                q=slice(s.no[l],None);U=Q.U[l][q];e,u=np.linalg.eigh((U*((z@H)*Q.w))@U.T-s.KP[l][q,q])
                for k in range(min(3,len(e))):
                    if e[k]<-1e-5 or it==0: AA.append((H*Q.w)@(u[:,k]@U)**2);bb.append(u[:,k]@s.KP[l][q,q]@u[:,k]);new+=e[k]<-1e-4
            if it and not new: break
            z=linprog(c,A_ub=-np.array(AA),b_ub=-np.array(bb),bounds=[(0,60)]*n,method='highs').x
        if getattr(NF,'WZ',None) is not None: z=NF.WZ
        s.wz=z*scale;s.setWq((s.wz@H));return z
    def setWq(s,Wq): Q=s.F.Q;s.Wb=[(Q.U[l]*(Wq*Q.w))@Q.U[l].T for l in range(s.lm+1)];s.Wq=Wq
    def prep2(s,x):
        S=s.S;S._prep(x);A=s.A;mu,kx=x[6],x[7];no=s.no;iv=no[1]-1
        for l in range(s.lm+1):
            c=S.Cm[l];q=slice(no[l],None);o=slice(0,no[l]);L=S.Fb[l]+s.KP[l]-S.Ub[l]-S.Vb[l]-s.Wb[l]+mu*np.eye(len(c));ph=c[o,q].copy();c[q,q]=L[q,q];mx=getattr(s,'mix',{});c[o,q]=ph
            for i in range(no[l]):
                md=mx.get((l,i),'phi');c[i,q]=dict(phi=ph[i],loc=L[i,q],zero=0*ph[i],m0=S.m0*getattr(s,'fac',1.) if l==1 else ph[i],F=(S.Fb[l]-S.Vb[l])[i,q])[md] if isinstance(md,str) else md*ph[i]
            c[q,o]=c[o,q].T;s.Lpq=getattr(s,'Lpq',{});s.Lpq[l]=(L[o,q].copy(),ph)
            if l==0: SS=A.S;p_=A.p;kap=S.cp-(A.eps-S.Vb[1][iv,iv]+mu)+kx;F01=(SS*A.Y0[:,None]).T@SS;G01=(SS*p_[:,None]).T@A.G[1]@(SS*p_[:,None])/3;c[0,1]=c[1,0]=(-S.Fb[0][:2,:2]+(F01-G01)+S.Vb[0][:2,:2])[0,1]
            if l==1: m=S.m0-c[iv,no[1]:];c[q,q]-=np.outer(m,m)/kx;s.m=m
if __name__=='__main__':
    f=NF(4,(8,8,7,6,5),(.25,40));z=f.fitW();print('W at knots',dict(zip(KW_.round(2).tolist(),z.round(3).tolist())))
    for nm in ('e0_F_v0.pkl','frs_F_s1.pkl'):
        v=pickle.load(open(nm,'rb'))['bv'][:14].copy()
        for lab,mx,dk in (('phi',{},0.),('2p=m0',{(1,0):'m0'},0.),('2p=m0,kx/3',{(1,0):'m0'},-1.1),('2p=m0,kx/100',{(1,0):'m0'},-4.6),('+1s zero',{(1,0):'m0',(0,0):'zero'},-4.6),('+1s loc',{(1,0):'m0',(0,0):'loc'},-4.6),('+2s F',{(1,0):'m0',(0,0):'zero',(0,1):'F'},-4.6),('+2s 1.3phi',{(1,0):'m0',(0,0):'zero',(0,1):1.3},-4.6)):
            f.mix=mx;w=v.copy();w[7]+=dk
            try: o=f.ev(w,0,0,0,False);print(nm,lab,'exact %.4f'%o[0],o[1]['sec'],o[1]['cost'],'|m|^2 %.4f'%(f.m@f.m),end=' ')
            except Exception as e: print(lab,'fail',end=' ')
            C=f.S.Cm;print('no-PP lowest',[round(float(np.linalg.eigvalsh((P.one(C)-f.S.W0[k])[np.ix_(~P.pp,~P.pp)])[0]),4) for k,P in f.S.Ct.P.items()],flush=True)
