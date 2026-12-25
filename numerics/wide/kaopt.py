from sosb import *
from scipy.optimize import minimize
def opt(Q,C,no,kn,y0=None,om=0.,betas=(30,100,300,1000),wl=None):
    lr=np.log(Q.r);lk=np.log(kn);n=len(kn);idx=np.clip(np.searchsorted(lk,lr)-1,0,n-2);t=np.clip((lr-lk[idx])/(lk[idx+1]-lk[idx]),0,1)
    y=np.log(np.clip(.4*kn,.01,.8)) if y0 is None else y0.copy()
    def ev(y,beta):
        a=np.exp((1-t)*y[idx]+t*y[idx+1]);K=Q.K(a,om);E=[];V=[]
        for l in range(len(C)): e,u=np.linalg.eigh((C[l]-K[l])[no[l]:,no[l]:]);E.append(e);V.append(u)
        em=min(e[0] for e in E);Z=0;gr=np.zeros(len(a))
        for l,(e,u) in enumerate(zip(E,V)):
            w=np.exp(-beta*(e-em));k=w>1e-10;Z+=w.sum();U=u[:,k].T@Q.U[l][no[l]:];g=u[:,k].T@Q.G[l][no[l]:];gr+=w[k]@(.5*g**2+l*(l+1)/(2*Q.r**2)*U**2-U**2/(8*a[None]**2))
        f=em-np.log(Z)/beta;gr=-gr*Q.w/Z*a;G=np.bincount(idx,gr*(1-t),n)+np.bincount(idx,gr*t,n);return -f,-G,em,[e[0] for e in E]
    for b in betas: y=minimize(lambda z:ev(z,b)[:2],y,jac=True,method='L-BFGS-B',options=dict(maxiter=300)).x
    r=ev(y,betas[-1]);return y,r[2],r[3]
if __name__=='__main__':
    import eschF
    for name in ('F','Cl'):
        S=(M0 if name=='Cl' else eschF).ES(4,12,(0,)*5);A=S.A;no=A.no;Q=KQ(A);kn=np.geomspace(.004,25,24)
        for src in ('e0_%s_v0.pkl'%name,'bv_%s_b7.pkl'%name):
            if not os.path.exists(src): continue
            bv=pickle.load(open(src,'rb'))['bv'];x=np.r_[bv[:14],0.];x[7]=np.exp(x[7]);x[8]=abs(x[8]) if name=='Cl' else 0.;S.prep(x);C=S.Cm
            t=time.time();y,e,el=opt(Q,C,no,kn);print(name,src,'max_a min(C-K_a) %.4f'%e,np.round(el,3),'C',[round(float(np.linalg.eigvalsh(C[l][no[l]:,no[l]:])[0]),3) for l in range(5)],round(time.time()-t,1));print('   a',np.exp(y).round(3).tolist(),flush=True)
