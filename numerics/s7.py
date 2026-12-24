from s7lib import *
import time
Pd={'0':Pair(R,0),'1n':Pair(R,1),'1u':Pair(R,1,par=1),'2':Pair(R,2)}
rng=np.random.default_rng(1)
def hsamples(th,phi,n):
    e=np.eye(3);out=[]
    base=[(np.outer(e[2],[1,0]),[1,0]),(np.outer(e[2],[1,0]),[0,1]),(np.outer(e[0]+1j*e[1],[1,0]),[1,0]),(np.outer(e[0]+1j*e[1],[1,0]),[0,1]),(np.outer(e[0],[1,0])+np.outer(e[1],[0,1]),[1,0]),(np.outer(e[0]+1j*e[1],[0,1])+np.outer(e[2],[1,0]),[1,0])]
    base+=[(rng.normal(size=(3,2))+1j*rng.normal(size=(3,2))*(k%2),rng.normal(size=2)+1j*rng.normal(size=2)*(k%2)) for k in range(n)]
    return [mkh(th,phi,v,np.array(s,complex)) for v,s in base]
print('check offdiag norm t=0 pp-hole:',end=' ')
if __name__=='__main__':
    V=R.Y0;z=None
    for th,phi,t,mu in ((0,0,.15,.17),(.1,0,.15,.17),(.2,0,.17,.17),(.3,0,.2,.18),(.45,0,.25,.19),(.7,0,.3,.19),(1.,0,.35,.19),(1.3,0,.35,.19),(np.pi/2,0,.35,.19)):
        hs=hsamples(th,phi,60 if th else 60);tt=time.time()
        C1=Cmat(R,1.,t,mu,V);cp0,cs0=C1[1][0,0],C1[0][:2,:2]
        nu=min(nu_of(h,cs0,cp0,t,mu,V) for h in hs);nu=min(nu,0)
        C0=Cth(th,phi,t,mu,V,cp0+nu,cs0+nu*np.eye(2));C,z=optC([Pd['0'],Pd['1n']],C0,z0=z,betas=(200,1200),it=80)
        mins={k:round(float(np.linalg.eigvalsh(P.H(C))[0]),4) for k,P in Pd.items()};cp=Coup(Pd,C,phi,t,V)
        cc=[cp.cost(h) for h in hs];m=max(c[0] for c in cc);cD=.5*R.F0*t*t;w=wh(th,phi)
        print(f'th={th:.2f} t={t} mu={mu} nu={nu:.4f} min eig {mins} coupling max {m:.4f} (first {cc[0][0]:.4f}) costD {cD:.4f} TOTAL {m+cD:.4f} allowed {0.05+w:.4f} {time.time()-tt:.0f}s',flush=True)
