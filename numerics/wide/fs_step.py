import numpy as np,scipy.linalg as sl
def step(res,g0,H0,lam):
    k=len(g0);Sm=-H0+1e-10*np.eye(k)+lam*np.diag(np.abs(np.diag(H0)));b=g0.copy();fac=[]
    for _,_,_,_,gz,Hz,Hc in res:
        sc=1/np.sqrt(np.abs(np.diag(Hz))+1e-14);A=-Hz*np.outer(sc,sc);e=1e-10+lam
        while True:
            try: F=sl.cho_factor(A+e*np.eye(len(gz)));break
            except np.linalg.LinAlgError: e=e*10
        K=sc[:,None]*sl.cho_solve(F,sc[:,None]*Hc);kk=sc*sl.cho_solve(F,sc*gz);Sm-=Hc.T@K;b+=Hc.T@kk;fac.append((K,kk))
    s2=1/np.sqrt(np.abs(np.diag(Sm))+1e-14);d=s2*np.linalg.lstsq(Sm*np.outer(s2,s2),s2*b,rcond=1e-12)[0];dz=[kk+K@d for K,kk in fac];return d,dz,g0@d+sum(r_[4]@q for r_,q in zip(res,dz))
