"""FULL fibre: is C - V_y/2 + tau(|x|,|y|) >= t on ALL of L2 (P and Q) for every y?  max t over antisymmetric tau, exact channels"""
from rnt import *
import sys
from unif import ck
def run(v,lm=4,EXT=(.08,60,9),nb=(4,)*7,maxt=200,C=None,show=True,X0=None):
    kq.LMX[0]=lm;ns2.EXT=EXT;k=build(v[:16],nb=nb[:lm+1]);Q=k.Q;Cm=k.g.S.Cm if C is None else C;kn=k.ys;n=len(kn);r=Q.r;s_y=RS(k,lm=min(lm,3)).y;H=np.array([np.interp(r,kn,np.eye(n)[i]) for i in range(n)]);I=np.array([i for i in range(n) for j in range(i)]);J=np.array([j for i in range(n) for j in range(i)]);nt=len(I);ys=s_y
    sz=[len(c) for c in Cm];blocks=[];HH=[[ (Q.U[l]*(H[i]*Q.w))@Q.U[l].T for i in range(n)] for l in range(lm+1)]
    for y in ys:
        hy=np.array([np.interp(y,kn,np.eye(n)[i]) for i in range(n)])
        for m in (0,1,2):
            ls=list(range(m,lm+1));o=np.cumsum([0]+[sz[l] for l in ls]);B=np.zeros((o[-1],)*2);lo=np.minimum(r,y);hi=np.maximum(r,y)
            for i,l in enumerate(ls):
                B[o[i]:o[i+1],o[i]:o[i+1]]+=Cm[l]
                for j,l2 in enumerate(ls):
                    vv=sum(ck(l,q,l2,m)*lo**q/hi**(q+1) for q in range(abs(l-l2),l+l2+1,2));B[o[i]:o[i+1],o[j]:o[j+1]]-=.5*(Q.U[l]*(vv*Q.w))@Q.U[l2].T
            blocks.append((y,m,B,hy,ls,o))
    x=np.zeros(nt) if X0 is None else X0;T0=time.time()
    def Tb(x,b):
        X=np.zeros((n,n));X[I,J]=x;X[J,I]=-x;y,m,B,hy,ls,o=b;tv=X@hy;M=B.copy()
        for i,l in enumerate(ls): M[o[i]:o[i+1],o[i]:o[i+1]]+=np.tensordot(tv,np.array(HH[l]),(0,0))
        return M
    def ev(x,t,mu,der=True):
        val=t-1e-7*(x*x).sum();g=np.zeros(nt+1);g[-1]=1;g[:-1]-=2e-7*x;h=np.zeros((nt+1,)*2);h[np.arange(nt),np.arange(nt)]-=2e-7
        for b in blocks:
            M=Tb(x,b)-t*np.eye(len(b[2]))
            try: F=np.linalg.cholesky(M)
            except np.linalg.LinAlgError: return (-np.inf,)
            val+=mu*2*np.log(np.diag(F)).sum()
            if der:
                y,m,B,hy,ls,o=b;Mi=np.linalg.inv(M);G=np.zeros(n);K=np.zeros((n,n));Kt=np.zeros(n)
                XX=[np.concatenate([Mi[:,o[i]:o[i+1]]@HH[l][a] for i,l in enumerate(ls)],1) for a in range(n)]
                for a in range(n): G[a]=np.trace(XX[a]);Kt[a]=-(XX[a]*Mi.T).sum()
                F_=np.array([q.ravel() for q in XX]);Ft=np.array([q.T.ravel() for q in XX]);K=F_@Ft.T
                D=np.zeros((nt,n));D[np.arange(nt),I]+=hy[J];D[np.arange(nt),J]-=hy[I];g[:-1]+=mu*D@G;g[-1]-=mu*np.trace(Mi);h[:-1,:-1]-=mu*D@K@D.T;q=mu*D@(-Kt);h[:-1,-1]+=q;h[-1,:-1]+=q;h[-1,-1]-=mu*(Mi*Mi).sum()
        return (val,g,h) if der else (val,)
    t=min(np.linalg.eigvalsh(Tb(x,b))[0] for b in blocks)-.05
    if show: print('tau=0: min T %.4f'%(t+.05),flush=True)
    lam=1e-6
    for mu in (3e-4,1e-4,3e-5,1e-5,3e-6):
        for it in range(60):
            val,g,h=ev(x,t,mu);sc=1/np.sqrt(np.abs(np.diag(h))+1e-14);A=-h*np.outer(sc,sc)
            while True:
                try: d=sc*sl.cho_solve(sl.cho_factor(A+lam*np.eye(len(A))),sc*g)
                except np.linalg.LinAlgError: lam*=10;continue
                dec=g@d;s=1.
                while s>1e-3 and not ev(x+s*d[:-1],t+s*d[-1],mu,False)[0]>=val+.1*s*dec: s*=.4
                if s>1e-3 or lam>1e6: break
                lam*=20
            lam=max(lam/8,1e-10) if s==1. else lam*3 if s<.2 else lam
            x=x+s*d[:-1];t+=s*d[-1]
            if dec<.5*mu or time.time()-T0>maxt: break
        if show: print('mu %.0e t %.5f it %d %.0fs'%(mu,t,it,time.time()-T0),flush=True)
        if time.time()-T0>maxt: break
    low=sorted([(round(float(np.linalg.eigvalsh(Tb(x,b))[0]),4),round(float(b[0]),2),b[1]) for b in blocks])[:8];return t,x,low,k
if __name__=='__main__':
    v=pickle.load(open('base.pkl','rb'))['v'];kq.LMX[0]=4;t,x,low,k=run(v,lm=3);print('T full',t,low);print('C diag P: 1s 2s',np.diag(k.g.S.Cm[0])[:2],'2p',k.g.S.Cm[1][0,0])
