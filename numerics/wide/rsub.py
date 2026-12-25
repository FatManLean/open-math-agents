"""upper bound for the radial margin: level method, all cuts kept, global LP bound"""
from rsl import *
import scipy.sparse as sp,sys
def level(s,X,A,B,tmax=500,lam=.5,show=20):
    n=s.n;s.IJ=(np.array([i for i in range(n) for j in range(i)]),np.array([j for i in range(n) for j in range(i)]));I,J=s.IJ;nt=len(I);na=len(A);z=np.r_[X[I,J],A,B];N=len(z);best=(-9,z);rows=[];rhs=[];t0=time.time();q=0;up=9.
    lo=np.r_[-6*np.ones(nt),1e-3*np.ones(na),np.zeros(na)];hi=np.r_[6*np.ones(nt),np.ones(2*na)]
    def unp(z): Y=np.zeros((n,n));Y[I,J]=z[:nt];Y[J,I]=-z[:nt];return Y,z[nt:nt+na],z[nt+na:]
    while time.time()-t0<tmax:
        ct=marg(s,*unp(z),nc=2);low=min(c[0] for c in ct)
        if low>best[0]: best=(low,z.copy())
        lows={}
        for e,iy,gt,ga,gb in ct:
            if e>low+.4: continue
            g=np.zeros(N);g[:nt]=gt;o=s.off[iy];g[nt+o:nt+o+s.nk[iy]]=ga;g[nt+na+o:nt+na+o+s.nk[iy]]=gb;rows.append(sp.csr_matrix(g));rhs.append(e-g@z)
        rows=rows[-9000:];rhs=rhs[-9000:];G=sp.vstack(rows).tocsr();h=np.array(rhs);m=len(h)
        c=np.zeros(N+1);c[-1]=-1;Am=sp.hstack([-G,sp.csr_matrix(np.ones((m,1)))]).tocsc();o=linprog(c,A_ub=Am,b_ub=h,bounds=[*zip(lo,hi),(None,1.)],method='highs-ipm')
        if o.x is not None: up=min(up,o.x[-1]) if m<9000 else o.x[-1];zl=o.x[:-1]
        q+=1
        if q%show==0: print('  it',q,'%.0fs'%(time.time()-t0),'best %.4f'%best[0],'upper %.4f'%up,flush=True)
        # level step: l1-projection of the best point on {model>=level}
        lev=best[0]+lam*(up-best[0]);zb=best[1]
        c2=np.r_[np.zeros(N),1.];sc=np.r_[3*np.ones(nt),np.ones(2*na)]
        # min t s.t. |z-zb|<=t*sc, G z + h >= lev
        E=sp.identity(N,format='csr');S=sp.csr_matrix(sc[:,None]);AA=sp.vstack([sp.hstack([-G,sp.csr_matrix((m,1))]),sp.hstack([E,-S]),sp.hstack([-E,-S])]).tocsc();bb=np.r_[h-lev,zb,-zb]
        o=linprog(c2,A_ub=AA,b_ub=bb,bounds=[*zip(lo,hi),(0,None)],method='highs-ipm');z=o.x[:-1] if o.x is not None else .5*(zb+zl)
        if up-best[0]<4e-4: break
    return best[0],up,unp(best[1])
if __name__=='__main__':
    kq.LMX[0]=4;ns2.EXT=(.08,60,11);st=pickle.load(open('rsl.pkl','rb'));v=st['v'];X,A,B=st['R'];k=build(v[:16],nb=(4,)*5);k.g.dl=gain(k.g.A);k.src=k.sources();s=RS(k)
    b,u,R=level(s,X,A,B,540);print('best %.4f upper %.4f'%(b,u));pickle.dump(dict(v=v,R=R,b=b,u=u),open('rsub.pkl','wb'))
