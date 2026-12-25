"""cutting planes for: max t,  C_Q-K>=t, K-V_y/2>=t for all y;   K = 1/2(ar|d_r f|^2 + at|tangential|^2)+b, piecewise linear in r"""
from locK import *
from scipy.optimize import linprog
class LP(LK):
    def __init__(s,F,C,ys,kn,aniso=True,ms=(0,1)):
        s.F=F;s.C=C;s.ys=ys;s.lm=F.A.lmax;s.no=[F.A.no[l] if l<len(F.A.no) else 0 for l in range(s.lm+1)];Q=F.Q;n=len(kn);s.n=n;s.kn=kn
        r=Q.r;s.H=np.array([np.interp(r,kn,np.eye(n)[i]) for i in range(n)])  # hats
        # b basis: hats / r-like scaling near 0:  b = hat * (1+ .1/r)
        s.Hb=s.H*(1+.05/r);s.V=[[.5*Vy(F,y,m) for m in ms] for y in ys];s.ms=ms;s.aniso=aniso
    def funcs(s,z): n=s.n;return z[:n]@s.H,z[n:2*n]@s.H,z[2*n:]@s.Hb
    def cuts(s,z,ncut=2,tol=1e-6):
        Q=s.F.Q;ar,at,b=s.funcs(z);K=s.Kl(ar,at,b);A=[];rhs=[];lows=[]
        def row(parts,k,sg):
            g=np.zeros(3*s.n)
            for l,uu,n0 in parts:
                U=uu[:,k]@Q.U[l][n0:];G=uu[:,k]@Q.G[l][n0:];g[:s.n]+=s.H@(.5*G**2*Q.w);g[s.n:2*s.n]+=s.H@(l*(l+1)/(2*Q.r**2)*U**2*Q.w);g[2*s.n:]+=s.Hb@(U**2*Q.w)
            return sg*g
        for l in range(s.lm+1):
            n0=s.no[l];e,u=np.linalg.eigh((s.C[l]-K[l])[n0:,n0:]);lows.append(e[0])
            for k in range(min(ncut,len(e))): g=row([(l,u,n0)],k,-1);A.append(g);rhs.append(e[k]-g@z)   # value(z') = rhs + g z' >= t
        for iy in range(len(s.ys)):
            for im,m in enumerate(s.ms):
                ls=list(range(m,s.lm+1));H=sl.block_diag(*[K[l] for l in ls])-s.V[iy][im];e,u=np.linalg.eigh(H);off=np.cumsum([0]+[K[l].shape[0] for l in ls]);lows.append(e[0])
                for k in range(ncut): g=row([(l,u[off[i]:off[i+1]],0) for i,l in enumerate(ls)],k,1);A.append(g);rhs.append(e[k]-g@z)
        return np.array(A),np.array(rhs),np.array(lows)
    def solve(s,z,it=60,tr=.3):
        A=np.zeros((0,3*s.n));R=np.zeros(0);best=(-9,z)
        for i in range(it):
            a,r,low=s.cuts(z);v=low.min()
            if v>best[0]+1e-5: best=(v,z.copy(),low);tr=min(tr*1.5,1.)
            else: tr*=.7
            A=np.r_[A,a];R=np.r_[R,r];zb=best[1]
            n=3*s.n;c=np.zeros(n+1);c[-1]=-1;Au=np.c_[-A,np.ones(len(A))];bu=R
            lo=np.maximum(zb-tr*np.maximum(np.abs(zb),.02),0.);hi=zb+tr*np.maximum(np.abs(zb),.02);hi[:2*s.n]=np.minimum(hi[:2*s.n],1.)
            Aeq=None;beq=None
            if not s.aniso: Aeq=np.c_[np.eye(s.n),-np.eye(s.n),np.zeros((s.n,s.n+1))];beq=np.zeros(s.n)
            sol=linprog(c,A_ub=Au,b_ub=bu,A_eq=Aeq,b_eq=beq,bounds=[*zip(lo,hi),(None,None)],method='highs')
            if sol.x is None: break
            z=sol.x[:-1];up=sol.x[-1]
            if up-best[0]<1e-4 and tr>=.2: break
            if tr<1e-4: break
            if len(A)>4000: k=(R+A@best[1])<best[0]+.5;A=A[k];R=R[k]
        return best,up,i
def setup(name,lm,ext,v,nr=9):
    F=FRB(name,lm,8,cfg(name,lm,(4,)*(lm+1),(.25,40),ext),v[:14]);F.S.prep(getx(name,v[:14]));return F,[c.copy() for c in F.S.Cm]
if __name__=='__main__':
    name=sys.argv[1];lm=int(sys.argv[2]);an=bool(int(sys.argv[3]));src=sys.argv[4]
    ys=np.array([.02,.08,.16,.25,.36,.5,.65,.85,1.1,1.4,1.8,2.3,3.,4.,5.5,8.]);v=pickle.load(open(src,'rb'))['bv'];F,C=setup(name,lm,(.12,60,9) if name=='F' else (.1,80,9),v)
    kn=np.r_[0,.03,.08,.15,.25,.4,.6,.85,1.2,1.7,2.4,3.5,5.,8.,40.];P=LP(F,C,ys,kn,an);a=np.clip(.4*kn,.004,.85);b=1/(8*np.maximum(a,.01))/(1+.05/np.maximum(kn,.02));z0=np.r_[a,a,b];t=time.time();best,up,i=P.solve(z0,it=int(sys.argv[5]));n=P.n
    print(name,src,'aniso' if an else 'iso','lm',lm,'t %.4f  upper %.4f it %d'%(best[0],up,i),round(time.time()-t));print(' C-K',best[2][:lm+1].round(3).tolist());print(' K-Vy/2',best[2][lm+1:].reshape(-1,2).round(3).tolist())
    for nm,q in zip(('ar','at','b'),np.split(best[1],3)): print(' ',nm,q.round(3).tolist(),flush=True)
