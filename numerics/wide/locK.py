"""convex problem: a_r,a_t,b >= 0 functions of r;  maximise t:  C_Q - K >= t ,  K - V_y/2 >= t*w for all y"""
from unif import *
from scipy.optimize import minimize
class LK:
    def __init__(s,F,C,ys,kn,iso):
        s.F=F;s.C=C;s.ys=ys;s.iso=iso;s.lm=F.A.lmax;s.no=F.A.no;Q=F.Q;lr=np.log(Q.r);lk=np.log(kn);n=len(kn);s.n=n;s.idx=np.clip(np.searchsorted(lk,lr)-1,0,n-2);s.t=np.clip((lr-lk[s.idx])/(lk[s.idx+1]-lk[s.idx]),0,1)
        s.V=[[.5*Vy(F,y,m) for m in (0,1)] for y in ys]
    def fn(s,y): return np.exp((1-s.t)*y[s.idx]+s.t*y[s.idx+1])
    def Kl(s,ar,at,b):
        Q=s.F.Q;return [.5*(g*(ar*Q.w))@g.T+(U*(Q.w*(l*(l+1)*at/(2*Q.r**2)+b)))@U.T for l,(U,g) in enumerate(zip(Q.U,Q.G))]
    def ev(s,z,beta,full=False):
        n=s.n;Q=s.F.Q;f=[s.fn(z[i*n:(i+1)*n]) for i in range(2 if s.iso else 3)]
        ar,at,b=(f[0],f[0],f[1]) if s.iso else f
        K=s.Kl(ar,at,b);lm=s.lm;blocks=[]   # (matrix eig list, sign, l-list)
        E=[];
        for l in range(lm+1):
            n0=s.no[l] if l<len(s.no) else 0;e,u=np.linalg.eigh((s.C[l]-K[l])[n0:,n0:]);E.append((e,u,-1,[(l,slice(None),n0)]))
        for iy,y in enumerate(s.ys):
            for m in (0,1):
                ls=list(range(m,lm+1));H=sl.block_diag(*[K[l] for l in ls])-s.V[iy][m];e,u=np.linalg.eigh(H);off=np.cumsum([0]+[K[l].shape[0] for l in ls]);E.append((e,u,1,[(l,slice(off[i],off[i+1]),0) for i,l in enumerate(ls)]))
        em=min(x[0][0] for x in E)
        if full: return em,[round(float(x[0][0]),4) for x in E]
        Z=0;gr=[np.zeros(len(b)) for _ in range(3)]
        for e,u,sg,parts in E:
            w=np.exp(-beta*(e-em));k=w>1e-9
            if not k.any(): continue
            Z+=w.sum()
            for l,sl_,n0 in parts:
                uu=u[sl_][:,k];U=uu.T@Q.U[l][n0:];g=uu.T@Q.G[l][n0:];wk=sg*w[k];gr[0]+=.5*(wk@g**2);gr[1]+=wk@U**2*l*(l+1)/(2*Q.r**2);gr[2]+=wk@U**2
        val=em-np.log(Z)/beta;G=[]
        gg=[(gr[0]+gr[1])*ar,gr[2]*b] if s.iso else [gr[0]*ar,gr[1]*at,gr[2]*b]
        for h in gg: h=h*Q.w/Z;G.append(np.bincount(s.idx,h*(1-s.t),n)+np.bincount(s.idx,h*s.t,n))
        return -val,-np.concatenate(G)
    def run(s,z,betas=(40,150,500),it=150):
        for be in betas: z=minimize(lambda q:s.ev(q,be),z,jac=True,method='L-BFGS-B',options=dict(maxiter=it)).x
        return z,s.ev(z,0,True)
if __name__=='__main__':
    name=sys.argv[1];iso=int(sys.argv[2]);lm=int(sys.argv[3]);ys=np.array([.03,.12,.25,.4,.6,.85,1.15,1.6,2.2,3.,4.2,6.,9.]) if name=='F' else np.array([.03,.1,.2,.35,.55,.8,1.1,1.5,2.1,3.,4.2,6.,9.])
    v=pickle.load(open(f'e0_{name}_v0.pkl','rb'))['bv'];ext=(.12,60,9) if name=='F' else (.1,80,9);F=FRB(name,lm,8,cfg(name,lm,(4,)*(lm+1),(.25,40),ext),v[:14]);F.S.prep(getx(name,v[:14]));C=[c.copy() for c in F.S.Cm]
    kn=np.geomspace(.03,12,11);a=np.clip(.4*kn,.01,.85);z0=np.log(np.r_[a,1/(8*a)]) if iso else np.log(np.r_[a,a,1/(8*a)])
    P=LK(F,C,ys,kn,iso);t=time.time();print('start',P.ev(z0,0,True)[0]);z,r=P.run(z0,(20,40,80,160,320,640,1280,2500),1500);n=len(kn);print(name,'iso' if iso else 'aniso','max t %.4f'%r[0],round(time.time()-t));print(' C-K per l',r[1][:lm+1]);print(' K-V_y/2 (m0,m1) per y',r[1][lm+1:])
    for nm,q in zip(('a','b') if iso else ('ar','at','b'),np.split(np.exp(z),2 if iso else 3)): print(' ',nm,q.round(3).tolist())
    print('  8ab',(8*np.exp(z[:n])*np.exp(z[-n:])).round(2).tolist(),flush=True);pickle.dump((kn,z,iso),open(f'locK_{name}_{iso}.pkl','wb'))
