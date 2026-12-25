"""interior point (Newton) for the radial margin: max t, T_y - K_y >= t on Q, all l<=lm.  block arrow: tau global, fields per y"""
from rsl import *
class IP:
    def __init__(p,s):
        p.s=s;n=s.n;p.I=np.array([i for i in range(n) for j in range(i)]);p.J=np.array([j for i in range(n) for j in range(i)]);p.nt=len(p.I);p.C=[s.g.S.Cm[l][s.no[l]:,s.no[l]:] for l in range(s.lm+1)]
        r=s.Q.r;p.w=s.Q.w;p.dist=[np.maximum(np.abs(r-y),1e-6) for y in s.y];p.st=[]
        for iy in range(s.ny):
            m=s.nk[iy];S=np.zeros((m-1,len(r)));S[s.idx[iy],np.arange(len(r))]=s.ins[iy];p.st.append(S)
    def unp(p,x):
        n=p.s.n;Y=np.zeros((n,n));Y[p.I,p.J]=x;Y[p.J,p.I]=-x;return Y
    def ev(p,x,t,Z,mu,deriv=True,tgt=None):
        """objective t + mu*(sum logdet + sum log constraints); maximise"""
        s=p.s;c=s.c;r=s.Q.r;X=p.unp(x);nt=p.nt;val=t;g0=np.zeros(nt+1);g0[-1]=1.;H0=np.zeros((nt+1,nt+1));blk=[]
        for iy in range(s.ny):
            m=s.nk[iy];z=Z[iy];A,B,SL=z[:m],z[m:2*m],z[2*m:];dk=np.diff(s.ak[iy]);d=np.diff(B)/dk
            con=[A-1e-3,1-A,B+1e-9,1+1e-9-B,SL-d,SL+d]
            if min(q.min() for q in con)<=0: return -np.inf,None,None,None
            val+=mu*sum(np.log(q).sum() for q in con);Ha=s.Ha[iy];a=A@Ha;al=B@Ha;sl_=SL@p.st[iy];hy=s.Hy[:,iy];tv=(X@hy)@s.H;nz=len(z)
            pot0=tv-t-al**2*c*c/(2*a)-c*(1-al)/p.dist[iy]-.5*c*sl_
            if deriv:
                # dpot rows: tau, t, fields
                Dt=np.zeros((nt+1,len(r)));Dt[:nt]=s.H[p.I]*hy[p.J][:,None]-s.H[p.J]*hy[p.I][:,None];Dt[-1]=-1
                Dz=np.concatenate([Ha*(al**2*c*c/(2*a*a)),Ha*(-al*c*c/a+c/p.dist[iy]),-.5*c*p.st[iy]]);Dk=np.zeros((nz,len(r)));Dk[:m]=-.5*Ha
                gz=np.zeros(nz);Hz=np.zeros((nz,nz));Hc=np.zeros((nz,nt+1))
            for l in range(s.lm+1):
                U,G=s.Q.U[l][s.no[l]:],s.Q.G[l][s.no[l]:];ll=l*(l+1)/(2*r*r);M=p.C[l]+(U*((pot0-ll*a)*p.w))@U.T-.5*(G*(a*p.w))@G.T
                try: L=np.linalg.cholesky(M)
                except np.linalg.LinAlgError: return -np.inf,None,None,None
                val+=mu*2*np.log(np.diag(L)).sum()
                if deriv:
                    LU=sl.solve_triangular(L,U*np.sqrt(p.w),lower=True);LG=sl.solve_triangular(L,G*np.sqrt(p.w),lower=True);S0=(LU.T@LU);S1=(LU.T@LG);S2=(LG.T@LG);d0=np.diag(S0).copy();d1=np.diag(S2).copy();S0*=S0;S1*=S1;S2*=S2
                    Dl=Dz.copy();Dl[:m]-=Ha*ll;g0+=mu*(Dt@d0);gz+=mu*(Dl@d0+Dk@d1)
                    TS=Dt@S0;H0-=mu*(TS@Dt.T);ZS=Dl@S0+Dk@S1.T;ZG=Dl@S1+Dk@S2;Hz-=mu*(ZS@Dl.T+ZG@Dk.T);Hc-=mu*(ZS@Dt.T)
                    # second derivative of -al^2c^2/2a
                    q=d0*mu;aa=-al**2*c*c/a**3*q;ab=al*c*c/a**2*q;bb=-c*c/a*q;Hz[:m,:m]+=(Ha*aa)@Ha.T;Hz[:m,m:2*m]+=(Ha*ab)@Ha.T;Hz[m:2*m,:m]+=(Ha*ab)@Ha.T;Hz[m:2*m,m:2*m]+=(Ha*bb)@Ha.T
            if deriv:
                DB=np.zeros((m-1,m));DB[np.arange(m-1),np.arange(m-1)]=-1/dk;DB[np.arange(m-1),np.arange(1,m)]=1/dk
                gz[:m]+=mu*(1/con[0]-1/con[1]);gz[m:2*m]+=mu*(1/con[2]-1/con[3]);np.fill_diagonal(Hz[:m,:m],np.diag(Hz[:m,:m])-mu*(1/con[0]**2+1/con[1]**2));np.fill_diagonal(Hz[m:2*m,m:2*m],np.diag(Hz[m:2*m,m:2*m])-mu*(1/con[2]**2+1/con[3]**2))
                for q,sg in ((con[4],-1),(con[5],1)):
                    E=np.zeros((m-1,nz));E[:,m:2*m]=sg*DB;E[:,2*m:]=np.eye(m-1);gz+=mu*(E.T@(1/q));Hz-=mu*((E.T*(1/q**2))@E)
                blk.append((gz,Hz,Hc))
        return val,g0,H0,blk
    def step(p,g0,H0,blk,reg=1e-9):
        S=-H0+reg*np.eye(len(g0))+1e-10*np.diag(np.abs(np.diag(H0)));b=g0.copy();fac=[]
        for gz,Hz,Hc in blk:
            sc=1/np.sqrt(np.abs(np.diag(Hz)));F0=sl.cho_factor(-Hz*np.outer(sc,sc)+1e-11*np.eye(len(gz)));F=(sc,F0);K=sc[:,None]*sl.cho_solve(F0,sc[:,None]*Hc);k=sc*sl.cho_solve(F0,sc*gz);S-=Hc.T@K;b+=Hc.T@k;fac.append((K,k))
        s2=1/np.sqrt(np.diag(S));d=s2*np.linalg.lstsq(S*np.outer(s2,s2),s2*b,rcond=1e-13)[0];dz=[k+K@d for K,k in fac];dec=g0@d+sum(gz@q for (gz,_,_),q in zip(blk,dz));return d,dz,dec
    def run(p,x,t,Z,mu0=1e-2,mu1=2e-6,fac=.25,maxt=500,show=True):
        T0=time.time();mu=mu0
        while True:
            for it in range(40):
                v,g0,H0,blk=p.ev(x,t,Z,mu);d,dz,dec=p.step(g0,H0,blk);h=1.
                while h>1e-10:
                    xn,tn,Zn=x+h*d[:-1],t+h*d[-1],[z+h*q for z,q in zip(Z,dz)];vn=p.ev(xn,tn,Zn,mu,False)[0]
                    if vn>=v+.1*h*dec: break
                    h*=.5
                else: break
                x,t,Z=xn,tn,Zn
                if dec<.3*mu*10 or time.time()-T0>maxt: break
            if show: print('mu %.1e t %.5f it %d dec/mu %.2g %.0fs'%(mu,t,it,dec/mu,time.time()-T0),flush=True)
            if mu<=mu1 or time.time()-T0>maxt: break
            mu*=fac
        return x,t,Z
def start(s,X=None):
    A,B=start_raw(s);Z=[]
    for iy in range(s.ny):
        o=slice(s.off[iy],s.off[iy+1]);a=np.clip(A[o],.01,.95);b=np.clip(B[o],.01,.98);d=np.abs(np.diff(b)/np.diff(s.ak[iy]));Z.append(np.r_[a,b,d*1.05+.01/s.y[iy]])
    return Z
def mkrs(v,nb=(4,)*5,EXT=(.08,60,11),lm=3):
    kq.LMX[0]=4;ns2.EXT=EXT;k=build(v[:16],nb=nb);k.g.dl=gain(k.g.A);k.src=k.sources();return RS(k,lm=lm)
def fromraw(s,A,B,e=.01):
    Z=[]
    for iy in range(s.ny):
        o=slice(s.off[iy],s.off[iy+1]);a=np.clip(A[o],.004,.995);b=np.clip(B[o],.001,.999);d=np.abs(np.diff(b)/np.diff(s.ak[iy]));Z.append(np.r_[a,b,d+e/(s.y[iy]+.3)])
    return Z
if __name__=='__main__':
    st=pickle.load(open('rsub.pkl','rb'));v=st['v'];s=mkrs(v);p=IP(s);X,A,B=st['R'];x=X[p.I,p.J];Z=fromraw(s,A,B);t=-.01
    while p.ev(x,t,Z,1e-3,False)[0]==-np.inf: t*=1.5
    print('start t',t);x,t,Z=p.run(x,t,Z,1e-5,1e-7,.3);print('MARGIN %.5f'%t);pickle.dump(dict(v=v,x=x,t=t,Z=Z),open('rnt.pkl','wb'))
