"""richer radial bound: V/2 <= 1/2 p ar p + as l(l+1)/2r^2 + W(r);  field F=(Fr,Fth), Fr=al n_r/4+de cos+ga, Fth=al n_th/4+be sin
W(r) >= max_th (1-al)/(2d)-al' n_r/4-(de'+2de/r)cos-(ga'+2ga/r)-2 be cos/r+2Fr^2/ar+2Fth^2/as"""
from rnt import *
TH=np.array([0,.03,.08,.16,.3,.5,.8,1.1,1.4,1.7,2.1,2.6,np.pi])
class RY:
    def __init__(q,s,iy,use=(1,1,1),nk=None):
        q.s=s;y=q.y=s.y[iy];r=q.r=s.Q.r;k=q.k=s.ak[iy];n=len(k);H=np.array([np.interp(r,k,np.eye(n)[i]) for i in range(n)]);ins=(r>k[0])&(r<k[-1]);ix=np.clip(np.searchsorted(k,r)-1,0,n-2);dk=np.diff(k);dH=np.zeros((n,len(r)));j=np.arange(len(r));dH[ix[ins],j[ins]]=-1/dk[ix[ins]];dH[ix[ins]+1,j[ins]]=1/dk[ix[ins]]
        i0=int(np.argmin(np.abs(k-y)));q.i0=i0;free=np.array([i for i in range(n) if i!=i0]);q.free=free;Z=np.zeros_like(H)
        # variables: ar(n), as(n), al(n-1), be(n), de(n), ga(n)
        nv=[n,n,n-1,n,n,n];o=np.cumsum([0]+nv);q.o=o;q.nz=o[-1];q.nl=8;D=np.zeros((q.nl,q.nz,len(r)));sc=np.minimum(r,1.)
        D[0,o[0]:o[1]]=H;D[1,o[1]:o[2]]=H;D[2,o[2]:o[3]]=H[free];D[3,o[2]:o[3]]=dH[free];D[4,o[3]:o[4]]=H*use[0];D[5,o[4]:o[5]]=H*use[1];D[6,o[4]:o[5]]=dH*use[1];D[7,o[5]:o[6]]=H*use[2]
        q.D=D;q.gD=np.zeros((q.nz,len(r)));q.gD[o[5]:o[6]]=dH*use[2];q.c0=np.zeros((q.nl,len(r)));q.c0[2]=H[i0];q.c0[3]=dH[i0]
        c,sn=np.cos(TH)[:,None],np.sin(TH)[:,None];d=np.sqrt(r*r+y*y-2*r*y*c);q.c,q.sn,q.d=c,sn,np.maximum(d,1e-9);q.nr=(r-y*c)/q.d;q.nt=y*sn/q.d;q.H=H
        q.V0=1/np.maximum(r,y)
    def W(q,z,ep,der=True):
        """softmax over angles; returns W, dW (nl x nr), d2W"""
        L=np.tensordot(z,q.D,(0,1))if False else np.einsum('ajr,j->ar',q.D,z)+q.c0;ar,as_,al,dal,be,de,dde,ga=L;r=q.r;c,sn,d,nr,nt=q.c,q.sn,q.d,q.nr,q.nt;Fr=al*nr/4+de*c+ga;Ft=al*nt/4+be*sn
        f=(1-al)/(2*d)-dal*nr/4-(dde+2*de/r)*c-2*ga/r-2*be*c/r+2*Fr**2/ar+2*Ft**2/as_-(z@q.gD);m=f.max(0);w=np.exp((f-m)/ep);S=w.sum(0);w/=S;W=m+ep*np.log(S)
        if not der: return W,L
        na=len(TH);nR=len(r);one=np.ones((na,nR));g=np.zeros((q.nl,na,nR));g[0]=-2*Fr**2/ar**2;g[1]=-2*Ft**2/as_**2;g[2]=-1/(2*d)+Fr*nr/ar+Ft*nt/as_;g[3]=-nr/4;g[4]=-2*c/r+4*Ft*sn/as_;g[5]=-2*c/r+4*Fr*c/ar;g[6]=-c*one;g[7]=-2/r+4*Fr/ar
        G=np.einsum('atr,tr->ar',g,w);HH=np.einsum('atr,btr,tr->abr',g,g,w)/ep-np.einsum('ar,br->abr',G,G)/ep
        # second derivs: 4/ar (dFr - Fr/ar dar)^2 etc
        u=np.zeros_like(g);u[0]=-Fr/ar;u[2]=nr/4;u[5]=c;u[7]=1.;HH+=np.einsum('atr,btr,tr->abr',u,u,w*4/ar)
        u=np.zeros_like(g);u[1]=-Ft/as_;u[2]=nt/4;u[4]=sn;HH+=np.einsum('atr,btr,tr->abr',u,u,w*4/as_);return W,L,G,HH
def solve_y(s,iy,tv,use=(1,1,1),qq=None,show=False,z=None,mus=(1e-3,1e-4,1e-5,2e-6),eps=(.02,.005,.001,.0004),lm=None):
    q=RY(s,iy,use) if qq is None else qq;y=q.y;r=q.r;w=s.Q.w;o=q.o;lm=s.lm if lm is None else lm;C=[s.g.S.Cm[l][s.no[l]:,s.no[l]:] for l in range(lm+1)]
    if z is None and qq is not None: z=q.z0()
    if z is None: b=np.exp(-(np.log(q.k/y)/.9)**2);z=np.concatenate([np.clip(np.clip(.4*q.k,.02,.9)*np.clip(b+.05,0,1),.004,.95),np.clip(.4*q.k,.02,.9),b[q.free],0*q.k,0*q.k,0*q.k])
    nact=o[2];t=None
    def ev(z,t,mu,ep,der=True):
        a=z[:nact]
        if a.min()<=1e-3 or a.max()>=1: return (-np.inf,)
        val=t+mu*(np.log(a-1e-3)+np.log(1-a)).sum()-1e-7*(z[nact:]**2).sum()
        R=q.W(z,ep,der);W,L=R[:2];Ms=0;g=np.zeros(len(z)+1);g[-1]=1.;Hh=np.zeros((len(z)+1,)*2)
        if der:
            G,HH=R[2:];Dp=-(np.einsum('ar,ajr->jr',G,q.D)-q.gD);Dk=-.5*q.D[0];g[:nact]+=mu*(1/(a-1e-3)-1/(1-a));g[nact:-1]-=2e-7*z[nact:];Hh[np.arange(nact),np.arange(nact)]-=mu*(1/(a-1e-3)**2+1/(1-a)**2);Hh[np.arange(nact,len(z)),np.arange(nact,len(z))]-=2e-7;D0=0
        for l in range(lm+1):
            U,Gr=s.Q.U[l][s.no[l]:],s.Q.G[l][s.no[l]:];ll=l*(l+1)/(2*r*r);M=C[l]+(U*((tv-t-W-ll*L[1])*w))@U.T-.5*(Gr*(L[0]*w))@Gr.T
            try: Lc=np.linalg.cholesky(M)
            except np.linalg.LinAlgError: return (-np.inf,)
            val+=mu*2*np.log(np.diag(Lc)).sum()
            if der:
                LU=sl.solve_triangular(Lc,U*np.sqrt(w),lower=True);LG=sl.solve_triangular(Lc,Gr*np.sqrt(w),lower=True);S0=LU.T@LU;S1=LU.T@LG;S2=LG.T@LG;d0=np.diag(S0).copy();d1=np.diag(S2).copy();S0*=S0;S1*=S1;S2*=S2
                X=np.vstack([Dp-ll*q.D[1],-np.ones(len(r))]);K=np.vstack([Dk,np.zeros(len(r))]);g+=mu*(X@d0+K@d1);XS=X@S0+K@S1.T;XG=X@S1+K@S2;Hh-=mu*(XS@X.T+XG@K.T);D0=D0+d0
        if der:
            HD=np.einsum('abr,bjr->ajr',HH*D0,q.D);Hh[:-1,:-1]-=mu*np.einsum('air,ajr->ij',q.D,HD)
            return val,g,Hh
        return (val,)
    t=-1.
    while ev(z,t,1e-3,eps[0],False)[0]==-np.inf: t=t*1.5
    for mu,ep in zip(mus,eps):
        while ev(z,t,mu,ep,False)[0]==-np.inf: t-=.01
        for it in range(60):
            v,g,Hh=ev(z,t,mu,ep);sc=1/np.sqrt(np.abs(np.diag(Hh))+1e-14);d=sc*np.linalg.lstsq(-Hh*np.outer(sc,sc),sc*g,rcond=1e-12)[0];dec=g@d;h=1.
            while h>1e-9:
                vn=ev(z+h*d[:-1],t+h*d[-1],mu,ep,False)[0]
                if vn>=v+.1*h*dec: break
                h*=.5
            else: break
            z=z+h*d[:-1];t=t+h*d[-1]
            if dec<mu: break
        if show: print('   mu %.0e t %.5f it %d'%(mu,t,it),flush=True)
    return t,z,q
if __name__=='__main__':
    st=pickle.load(open('rnt.pkl','rb'));v=st['v'];s=mkrs(v);p=IP(s);X=p.unp(st['x'])
    for iy in (14,17,20,23,26,29,32):
        tv=(X@s.Hy[:,iy])@s.H;t0=time.time();a=[solve_y(s,iy,tv,u)[0] for u in ((0,0,0),(1,0,0),(1,1,0),(1,1,1))];print('y %.2f'%s.y[iy],'simple+ar/as %.4f  +be %.4f  +de %.4f  +ga %.4f'%tuple(a),'%.0fs'%(time.time()-t0),flush=True)
