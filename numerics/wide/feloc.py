"""large |y|: purely radial bound V_y/2 <= K (field al(r) n/2, kinetic weight a(r)); lowest eigenvalue on Q for each l"""
from fe import *
class LOC:
    def __init__(s,f,y,nk=16,lm=3,c=.5,tau=None):
        s.f=f;s.y=y;s.lm=lm;s.c=c;f.build(y);r=f.r;s.kn=np.unique(np.r_[np.geomspace(.3,60,nk),y*np.array([.25,.4,.55,.7,.85,1.,1.2,1.5,2.,3.])]);s.H=np.array([np.interp(r,s.kn,np.eye(len(s.kn))[i]) for i in range(len(s.kn))]);n=len(r);s.tau=0*r if tau is None else tau
        # derivative matrix consistent with T0: T0 = G^T G
        w,U=np.linalg.eigh(f.T0);s.P=[]
        for l in range(lm+1):
            Pl=[np.where(r<f.rm,g(np.minimum(r,f.rm)),0)*f.sw for g in ([f.S,f.S2] if l==0 else [f.p] if l==1 else [])];s.P.append(np.linalg.qr(np.array(Pl).T)[0] if Pl else np.zeros((n,0)))
        # element-wise stiffness for weights a(r): build gradient operator on Lobatto elements
        s.build_grad()
    def build_grad(s):
        f=s.f;y=s.y;n=6;ed=np.r_[0,np.geomspace(.03,70.,26)];w=[y*(1+q) for q in (-.6,-.4,-.25,-.15,-.08,-.04,0,.04,.08,.15,.25,.4,.6)];ed=np.unique(np.r_[ed[[np.abs(np.log(max(e,1e-9)/y))>.95 for e in ed]],w,0]);x,ww,D=lobatto(n);ne=len(ed)-1;N=ne*(n-1)+1;W=np.zeros(N);rows=[];rq=[]
        for e in range(ne): h=(ed[e+1]-ed[e])/2;W[np.arange(n)+e*(n-1)]+=h*ww
        q=np.sqrt(W);G=np.zeros((ne*n,N));rq=np.zeros(ne*n)
        for e in range(ne):
            h=(ed[e+1]-ed[e])/2;i=np.arange(n)+e*(n-1);G[np.ix_(np.arange(n)+e*n,i)]=np.sqrt(ww/h)[:,None]*D/q[i][None,:];rq[np.arange(n)+e*n]=ed[e]+h*(x+1)
        s.G=G[:,1:N-1];s.rq=rq;s.Hq=np.array([np.interp(rq,s.kn,np.eye(len(s.kn))[i]) for i in range(len(s.kn))]);assert np.abs(.5*s.G.T@s.G-f.T0).max()<1e-6*np.abs(f.T0).max()
    def ev(s,z,beta=200.):
        f=s.f;r=f.r;c=s.c;nk=len(s.kn);la,lb=z[:nk],z[nk:];A=1/(1+np.exp(-la));B=1/(1+np.exp(-lb));a=A@s.H;aq=A@s.Hq;al=B@s.H;dk=np.diff(B)/np.diff(s.kn);idx=np.clip(np.searchsorted(s.kn,r)-1,0,nk-2);ins=(r>s.kn[0])&(r<s.kn[-1]);da=np.where(ins,dk[idx],0.);sg=np.sign(da)
        dist=np.maximum(np.abs(r-s.y),1e-6);ex=c*(1-al)/dist+.5*c*np.abs(da);pot=al**2*c*c/(2*a);E=[];V=[]
        for l in range(s.lm+1):
            M=.5*(s.G.T*(1-aq))@s.G+np.diag(f.U(r)+s.tau+l*(l+1)/(2*r*r)*(1-a)-ex-pot);P=s.P[l]
            if P.shape[1]: HP=M@P;M=M-HP@P.T-P@HP.T+P@(P.T@HP)@P.T+50*P@P.T
            e,u=sl.eigh(M,subset_by_index=[0,2]);E.append(e);V.append(u)
        em=min(e[0] for e in E);Z=0;gA=np.zeros(nk);gB=np.zeros(nk)
        for l in range(s.lm+1):
            for e,u in zip(E[l],V[l].T):
                w=np.exp(-beta*(e-em))
                if w<1e-8: continue
                Z+=w;gu=(s.G@u)**2;d=u*u;gA+=w*(-.5*s.Hq@gu+s.H@(d*(-l*(l+1)/(2*r*r)+al**2*c*c/(2*a*a))));gB+=w*(s.H@(d*(c/dist-al*c*c/a)))
                t=d*(-.5*c*sg)*ins/np.diff(s.kn)[idx];gB+=w*(np.bincount(idx+1,t,nk)-np.bincount(idx,t,nk))
        val=em-np.log(Z)/beta;return -val,-np.r_[gA/Z*A*(1-A),gB/Z*B*(1-B)],em,[round(float(e[0]),4) for e in E]
    def run(s,it=150):
        best=(-9,)
        for w in (.5,1.2):
            b0=np.exp(-(np.log(s.kn/s.y)/w)**2*1.5);a0=np.clip(.45*s.kn/1.2,.02,.95)*np.clip(b0+.02,0,1);lg=lambda p:np.log(np.clip(p,1e-3,.995)/(1-np.clip(p,1e-3,.995)));z=np.r_[lg(a0),lg(b0)]
            for be in (50,200,800): z=minimize(lambda q:s.ev(q,be)[:2],z,jac=True,method='L-BFGS-B',options=dict(maxiter=it)).x
            o=s.ev(z,800);best=max(best,(o[2],o[3],z),key=lambda q:q[0])
        return best
if __name__=='__main__':
    st=pickle.load(open('tl_6_keep.pkl','rb'));v,T=st['v'],st['T'];kq.LMX[0]=6;s,d=mk(v,.0);f=FE(s)
    for y in (3.,4.,5.25,7.,10.,15.,25.,45.):
        L=LOC(f,y);o=L.run();print('y %.2f'%y,'radial bound: %.4f'%o[0],o[1],'exact (l<=10) %.4f'%f.low(y,0*f.r,10),flush=True)
