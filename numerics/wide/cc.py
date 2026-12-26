"""cell test for the provable form: Sigma on cells r=y*t, t=tc(1+h xi), y=yc(1+d eta) as polynomial of degree (p,q); defect against the matrices, Gershgorin margin.
scaled states: w,chi by sqrt(rc) (constant per cell), s-states by constants"""
import os,sys,time,pickle,numpy as np,rx,cz
from rx import CT
TW=.002
def thp(T,y,L,m,par):
    'largest admissible x -> smallest theta at r=y'
    for th in np.geomspace(.03,30,120):
        if cz.build(T,y,L,m,np.array([y*(1-TW),y*(1-TW/2),y*(1+TW/2),y*(1+TW)]),par,th=th)[5].min()>1e-3: return th*1.05
    return None
def integ(T,yy,L,m,nodes,par,kw,sub=6,R=None,th=None):
    """Sigma at the given decreasing radii t*y"""
    out=[]
    r=nodes*yy;fine=[r[0]]
    for a,b in zip(r[:-1],r[1:]): fine+=list(np.exp(np.linspace(np.log(a),np.log(b),sub+1))[1:])
    fine=np.array(fine);g=np.r_[fine,np.sqrt(fine[1:]*fine[:-1])];M,A,K,B,(nc,ne,ns),G=cz.build(T,yy,L,m,g,par,**kw)
    if th:
        i_=np.abs(g/yy-1)<TW*1.0000001;M[i_]=cz.build(T,yy,L,m,g[i_],par,**kw,th=th)[0]
    kk=[k for _,k,_ in cz.EXK[0]];X=B.copy();N=len(fine)
    for i in range(nc): X[i,i]=.5/g[0]
    for i in range(ne): X[nc+i,nc+i]=(kk[i]+1)/g[0]
    f=lambda X,j:-g[j]*(M[j]+X@A[j]+(X@A[j]).T-(X*K[j])@X);out.append(X.copy())
    for t in range(N-1):
        h=np.log(fine[t+1]/fine[t]);k1=f(X,t);k2=f(X+h/2*k1,N+t);k3=f(X+h/2*k2,N+t);k4=f(X+h*k3,t+1);X=X+h/6*(k1+2*k2+2*k3+k4)
        if (t+1)%sub==0: out.append(X.copy())
    return np.array(out),(nc,ne,ns)
def run(T,yc,L,m,par=None,d=.05,ratio=1.22,p=8,q=4,R=45.,rmin=.01,kw=dict(dw=float(os.environ.get("DW","1e-3")),dchi=float(os.environ.get("DCHI","1e-4")),ds=float(os.environ.get("DS","1e-3")),dh=float(os.environ.get("DH","2e-5")))):
    cb=np.polynomial.chebyshev;x=np.cos(np.pi*(np.arange(p+1)+.5)/(p+1));xe=np.cos(np.pi*(np.arange(q+1)+.5)/(q+1));h=(ratio-1)/(ratio+1);k1=int(np.ceil(np.log(R/yc)/np.log(ratio)));k0=int(np.floor(np.log(rmin/yc)/np.log(ratio)));edges=ratio**np.arange(k0,k1+1.);nr_=[f(2.5**-j*.078125*k) for j in range(5) for k in (1,) for f in (lambda u:1-u,lambda u:1+u)];edges=np.sort(np.r_[edges[(edges<.9)|(edges>1.1)],1.,nr_]);th=thp(T,yc*(1-d),L,m,par) if yc<4 else thp(T,yc*(1+d),L,m,par);print('theta',th);cen=(edges[1:]+edges[:-1])/2
    hs=(edges[1:]-edges[:-1])/(edges[1:]+edges[:-1]);nodes=np.concatenate([np.r_[c*(1+h),c*(1+h*x)] for c,h in zip(cen[::-1],hs[::-1])]+[[edges[0]]]);S=[]
    for e in xe: s,dims=integ(T,yc*(1+d*e),L,m,nodes,par,kw,th=th);S.append(s)
    S=np.array(S);n=S.shape[-1];nc,ne,ns=dims;Vx=np.linalg.inv(np.vander(x,p+1,increasing=True));Ve=np.linalg.inv(np.vander(xe,q+1,increasing=True));res=[]
    xt=np.linspace(-1,1,2*p+3);et=np.linspace(-1,1,2*q+3)
    for ci,c in enumerate(cen[::-1]):
        h=hs[::-1][ci];tk=dict(th=th) if abs(c-1)<TW else {}
        Q=S[:,ci*(p+2)+1:(ci+1)*(p+2)];C=np.einsum('ab,cd,bdij->caij',Ve,Vx,Q)          # C[i_xi,j_eta]
        rc=c*yc;sc=np.r_[np.full(nc+ne,np.sqrt(rc)),np.array([1.]*ns)];worst=0;gm=9.;dg=[]
        for e in et:
            yy=yc*(1+d*e);r=yy*c*(1+h*xt);M,A,K,B,_,G=cz.build(T,yy,L,m,r,par,**{**kw,'dw':0.,'dchi':0.,'ds':0.,'dh':0.},**tk);pe=e**np.arange(q+1.)
            for j,xx in enumerate(xt):
                px=xx**np.arange(p+1.);dx=np.r_[0,np.arange(1,p+1)*xx**np.arange(p*1.)];X=np.einsum('a,b,abij->ij',px,pe,C);dX=np.einsum('a,b,abij->ij',dx,pe,C)/(h*c*yy);D=(dX+M[j]+X@A[j]+(X@A[j]).T-(X*K[j])@X)*sc[:,None]*sc*rc;gm=min(gm,np.linalg.eigvalsh(D)[0]);off=np.abs(D).sum(1)-np.abs(np.diag(D));dg.append((np.diag(D)-off))
        Cs=C*sc[:,None]*sc;dg=np.array(dg);res.append((c,rc,gm,dg[:,:nc].min(),dg[:,nc:nc+ne].min() if ne else 0,dg[:,nc+ne:].min() if ns else 0,np.abs(Cs[:,:,:nc+ne,:nc+ne]).max(),np.abs(Cs).max()))
    return np.array(res),dims
if __name__=='__main__':
    rx.CRU=2;rx.SPH=1;D=pickle.load(open('datl.pkl','rb'));T=CT(D);y=float(sys.argv[1]);L=int(sys.argv[2]);m=int(sys.argv[3]);p,q=int(sys.argv[4]),int(sys.argv[5]);t0=time.time()
    par=D['FLD'].get(float(sys.argv[6])) if len(sys.argv)>6 else None
    if par and float(sys.argv[6])!=y: par=tuple(np.array(par)*np.array([y/float(sys.argv[6]),y/float(sys.argv[6]),1,1]+[y/float(sys.argv[6])]*4))
    o,dims=run(T,y,L,m,p=p,q=q,par=par);np.set_printoptions(linewidth=170,suppress=False,precision=2);print('y',y,'dims',dims,'cells',len(o),'%.0fs'%(time.time()-t0));print('worst Gershgorin margins: w %.1e chi %.1e s %.1e (r>1e-2)'%tuple(o[:,3:6].min(0)),'max S %.1f'%o[:,7].max());b=o[(o[:,3]<=0)|(o[:,4]<=0)|(o[:,5]<=0)];print('bad cells',len(b));print(b[:12])
