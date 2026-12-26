"""cell check in the monomial basis: coefficients of the defect polynomial, Gershgorin with sums of absolute coefficients (floating point rehearsal of the integer check)"""
import os,sys,time,pickle,numpy as np,rx,cz,cc
from rx import CT
def fit2(F,h,d,P,Q):
    """polynomial (deg P,Q) in xi,eta fitted at Chebyshev nodes; F(xi array, eta) -> (nx,...)"""
    x=np.cos(np.pi*(np.arange(P+1)+.5)/(P+1));e=np.cos(np.pi*(np.arange(Q+1)+.5)/(Q+1));V=np.array([F(x,b) for b in e]);Vx=np.linalg.inv(np.vander(x,P+1,increasing=True));Ve=np.linalg.inv(np.vander(e,Q+1,increasing=True));return np.einsum('ab,cd,bd...->ca...',Ve,Vx,V)
def pm(a,b):
    """product of matrix polynomials, trailing matrix axes contracted"""
    P,Q=a.shape[0]+b.shape[0]-1,a.shape[1]+b.shape[1]-1;o=np.zeros((P,Q)+(a.shape[2],b.shape[3]))
    for i in range(b.shape[0]):
        for j in range(b.shape[1]): o[i:i+a.shape[0],j:j+a.shape[1]]+=np.einsum('abik,kj->abij',a,b[i,j])
    return o
def sc(p,a):
    o=np.zeros((p.shape[0]+a.shape[0]-1,p.shape[1]+a.shape[1]-1)+a.shape[2:])
    for i in range(p.shape[0]):
        for j in range(p.shape[1]):
            if p[i,j]: o[i:i+a.shape[0],j:j+a.shape[1]]+=p[i,j]*a
    return o
def addp(*A):
    o=np.zeros((max(a.shape[0] for a in A),max(a.shape[1] for a in A))+A[0].shape[2:])
    for a in A: o[:a.shape[0],:a.shape[1]]+=a
    return o
def cellcheck(T,yc,d,tc,h,L,m,par,C,dims,th=0.,PM=(11,5)):
    """C[i,j] = Sigma polynomial (physical); returns defect polynomial scaled by r*rc in coordinates scaled: w,chi natural, s"""
    nc,ne,ns=dims;n=nc+ne+ns;rc=tc*yc;kw=dict(th=th) if th else {}
    def Fm(x,e): r=yc*(1+d*e)*tc*(1+h*x);M,A,K,B,_,G=cz.build(T,yc*(1+d*e),L,m,r,par,**kw);return M*(r*rc)[:,None,None]
    def Fa(x,e): r=yc*(1+d*e)*tc*(1+h*x);M,A,K,B,_,G=cz.build(T,yc*(1+d*e),L,m,r,par,**kw);A=A.copy();A[:,np.arange(nc+ne),np.arange(nc+ne)]=0;return A*r[:,None,None]
    Mh=fit2(Fm,h,d,*PM);Ah=fit2(Fa,h,d,*PM);S=C*rc;om=np.array([[1,d],[h,h*d]]);K=np.diag(np.r_[np.full(nc,2.),np.ones(ne),np.zeros(ns)]);e_=np.r_[np.ones(nc+ne),np.zeros(ns)]
    dS=S[1:]*np.arange(1,S.shape[0])[:,None,None,None];SA=pm(S,Ah);D=addp(sc(np.array([[1/h],[1.]]),dS),S*(e_[:,None]+e_),Mh,SA,SA.transpose(0,1,3,2),-sc(om,pm(S@K,S)));return D,S
if __name__=='__main__':
    rx.CRU=2;rx.SPH=1;D_=pickle.load(open('datl.pkl','rb'));T=CT(D_);y,L,m,p,q=float(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]),int(sys.argv[5]);d=float(sys.argv[6]) if len(sys.argv)>6 else .05;kw=dict(dw=1e-3,dchi=1e-4,ds=1e-3,dh=2e-5)
    x=np.cos(np.pi*(np.arange(p+1)+.5)/(p+1));xe=np.cos(np.pi*(np.arange(q+1)+.5)/(q+1));ratio=1.22;R=30.;k1=int(np.ceil(np.log(R/y)/np.log(ratio)));k0=int(np.floor(np.log(.01/y)/np.log(ratio)));ed=ratio**np.arange(k0,k1+1.);ed=np.sort(np.r_[ed[(ed<.9)|(ed>1.1)],1.,[f(2.5**-j*.078125) for j in range(5) for f in (lambda u:1-u,lambda u:1+u)]]);cen=(ed[1:]+ed[:-1])/2;hs=(ed[1:]-ed[:-1])/(ed[1:]+ed[:-1]);th=cc.thp(T,y,L,m,None)
    nodes=np.concatenate([np.r_[c*(1+h),c*(1+h*x)] for c,h in zip(cen[::-1],hs[::-1])]+[[ed[0]]]);S=[]
    for e in xe: s,dims=cc.integ(T,y*(1+d*e),L,m,nodes,None,kw,th=th);S.append(s)
    S=np.array(S);nc,ne,ns=dims;Vx=np.linalg.inv(np.vander(x,p+1,increasing=True));Ve=np.linalg.inv(np.vander(xe,q+1,increasing=True));bad=0
    for ci,(c,h) in enumerate(zip(cen[::-1],hs[::-1])):
        Q=S[:,ci*(p+2)+1:(ci+1)*(p+2)];C=np.einsum('ab,cd,bdij->caij',Ve,Vx,Q);D,Sh=cellcheck(T,y,d,c,h,L,m,None,C,dims,th=th if abs(c-1)<cc.TW else 0.)
        n=nc+ne+ns;rc=c*y;ab=np.abs(D).sum((0,1));dg=D[0,0][np.arange(n),np.arange(n)]*2-ab[np.arange(n),np.arange(n)];off=ab.sum(1)-ab[np.arange(n),np.arange(n)];W=np.r_[np.ones(nc+ne),np.full(ns,max(rc,.05)**.5)];off=((ab-np.diag(np.diag(ab)))*W).sum(1)/W
        g=dg-off;res=np.r_[np.full(nc+ne,1.),np.full(ns,rc)]
        if ci%5==0 or g.min()<=0: print('t %.4f r %.3f h %.3f'%(c,rc,h),'margin w %.1e chi %.1e s %.1e'%(g[:nc].min(),g[nc:nc+ne].min() if ne else 0,g[nc+ne:].min() if ns else 0),'max|S| %.0f'%np.abs(Sh).max(),'BAD' if g.min()<=0 else '',flush=True)
        bad+=g.min()<=0
    print('cells',len(cen),'bad',bad)
