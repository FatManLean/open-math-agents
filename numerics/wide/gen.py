"""generator: backward Riccati integration using the cell models themselves (minus reserve), then polynomial fit and Gershgorin check"""
import sys,time,pickle,numpy as np,rx,mdl
def _mul(a,b):
    J=a.shape[1]+b.shape[1]-1;x=np.zeros((a.shape[0],J));x[:,:a.shape[1]]=a;y=np.zeros((b.shape[0],J));y[:,:b.shape[1]]=b;return np.convolve(x.ravel(),y.ravel())[:(a.shape[0]+b.shape[0]-1)*J].reshape(-1,J)
mdl.mul=_mul
import cm;cm.mul=_mul
from cm import *
def pmat(a,b):
    """product of matrix polynomials via Kronecker + batched matmul"""
    P,Q=a.shape[0]+b.shape[0]-1,a.shape[1]+b.shape[1]-1;o=np.zeros((P,Q,a.shape[2],b.shape[3]))
    for i in range(a.shape[0]):
        for j in range(a.shape[1]):
            if a[i,j].any(): o[i:i+b.shape[0],j:j+b.shape[1]]+=a[i,j]@b
    return o
def theta(C,h):
    d=C[1:]*np.arange(1,C.shape[0])[:,None,None,None];o=np.zeros_like(C);o[:-1]+=d/h;o[1:]+=d;return o
def defect(P,Q,R,M,rF,kv,r_,h):
    PK=P*kv;D=[theta(P,h),P,M,-pmat(PK,P)];G=H=None
    if Q.shape[3]:
        QF=pmat(np.einsum('abij->abij',Q),rF);QF=addp(*[r_[i,j]*np.pad(QF,((i,0),(j,0),(0,0),(0,0))) for i in range(2) for j in range(2)]);D+=[QF,QF.transpose(0,1,3,2)]
        G=addp(theta(Q,h),Q,pmat(rF.transpose(0,1,3,2),R),-pmat(PK,Q));X=pmat(Q.transpose(0,1,3,2),Q*kv[:,None]);H=addp(theta(R,h),*[-r_[i,j]*np.pad(X,((i,0),(j,0),(0,0),(0,0))) for i in range(2) for j in range(2)])
    return addp(*D),G,H
def tcells(y,R,rmin,q0=1.22,near=(.15,.08,.04,.02,.01,.005,.002)):
    e=[1.]+[1+s*u for u in near for s in (1,-1)];u=1+near[0]
    while u*y<R: u*=q0;e.append(u)
    u=1-near[0]
    while u*y>rmin: u/=q0;e.append(u)
    return np.sort(np.array(e))[::-1]
def dimsof(L,m): nc=L-m+1;return (nc,6 if m==0 else 4 if m==1 else 0,6 if m==0 else 2 if m==1 else 0)
def run(F,yc,L,m,p=8,q=4,d=.05,R=None,rmin=.01,res=dict(dw=1e-3,dh=2e-5,dchi=1e-4,ds=1e-3),near=(.15,.08,.04,.02,.01,.005,.002),q0=1.22,sub=2,verb=1,TH=None):
    N_=(L+1)*(L+2);x_=N_/2/((N_**.5+1)*yc*(1+d)*(1+near[-1]))*.93;TH=TH or 1/(x_-1)
    R=R or max(30.,2.2*yc+12);ed=tcells(yc,R,rmin,q0,near);ls=list(range(m,L+1));dims=dimsof(L,m);nc,ne,ns=dims;n=nc+ne;N=n+ns;x=np.cos(np.pi*(np.arange(p+1)+.5)/(p+1));xe=np.cos(np.pi*(np.arange(q+1)+.5)/(q+1));Vx=np.linalg.inv(np.vander(x,p+1,increasing=True));Ve=np.linalg.inv(np.vander(xe,q+1,increasing=True))
    # start values
    kk=[1,0,2][:0];X=[];
    kf=([0,0,1] if m==0 else [])+([1,1,0,2] if m<=1 else [])
    if m==0: kf=[0,0,1,1,1,0,2]
    ne=len(kf);dims=(nc,ne,ns);n=nc+ne;N=n+ns;kv=np.r_[np.full(nc,2.),np.ones(ne)]
    S=np.zeros((q+1,N,N))
    for a in range(nc): S[:,a,a]=.4*yc*ed[0]
    for a in range(ne): S[:,nc+a,nc+a]=kf[a]+1
    o=n
    for l in ((0,1) if m==0 else (1,) if m==1 else ()):
        b=F.b[l];k=len(b);S[:,o:o+k,o:o+k]=b
        for i in range(k): S[:,o+i,o+k+i]=S[:,o+k+i,o+i]=1.
        o+=2*k
    out=[];bad=0;s4=1/6
    for hi,lo in zip(ed[:-1],ed[1:]):
        tc=(hi+lo)/2;h=(hi-lo)/(hi+lo);th=TH if abs(tc-1)<near[-1] else 0.;cmx=cellmats(F,yc,d,tc,h,L,m,th=th)
        if cmx is None: print('gap fails t %.3f r %.3f'%(tc,tc*yc));return None
        M,eM,rF,eF=full(F,None,cmx,dims,ls,m);rc=tc*yc;r_=cmx[0].r;Mr=M.copy();r2=cmx[0].r2;Mr[:3,:3]-=res['dw']*np.einsum('ij,kl->ijkl',np.pad(r2,((0,3-r2.shape[0]),(0,3-r2.shape[1]))),np.diag(np.r_[np.ones(nc),np.zeros(ne)]));Mr[0,0]-=np.diag(np.r_[np.full(nc,res['dh']),np.full(ne,res['dchi'])])+np.diag(eM.sum(1))
        dsv=res['ds']/(1+rc)**1.5
        # nodes in xi, descending from +1
        nod=np.r_[1.,np.sort(x)[::-1],-1.];g=np.concatenate([np.linspace(a,b,2*sub+1)[(0 if i==0 else 1):] for i,(a,b) in enumerate(zip(nod[:-1],nod[1:]))]);px=np.vander(g,M.shape[0],increasing=True);pe=np.vander(xe,M.shape[1],increasing=True);Mg=np.einsum('ga,abij->gbij',px,Mr);Fg=np.einsum('ga,abij->gbij',px,rF);Mg=np.einsum('eb,gbij->egij',pe,Mg);Fg=np.einsum('eb,gbij->egij',pe,Fg);rg=yc*(1+d*xe)[:,None]*tc*(1+h*g)
        def f(S,k):
            P,Q,Rr=S[:,:n,:n],S[:,:n,n:],S[:,n:,n:];r=rg[:,k][:,None,None];PK=P*kv;A=-P-Mg[:,k]+PK@P;o=np.zeros_like(S)
            if ns: Fk=Fg[:,k];QF=Q@Fk;A=A-r*(QF+QF.transpose(0,2,1));B=-Q-Fk.transpose(0,2,1)@Rr+PK@Q;C=r*(dsv*np.eye(ns)+Q.transpose(0,2,1)@(Q*kv[:,None]));o[:,:n,n:]=B;o[:,n:,:n]=B.transpose(0,2,1);o[:,n:,n:]=C
            o[:,:n,:n]=A;return o*(h/(1+h*g[k]))
        keep={};S0=S.copy()
        for k in range(0,len(g)-2,2):
            dx=g[k+2]-g[k];k1=f(S,k);k2=f(S+dx/2*k1,k+1);k3=f(S+dx/2*k2,k+1);k4=f(S+dx*k3,k+2);S=S+dx/6*(k1+2*k2+2*k3+k4)
            if (k+2)%(2*sub)==0: keep[(k+2)//(2*sub)]=S
        if not np.isfinite(S).all() or np.abs(S[:,:n,:n]).max()>1e3: print('blow-up t %.3f r %.3f'%(tc,rc));return None
        vals=np.array([keep[i+1] for i in range(p+1)]);xs=np.sort(x)[::-1];Vi=np.linalg.inv(np.vander(xs,p+1,increasing=True));C=np.einsum('ab,cd,bdij->acij',Vi,Ve,vals);C=(C+C.transpose(0,1,3,2))/2
        D,G,H=defect(C[:,:,:n,:n],C[:,:,:n,n:],C[:,:,n:,n:],M,rF,kv,r_,h);w=margins(dict(D=D,G=G,H=H),rc,h,d,dims);a=w[0]-eM.sum(1);b=w[1];mb=b.min()/rc if b is not None else 9.;ok=a.min()>0 and mb>0;bad+=not ok;out.append((tc,rc,h,a[:nc].min(),a[nc:].min() if ne else 0,mb,np.abs(C[:,:,:n,:n]).max(),np.abs(C[:,:,:n,n:]).max() if ns else 0,np.abs(C[:,:,n:,n:]).max() if ns else 0,eM.sum(1).max(),ok))
        if verb>1 or (verb and not ok): print('t %.4f r %.3f h %.4f w %.1e chi %.1e s/r %.1e |P| %.1f |Q| %.1f |R| %.1f errM %.1e %s'%out[-1],flush=True)
    return out,bad
if __name__=='__main__':
    D=pickle.load(open('datm.pkl','rb'));F=Funs(D);y,L,m,p,q=float(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]),int(sys.argv[5]);k={a.split('=')[0]:(int if a.split('=')[0] in ('sub','verb') else float)(a.split('=')[1]) for a in sys.argv[6:]};res=dict(dw=1e-3,dh=2e-5,dchi=1e-4,ds=1e-3);res.update({a:b for a,b in k.items() if a in res});kw={a:b for a,b in k.items() if a not in res};t0=time.time();o=run(F,y,L,m,p,q,res=res,**kw)
    if o: print('y',y,'L',L,'m',m,'cells',len(o[0]),'bad',o[1],'%.0fs'%(time.time()-t0))
