"""cell check with P=r S_ww, Q=S_ws, R=S_ss (no 1/r factors); Gershgorin with sums of absolute coefficients"""
import os,sys,time,pickle,numpy as np,rx,cz,cc
from rx import CT
from ck import fit2,pm,sc,addp
def pmt(a,b): return pm(a,b)
def blocks(T,yy,L,m,r,par,dims,kw):
    nc,ne,ns=dims;n=nc+ne;M,A,K,B,_,G=cz.build(T,yy,L,m,r,par,**kw);return M[:,:n,:n]*(r*r)[:,None,None],A[:,n:,:n]*r[:,None,None],-M[:,n:,n:]*r[:,None,None],K[:,:n]
def check(T,yc,d,tc,h,L,m,par,Pc,Qc,Rc,dims,kw,PM=(8,4)):
    nc,ne,ns=dims;n=nc+ne;g=lambda k:(lambda x,e:blocks(T,yc*(1+d*e),L,m,yc*(1+d*e)*tc*(1+h*x),par,dims,kw)[k])
    M=fit2(g(0),h,d,*PM);kv=np.r_[np.full(nc,2.),np.ones(ne)];rc=tc*yc
    if par is not None: Kp=fit2(lambda x,e:np.einsum('ij,jk->ijk',g(3)(x,e),np.eye(n)),h,d,*PM)
    r_=rc*np.array([[1,d],[h,h*d]]);th=lambda C:addp(C[1:]*np.arange(1,C.shape[0])[:,None,None,None]/h,C[1:]*np.arange(1,C.shape[0])[:,None,None,None]*0,np.concatenate([np.zeros((1,)+C.shape[1:]),C[1:]*np.arange(1,C.shape[0])[:,None,None,None]]))
    PK=pm(Pc,Kp) if par is not None else Pc*kv
    Dww=[th(Pc),Pc,M,-pm(PK,Pc)]
    out={}
    if ns:
        rF=fit2(g(1),h,d,*PM);ds=fit2(g(2),h,d,*PM);QF=sc(r_,pm(Qc,rF));Dww+=[QF,QF.transpose(0,1,3,2)]
        G=addp(th(Qc),Qc,pm(rF.transpose(0,1,3,2),Rc),-pm(PK,Qc));QK=(pm(Kp,Qc) if par is not None else Qc*kv[:,None]);H=addp(th(Rc),-ds,-sc(r_,pm(Qc.transpose(0,1,3,2),QK)));out['G']=G;out['H']=H
    out['D']=addp(*Dww);return out
def margins(o,rc,h,d,dims):
    nc,ne,ns=dims;n=nc+ne;D=o['D'];aD=np.abs(D).sum((0,1));dg=2*D[0,0].diagonal()-aD.diagonal();off=aD-np.diag(aD.diagonal());w=np.ones(n)
    if not ns: return (dg-off.sum(1),None)
    G=np.abs(o['G']).sum((0,1));H=o['H'];aH=np.abs(H).sum((0,1));hd=2*H[0,0].diagonal()-aH.diagonal();oH=aH-np.diag(aH.diagonal());best=None
    for lam in np.geomspace(1e-3,1e3,61):          # s-states weighted by lam
        a=dg-off.sum(1)-G.sum(1)*lam;b=hd-oH.sum(1)-rc*(1+h)*(1+d)*G.sum(0)/lam;q=min(a.min()/2e-5,b.min()/(1e-4*rc))
        if best is None or q>best[0]: best=(q,a,b,lam)
    return best[1:]
def edges(y,ratio,R,rmin,near):
    k1=int(np.ceil(np.log(R/y)/np.log(ratio)));k0=int(np.floor(np.log(rmin/y)/np.log(ratio)));ed=ratio**np.arange(k0,k1+1.)
    return np.sort(np.r_[ed[(ed<.9)|(ed>1.1)],1.,[f(u) for u in near for f in (lambda u:1-u,lambda u:1+u)]])
def sigma(T,y,d,L,m,ed,p,q,kw,par=None):
    x=np.cos(np.pi*(np.arange(p+1)+.5)/(p+1));xe=np.cos(np.pi*(np.arange(q+1)+.5)/(q+1));cen=((ed[1:]+ed[:-1])/2)[::-1];hs=((ed[1:]-ed[:-1])/(ed[1:]+ed[:-1]))[::-1];th=cc.thp(T,y,L,m,par)
    nodes=np.concatenate([np.r_[c*(1+h),c*(1+h*x)] for c,h in zip(cen,hs)]+[[ed[0]]]);S=[]
    for e in xe: s,dims=cc.integ(T,y*(1+d*e),L,m,nodes,par,kw,th=th,sub=12);n=dims[0]+dims[1];s=s.copy();s[:,:n,:n]*=(nodes*y*(1+d*e))[:,None,None];S.append(s)
    S=np.array(S);Vx=np.linalg.inv(np.vander(x,p+1,increasing=True));Ve=np.linalg.inv(np.vander(xe,q+1,increasing=True))
    return cen,hs,th,dims,[np.einsum('ab,cd,bdij->caij',Ve,Vx,S[:,ci*(p+2)+1:(ci+1)*(p+2)]) for ci in range(len(cen))]
def run(T,y,L,m,p,q,d=.05,ratio=1.22,R=30.,rmin=.01,kw=None,par=None,verbose=1,near=[2.5**-j*.078125 for j in range(5)],PM=(8,4)):
    kw=kw or dict(dw=1e-3,dchi=1e-4,ds=1e-3,dh=2e-5);ed=edges(y,ratio,R,rmin,near);cen,hs,th,dims,Cs=sigma(T,y,d,L,m,ed,p,q,kw,par);n=dims[0]+dims[1];bad=0;w=[]
    for c,h,C in zip(cen,hs,Cs):
        k0=dict(kw,dw=0.,dchi=0.,ds=0.,dh=0.);k2=dict(k0,th=th) if abs(c-1)<cc.TW and th else k0;o=check(T,y,d,c,h,L,m,par,C[:,:,:n,:n],C[:,:,:n,n:],C[:,:,n:,n:],dims,k2,PM);r=margins(o,c*y,h,d,dims);a=r[0];b=r[1];mb=b.min()/(c*y) if b is not None else 9.;bad+=(a.min()<=0 or mb<=0);w.append((c,c*y,h,a[:dims[0]].min(),a[dims[0]:].min() if dims[1] else 0,mb))
        if verbose>1 or (verbose and (a.min()<=0 or mb<=0)): print('t %.4f r %.3f h %.4f  w %.1e chi %.1e s/r %.1e'%w[-1],'|P| %.1f |Q| %.1f |R| %.1f'%(np.abs(C[:,:,:n,:n]).max(),np.abs(C[:,:,:n,n:]).max() if dims[2] else 0,np.abs(C[:,:,n:,n:]).max() if dims[2] else 0),flush=True)
    return len(cen),bad,w
if __name__=='__main__':
    rx.CRU=2;rx.SPH=1;D_=pickle.load(open('datl.pkl','rb'));T=CT(D_);y,L,m,p,q=float(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]),int(sys.argv[5]);d=float(sys.argv[6]) if len(sys.argv)>6 else .05;t0=time.time();n,b,w=run(T,y,L,m,p,q,d,verbose=1);print('y',y,'m',m,'deg',p,q,'cells',n,'bad',b,'%.0fs'%(time.time()-t0))
