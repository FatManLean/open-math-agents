"""explicit class bound: for each cell [y1,y2]: t0 (l=0,1 coupled, m=0 / m=1) and t2 (l>=2, exact quadratic-form inequality with the SOS operator)"""
from lcls3 import *
from kaopt import *
c_=.5*(1+eps)*(1-th)
def avg(r,y):
    lo=np.minimum(r,y);hi=np.maximum(r,y);k0=1/hi;k1=lo/hi**2;k2=lo**2/hi**3;return k0,k1,k2
def low(y1,y2,eta):
    """lowest eigenvalue of the l<=1 block for all y in the cell (samples)"""
    out=[]
    for y in np.linspace(y1,y2,3):
        r=Q.r;k0,k1,k2=avg(r,y);m=1/(r+y);DD=[D[l]+np.diag((np.arange(len(D[l]))<np_[l])*np.interp(y,kr,zz[:nr])+np.interp(y,kr,zz[nr:2*nr])) for l in range(lm+1)]
        f=lambda a,b,v:(Q.U[a]*(v*Q.w))@Q.U[b].T
        v00=c_*(k0+eta*(k0-m));v11=c_*((1+eta)*(k0+.4*k2)-eta*m);v01=c_*(1+eta)*k1/np.sqrt(3);w11=c_*((1+eta)*(k0-.2*k2)-eta*m)
        H=np.block([[DD[0]-f(0,0,v00),-f(0,1,v01)],[-f(1,0,v01),DD[1]-f(1,1,v11)]]);out.append(min(np.linalg.eigvalsh(H)[0],np.linalg.eigvalsh(DD[1]-f(1,1,w11))[0]))
    return min(out)
def high(y1,y2,eta):
    """l>=2: D_l - K >= t with K = 1/2 p a p + b, b = [c(1+1/eta)]^2/(2a) - (c/eta)/(r+y2)   (SOS, uniform in y)"""
    g=c_*(1+1/eta);r=Q.r;ylist=np.linspace(y1,y2,3);sh=min(np.interp(y,kr,zz[nr:2*nr]) for y in ylist);kk=np.geomspace(.02,25,14);C2=[D[l]+sh*np.eye(len(D[l]))+(Q.U[l]*(c_/eta/(r+y2)*Q.w))@Q.U[l].T for l in range(2,lm+1)]
    # maximise over a(r):  C2 - 1/2 p a p - g^2/(2a)
    lr=np.log(r);lk=np.log(kk);n=len(kk);idx=np.clip(np.searchsorted(lk,lr)-1,0,n-2);t=np.clip((lr-lk[idx])/(lk[idx+1]-lk[idx]),0,1);ys0=np.log(np.clip(2*g*.4*kk,.01,.9))
    def ev(z,beta):
        a=np.exp((1-t)*z[idx]+t*z[idx+1]);E=[];V=[]
        for j,l in enumerate(range(2,lm+1)):
            G=Q.G[l];U=Q.U[l];K=.5*(G*(a*Q.w))@G.T+(U*(Q.w*(l*(l+1)*a/(2*r**2)+g*g/(2*a))))@U.T;e,u=np.linalg.eigh(C2[j]-K);E.append(e);V.append(u)
        em=min(e[0] for e in E);Z=0;gr=np.zeros(len(r))
        for j,l in enumerate(range(2,lm+1)):
            w=np.exp(-beta*(E[j]-em));k=w>1e-10;Z+=w.sum();uu=V[j][:,k].T@Q.U[l];gg=V[j][:,k].T@Q.G[l];gr+=w[k]@(.5*gg**2+l*(l+1)/(2*r**2)*uu**2-g*g*uu**2/(2*a**2))
        gr=-gr*Q.w/Z*a;return -(em-np.log(Z)/beta),-(np.bincount(idx,gr*(1-t),n)+np.bincount(idx,gr*t,n)),em
    z=ys0
    for b in (30,100,300,1000): z=minimize(lambda q:ev(q,b)[:2],z,jac=True,method='L-BFGS-B',bounds=[(-7.,.3)]*len(z),options=dict(maxiter=300)).x
    return ev(z,1000)[2]
if __name__=='__main__':
    for c in ((.05,.05),(.1,.1),(.2,.2),(.33,.33),(.5,.5),(.75,.75),(1.1,1.1),(1.6,1.6),(2.3,2.3),(3.3,3.3),(5.,5.),(8.,8.),(14.,14.)):
        res=[(eta,low(*c,eta),high(*c,eta)) for eta in (.1,.2,.4,.7,1.,1.5,2.5)];b=max(res,key=lambda q:min(q[1:]));print('y',c,'best eta %.2f low %.4f high %.4f'%b,'| low(eta->0) %.4f'%low(*c,1e-6),flush=True)
