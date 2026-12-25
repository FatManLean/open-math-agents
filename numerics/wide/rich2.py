"""general angular order J: F_r = al n_r/4 + sum_{j<=J} de_j P_j,  F_th = al n_th/4 + sum_{1<=j<=J} be_j dP_j/dth"""
import rich
from richfe import *
import scipy.special as sp_
class RJ(RY):
    def __init__(q,s,iy,J=1,TH=None):
        super().__init__(s,iy,(1,1,1));n=len(q.k);r=q.r;q.J=J;H=q.H;y=q.y;dk=np.diff(q.k);ins=(r>q.k[0])&(r<q.k[-1]);ix=np.clip(np.searchsorted(q.k,r)-1,0,n-2);dH=np.zeros((n,len(r)));j_=np.arange(len(r));dH[ix[ins],j_[ins]]=-1/dk[ix[ins]];dH[ix[ins]+1,j_[ins]]=1/dk[ix[ins]]
        th=q.th=np.array([0,.03,.08,.16,.3,.5,.8,1.1,1.4,1.7,2.1,2.6,np.pi]) if TH is None else TH;c,sn=np.cos(th)[:,None],np.sin(th)[:,None];d=np.maximum(np.sqrt((r-y)**2+4*r*y*np.sin(th[:,None]/2)**2),1e-9);q.c,q.sn,q.d=c,sn,d;q.nr=(r-y*c)/d;q.nt=y*sn/d
        q.P=np.array([sp_.eval_legendre(j,c) for j in range(J+1)]);q.dP=np.array([-sn*(np.polyval(np.polyder(sp_.legendre(j)),c) if j else 0*c) for j in range(J+1)])
        # locals: ar,as,al,dal, de_0..J, dde_0..J, be_1..J
        nv=[n,n,n-1]+[n]*(J+1)+[n]*J;o=np.cumsum([0]+nv);q.o=o;q.nz=o[-1];nl=q.nl=4+2*(J+1)+J;D=np.zeros((nl,q.nz,len(r)));D[0,o[0]:o[1]]=H;D[1,o[1]:o[2]]=H;D[2,o[2]:o[3]]=H[q.free];D[3,o[2]:o[3]]=dH[q.free]
        for j in range(J+1): D[4+j,o[3+j]:o[4+j]]=H;D[5+J+j,o[3+j]:o[4+j]]=dH
        for j in range(J): D[6+2*J+j,o[4+J+j]:o[5+J+j]]=H
        q.D=D;q.gD=np.zeros((q.nz,len(r)));q.c0=np.zeros((nl,len(r)));q.c0[2]=H[q.i0];q.c0[3]=dH[q.i0]
    def W(q,z,ep,der=True):
        J=q.J;L=np.einsum('ajr,j->ar',q.D,z)+q.c0;ar,as_,al,dal=L[:4];de=L[4:5+J];dde=L[5+J:6+2*J];be=L[6+2*J:];r=q.r;d,nr,nt=q.d,q.nr,q.nt;P=q.P[:,:,:];dP=q.dP;jj=np.arange(1,J+1)
        Fr=al*nr/4+sum(P[j]*de[j] for j in range(J+1));Ft=al*nt/4+sum(dP[j]*be[j-1] for j in jj)
        f=(1-al)/(2*d)-dal*nr/4-sum(P[j]*(dde[j]+2*de[j]/r) for j in range(J+1))+sum(j*(j+1)*P[j]*be[j-1]/r for j in jj)+2*Fr**2/ar+2*Ft**2/as_
        m=f.max(0);w=np.exp((f-m)/ep);S_=w.sum(0);w/=S_;W=m+ep*np.log(S_)
        if not der: return W,L
        g=np.zeros((q.nl,)+f.shape);g[0]=-2*Fr**2/ar**2;g[1]=-2*Ft**2/as_**2;g[2]=-1/(2*d)+Fr*nr/ar+Ft*nt/as_;g[3]=-nr/4
        for j in range(J+1): g[4+j]=-2*P[j]/r+4*Fr*P[j]/ar;g[5+J+j]=-P[j]
        for j in jj: g[5+2*J+j]=j*(j+1)*P[j]/r+4*Ft*dP[j]/as_
        G=np.einsum('atr,tr->ar',g,w);HH=np.einsum('atr,btr,tr->abr',g,g,w,optimize=True)/ep-np.einsum('ar,br->abr',G,G)/ep
        u=np.zeros_like(g);u[0]=-Fr/ar;u[2]=nr/4
        for j in range(J+1): u[4+j]=P[j]
        HH+=np.einsum('atr,btr,tr->abr',u,u,w*4/ar,optimize=True);u=np.zeros_like(g);u[1]=-Ft/as_;u[2]=nt/4
        for j in jj: u[5+2*J+j]=dP[j]
        HH+=np.einsum('atr,btr,tr->abr',u,u,w*4/as_,optimize=True);return W,L,G,HH
    def z0(q):
        k,y=q.k,q.y;b=np.exp(-(np.log(k/y)/.9)**2);z=np.zeros(q.nz);o=q.o;z[o[0]:o[1]]=np.clip(np.clip(.4*k,.02,.9)*np.clip(b+.05,0,1),.004,.95);z[o[1]:o[2]]=np.clip(.4*k,.02,.9);z[o[2]:o[3]]=b[q.free];return z
