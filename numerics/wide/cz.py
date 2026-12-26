"""provable form of the certificate for one distance: states w_l, exchange fields (chi), accumulators s, (sources later); Riccati equation backward from R.
bounds: exact exchange l<=1 through fields, .9/.5 p^2 (2p), p^2/6 (s) for l>=2; sphere tail; penalty E_l"""
import os,sys,pickle,numpy as np
import rx;from rx import CT,field,ckc
from fx0 import *
EXK=[None]
def orth(T):
    """remove the P components of g_i (they belong to b_ij)"""
    if hasattr(T,'_o'): return
    q=lambda a,b:(a*b*WG).sum();gf0=list(T.gf);T._o=1;new=[None]*3
    for l,ix in ((0,(0,1)),(1,(2,))):
        c=np.array([[q(T.P[j],gf0[i](RG)) for j in ix] for i in ix])          # g_i = gt_i + sum_j c_ij p_j
        T.b[l]=T.b[l]+c+c.T
        for a,i in enumerate(ix): new[i]=(lambda r,i=i,a=a,ix=ix,c=c:gf0[i](r)-sum(c[a,k]*T.orb(r)[j] for k,j in enumerate(ix)))
    T.gf=new
def build(T,y,L,m,r,par=None,dw=0.,dchi=0.,ds=0.,TK=200,th=0.,dh=0.):
    """matrices at radii r: returns M (n,n), A (n,n), kinv (controls), labels"""
    orth(T);r=np.atleast_1d(np.asarray(r,float));ls=list(range(m,L+1));nc=len(ls);p1,p2,p=T.orb(r);W=T.pot(r)/r+T.tau(r,y);aa,al,dal=field(par,r);one=1-al
    lo=np.minimum(r,y);hi=np.maximum(r,y);q=lo/hi;k_=np.arange(TK+1)[:,None];wk=np.exp(k_*np.log(q))/hi;nr=np.array([r*wk[k]-y*((k/(2*k-1)*wk[k-1] if k else 0)+(k+1)/(2*k+3)*wk[k+1]) for k in range(TK)]);res=one/2*wk[:TK]-dal/4*nr
    sq_=res**2/(2*np.arange(TK)[:,None]+1);cum=np.cumsum(sq_,0);tot=cum[-1]+(one/2/hi)**2*q**(2*TK)*np.minimum(1/((2*TK+1)*np.maximum(1-q**2,1e-12)),.5*np.log(1/np.maximum(TK*(1-q),1e-9)+1))
    h=(p1**2+p2**2)/6+p**2/2;Wb=al**2/(8*aa)*(al>0);A0=(L+1)*(L+2)/(2*r*r);a2=np.minimum(np.clip(one/np.sqrt(2*A0),1e-4,None),.99-aa);G=(1-aa-a2)*A0+W-h-Wb-np.minimum(one**2/(2*a2)+one/r,one/(2*np.maximum(np.abs(r-y),1e-12))-a2*A0)-np.abs(dal)/4-dw
    el=np.array([np.sqrt((2*l+1)*np.maximum(tot-cum[L-l],0)) for l in ls]);bl=np.array([.01+.1*l*(l+1)/(2*r*r) for l in ls]);SS=(el/np.sqrt(bl)).sum(0);pen=el*np.sqrt(bl)*SS/G
    if th>0:           # next to r=y: coupling estimated inside the potential (no logarithm)
        x_=1+1/th;a_=np.minimum(1/np.sqrt(2*A0),.99*(1-aa)/x_/np.maximum(one,1e-9));G=A0*(1-aa-x_*one*a_)-x_*one*(1/(2*a_)+1/r)+W-h-Wb-x_*np.abs(dal)/4-dw;pen=0*pen;res=res*(1+th)
    # exchange fields: (l index, k, coupling g(r))
    ex=[]
    for l in ls:
        if l>1: continue
        for f in (p1,p2): ex.append((ls.index(l),l,f/r))
        if l==0: ex.append((ls.index(0),1,np.sqrt(3)*p/r))
        else: ex+=[(ls.index(1),0,p/r),(ls.index(1),2,np.sqrt(2)*p/r)]
    st=[];Bp=[];gf=[g(r) for g in T.gf]
    for l,ix in ((0,(0,1)),(1,(2,))):
        if l not in ls: continue
        c=ls.index(l);n0=len(st);st+=[(c,(p1,p2,p)[i]) for i in ix]+[(c,gf[i]) for i in ix];Bp.append((n0,len(ix),T.b[l]))
    EXK[0]=ex;ne,ns=len(ex),len(st);n=nc+ne+ns;N=len(r);M=np.zeros((N,n,n));A=np.zeros((N,n,n))
    for i,l in enumerate(ls):
        M[:,i,i]=(1-aa)*l*(l+1)/(2*r*r)+W-Wb-pen[i]-dw-dh/r**2-(0 if l<2 else (p1**2+p2**2)/6+p**2*(.9 if l==2 else .5))
        for j,l2 in enumerate(ls): M[:,i,j]-=sum(ckc(l,k,l2,m)*res[k] for k in range(abs(l-l2),l+l2+1,2))
    for e,(c,k,g) in enumerate(ex): M[:,nc+e,nc+e]=k*(k+1)/r**2-dchi/r**2;M[:,c,nc+e]-=g;M[:,nc+e,c]-=g
    for i in range(nc+ne): A[:,i,i]=1/r          # x' = x/r + control, control = r d/dr of the function itself (kinetic weight depends on r)
    for a,(c,f) in enumerate(st): A[:,nc+ne+a,c]=f;M[:,nc+ne+a,nc+ne+a]=-ds*(np.exp(-r)+.1/(1+r)**2)
    kin=np.r_[np.zeros(0)];K=np.zeros((N,n));K[:,:nc]=(2/(1-aa))[:,None];K[:,nc:nc+ne]=1.
    B=np.zeros((n,n))
    for n0,q_,b in Bp:
        o=nc+ne+n0;B[o:o+q_,o:o+q_]=b
        for i in range(q_): B[o+i,o+q_+i]=B[o+q_+i,o+i]=1.
    return M,A,K,B,(nc,ne,ns),G
def ric(T,y,L,m,par=None,R=None,r0=2e-5,nst=3000,**k):
    Rm=R or max(45.,2.2*y+20);h=np.log(Rm/r0)/nst;of=((np.log(Rm)-np.log(y))/h)%1.;tg=np.log(Rm)-h*(np.arange(nst+1)+of-.25);r=np.exp(np.r_[tg,(tg[1:]+tg[:-1])/2]);M,A,K,B,dims,G=build(T,y,L,m,r,par,**k);ok=G.min()>0;X=B.copy();nc_,ne_,ns_=dims;kk=[k for _,k,_ in EXK[0]]
    for i in range(nc_): X[i,i]=.5*(1-field(par,r[:1])[0][0])/r[0]
    for i in range(ne_): X[nc_+i,nc_+i]=(kk[i]+1)/r[0]      # free outgoing field
    if not ok: return False,'gap',G.min()
    f=lambda X,g:-r[g]*(M[g]+X@A[g]+(X@A[g]).T-(X*K[g])@X);h=-h
    for t in range(len(tg)-1):
        g=(t,nst+1+t,t+1);k1=f(X,g[0]);k2=f(X+h/2*k1,g[1]);k3=f(X+h/2*k2,g[1]);k4=f(X+h*k3,g[2]);X=X+h/6*(k1+2*k2+2*k3+k4)
        if not np.isfinite(X).all() or np.abs(X[:dims[0]+dims[1],:dims[0]+dims[1]]).max()*r[t+1]>1e3 or np.linalg.eigvalsh(X[dims[0]:dims[0]+dims[1],dims[0]:dims[0]+dims[1]])[-1]*r[t+1]>4.: return False,r[t+1],0
    return True,X,dims
if __name__=='__main__':
    from fyl import YS;rx.CRU=2;rx.SPH=1;D=pickle.load(open(sys.argv[1],'rb'));T=CT(D)
    L_=lambda y:6 if y<.1 else 8 if y<.6 else 13 if y<5.5 else 14 if y<40 else 8
    def tm(f,lo=-.03,hi=.05,it=8):
        if not f(lo): return -9
        for _ in range(it): t=(lo+hi)/2;lo,hi=(t,hi) if f(t) else (lo,t)
        return lo
    for i in [int(a) for a in sys.argv[2].split(',')]:
        y=YS[i];par=D['FLD'].get(y);L=L_(y);print('y %.3f'%y,'rx %.4f'%tm(lambda t:rx.ric(T,y,L,0,t,par)[0]),'fields %.4f'%tm(lambda t:ric(T,y,L,0,par,dw=t)[0]),'m=1 %.4f'%tm(lambda t:ric(T,y,L,1,par,dw=t)[0]),flush=True)
