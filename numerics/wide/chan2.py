"""|y|<2.2: exact block l<=L (all m), tail l>L by SOS with factor (1+1/eta), coupling c(V-m)(eta f_low^2+f_tail^2/eta)"""
import sys
L=int(sys.argv[1]);LM=int(sys.argv[2]);sys.argv=['x','e1f_44.pkl','[]','1']
src=open('lcls3.py').read().replace("lm=4;","lm=%d;"%LM).replace("eval(ar_['nB'])","eval(ar_['nB'])+(0,)*4").replace("nPQ=[(l,i,j) for l in range(2) for i in range(no[l]) for j in range(no[l],C[l].shape[0])]","nPQ=[]")
exec(compile(src,'z','exec'),globals())
from kaopt import *
c_=.5*(1+eps)*(1-th)
def Dy(l,y): return D[l]+np.diag((np.arange(len(D[l]))<np_[l])*np.interp(y,kr,zz[:nr])+np.interp(y,kr,zz[nr:2*nr]))
def low(y,eta):
    r=Q.r;m=1/(r+y);mm=[(Q.U[l]*(m*Q.w))@Q.U[l].T for l in range(L+1)];out=[]
    S=F.A.lmax;F.A.lmax=L
    for mq in range(L+1):
        V=Vy(F,y,mq);ls=range(mq,L+1);H=sl.block_diag(*[Dy(l,y)+c_*eta*mm[l] for l in ls])-c_*(1+eta)*V;out.append(np.linalg.eigvalsh(H)[0])
    F.A.lmax=S;return min(out),out
def high1(y,eta,R1,R2):
    g=c_*(1+1/eta);r=Q.r;kk=np.geomspace(.02,25,14);ls=list(range(L+1,lm+1));al=np.clip((R2-r)/(R2-R1),0,1);ex=g*(1-al)/np.maximum(r-y,1e-9)*(r>R1)+.5*g/(R2-R1)*((r>R1)&(r<R2));C2=[Dy(l,y)+(Q.U[l]*((c_/eta/(r+y)-ex)*Q.w))@Q.U[l].T for l in ls];lr=np.log(r);lk=np.log(kk);n=len(kk);idx=np.clip(np.searchsorted(lk,lr)-1,0,n-2);t=np.clip((lr-lk[idx])/(lk[idx+1]-lk[idx]),0,1)
    def ev(z,beta):
        a=np.exp((1-t)*z[idx]+t*z[idx+1]);E=[];V=[]
        for j,l in enumerate(ls):
            G=Q.G[l];U=Q.U[l];K=.5*(G*(a*Q.w))@G.T+(U*(Q.w*(l*(l+1)*a/(2*r**2)+al**2*g*g/(2*a))))@U.T;e,u=np.linalg.eigh(C2[j]-K);E.append(e);V.append(u)
        em=min(e[0] for e in E);Z=0;gr=np.zeros(len(r))
        for j,l in enumerate(ls):
            w=np.exp(-beta*(E[j]-em));k=w>1e-10;Z+=w.sum();uu=V[j][:,k].T@Q.U[l];gg=V[j][:,k].T@Q.G[l];gr+=w[k]@(.5*gg**2+l*(l+1)/(2*r**2)*uu**2-al**2*g*g*uu**2/(2*a**2))
        gr=-gr*Q.w/Z*a;return -(em-np.log(Z)/beta),-(np.bincount(idx,gr*(1-t),n)+np.bincount(idx,gr*t,n)),em
    z=np.log(np.clip(g*kk/(L+1.5),.01,.9))
    for b in (30,100,300): z=minimize(lambda q:ev(q,b)[:2],z,jac=True,method='L-BFGS-B',bounds=[(-7.,.3)]*n,options=dict(maxiter=120)).x
    return ev(z,300)[2]
def high(y,eta): return max(high1(y,eta,y+d1,y+d1+d2) for d1,d2 in ((.3,1.),(.8,1.5),(1.5,2.5),(3.,3.)))
print('L',L,'lm',lm,'C low per l',[round(float(np.linalg.eigvalsh(C[l][no[l]:,no[l]:])[0]),3) for l in range(lm+1)])
for y in (.1,.33,.75,1.1,1.6,2.2):
    res=[(eta,low(y,eta)[0],high(y,eta)) for eta in (.05,.15,.4)];b=max(res,key=lambda q:min(q[1:]));print('y',y,'best eta %.2f low %.4f high %.4f'%b,'| low(0) %.4f high(inf) %.4f'%(low(y,1e-6)[0],high(y,1e6)),flush=True)
