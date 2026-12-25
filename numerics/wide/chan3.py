"""new C at optimised parameters: E1 with exact block l<=L and estimated tail"""
import sys
from e1n import *
from scipy.optimize import minimize
fn=sys.argv[1];LM=6
st=pickle.load(open(fn,'rb'));v=st['bv'];w=np.zeros(14);w[:6]=v[:6];w[6]=v[6];w[7]=np.log(2e-4);w[9:14]=v[7:12];th=.05+.25/(1+np.exp(-v[12]));eps=np.exp(v[13])
if len(sys.argv)>2: th=float(sys.argv[2])
base={(1,0):'m0',(0,0):'zero'}
g=NF(LM,(4,)*(LM+1),(.25,40),ext=(.12,60,8));g.fitW();g.mix=base;g.S.prep(getx('F',w));C=[c.copy() for c in g.S.Cm]
ys=np.r_[.03,.08,.14,.22,.32,.45,.62,.85,1.15,1.6,2.2,3.,4.2,6.,8.5,12.,18.,28.];F=g.F;Q=F.Q;no=list(g.no)+[0]*9
F.A.lmax=4;e=E1(g,ys=ys,lm=4);F.A.lmax=LM;s_=.05
b,up=e.solve(C,eps=eps,th=th,tmax=float(sys.argv[3]) if len(sys.argv)>3 else 120);n=len(ys);nu=np.interp(Q.r,ys,b[1][:n]);rh=np.interp(Q.r,ys,b[1][n:]);print('E1 t %.4f up %.4f th %.3f eps %.4f'%(b[0],up,th,eps),b[2].reshape(n,2).round(4).tolist(),flush=True)
pickle.dump(dict(ys=ys,z=b[1],C=C,th=th,eps=eps,low=b[2]),open('chan3.pkl','wb'))
aK=.8*(1-np.exp(-.5*Q.r/.8));KA=Q.K(aK,((1+eps)**2-1)/(8*aK));D=[]
for l in range(LM+1):
    U=Q.U[l];q=slice(no[l],None);M=C[l]-th*KA[l]-(U*(Q.w*rh))@U.T;M[q,q]-=(1+s_)*(U[q]*(Q.w*nu))@U[q].T;D.append(M)
c_=.5*(1+eps)*(1-th)
def Dy(l,y): return D[l]+np.diag((np.arange(len(D[l]))<no[l])*np.interp(y,ys,b[1][:n])+np.interp(y,ys,b[1][n:]))
def low(y,eta,L):
    m=1/(Q.r+y);S=F.A.lmax;F.A.lmax=L;out=[]
    for mq in range(min(L,1)+1):
        V=Vy(F,y,mq);ls=range(mq,L+1);H=sl.block_diag(*[Dy(l,y)+c_*eta*(Q.U[l]*(m*Q.w))@Q.U[l].T for l in ls])-c_*(1+eta)*V;out.append(np.linalg.eigvalsh(H)[0])
    F.A.lmax=S;return min(out)
def high1(y,eta,R1,R2,L):
    gg_=c_*(1+1/eta);r=Q.r;kk=np.geomspace(.02,25,14);ls=list(range(L+1,LM+1));al=np.clip((R2-r)/(R2-R1),0,1);ex=gg_*(1-al)/np.maximum(r-y,1e-9)*(r>R1)+.5*gg_/(R2-R1)*((r>R1)&(r<R2));C2=[Dy(l,y)+(Q.U[l]*((c_/eta/(r+y)-ex)*Q.w))@Q.U[l].T for l in ls];lr=np.log(r);lk=np.log(kk);nn=len(kk);idx=np.clip(np.searchsorted(lk,lr)-1,0,nn-2);t=np.clip((lr-lk[idx])/(lk[idx+1]-lk[idx]),0,1)
    def ev(z,beta):
        a=np.exp((1-t)*z[idx]+t*z[idx+1]);E=[];V=[]
        for j,l in enumerate(ls):
            G=Q.G[l];U=Q.U[l];K=.5*(G*(a*Q.w))@G.T+(U*(Q.w*(l*(l+1)*a/(2*r**2)+al**2*gg_*gg_/(2*a))))@U.T;ee,u=np.linalg.eigh(C2[j]-K);E.append(ee);V.append(u)
        em=min(x[0] for x in E);Z=0;gr=np.zeros(len(r))
        for j,l in enumerate(ls):
            ww=np.exp(-beta*(E[j]-em));k=ww>1e-10;Z+=ww.sum();uu=V[j][:,k].T@Q.U[l];gp=V[j][:,k].T@Q.G[l];gr+=ww[k]@(.5*gp**2+l*(l+1)/(2*r**2)*uu**2-al**2*gg_*gg_*uu**2/(2*a**2))
        gr=-gr*Q.w/Z*a;return -(em-np.log(Z)/beta),-(np.bincount(idx,gr*(1-t),nn)+np.bincount(idx,gr*t,nn)),em
    z=np.log(np.clip(gg_*kk/(L+1.5),.01,.9))
    for bb in (30,100,300): z=minimize(lambda q:ev(q,bb)[:2],z,jac=True,method='L-BFGS-B',bounds=[(-7.,.3)]*nn,options=dict(maxiter=80)).x
    return ev(z,300)[2]
def high(y,eta,L): return max(high1(y,eta,y+d1,y+d1+d2,L) for d1,d2 in ((.3*max(y,.3),1.*max(y,.3)),(.8,1.5),(2.5,3.),(6.,6.)))
for L in (2,3,4):
    for y in ys[:-1]:
        res=[(eta,low(y,eta,L),high(y,eta,L)) for eta in (.02,.05,.12,.3)];bb=max(res,key=lambda q:min(q[1:]));print('L',L,'y',y,'eta %.2f low %.4f high %.4f'%bb,'| low(0) %.4f high(inf) %.4f'%(low(y,1e-6,L),high(y,1e6,L)),flush=True)
