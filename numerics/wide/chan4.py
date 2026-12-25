"""tests at the optimised parameters: (i) local K for all l at given y ; (ii) exact block l<=L with coupling matrix T (tail l>L paid by kappa/r^2)"""
import sys
sys.argv=['x','optnf_b1.pkl']
src=open('chan3.py').read();a,b_=src.split("s_=.05\n",1);b1,b2=b_.split("\n",2)[0],b_.split("\n",2)[2]
exec(compile(a+"s_=.05\n",'a','exec'),globals())
d=pickle.load(open('chan3.pkl','rb'));b=[0,d['z']];n=len(ys);nu=np.interp(Q.r,ys,b[1][:n]);rh=np.interp(Q.r,ys,b[1][n:])
exec(compile(b2.split("for L in (2,3,4):")[0],'b','exec'),globals())
from numpy.polynomial.legendre import leggauss,legval
def ylm(LX,m,t):
    from scipy.special import lpmv,gammaln
    return np.array([np.sqrt((2*l+1)/2*np.exp(gammaln(l-m+1)-gammaln(l+m+1)))*lpmv(m,l,t) for l in range(m,LX+1)])
tt,wt=leggauss(120)
def Tmat(y,m,L,LX=60):
    """sum_{l'>L} V_{il'} V_{l'j}  at each r, i,j in m..L"""
    r=Q.r;rl=np.minimum(r,y);rg=np.maximum(r,y);Y=ylm(LX,m,tt);nl=L-m+1;V=np.zeros((nl,LX-L,len(r)))
    for k in range(0,LX+L+1):
        Pk=legval(tt,np.eye(LX+L+1)[k]);A3=(Y[:nl]*Pk*wt)@Y[nl:].T
        if np.abs(A3).max()<1e-12: continue
        V+=A3[:,:,None]*(rl**k/rg**(k+1))[None,None]
    return np.einsum('ikr,jkr->ijr',V,V)
def lowT(y,L,kap):
    S=F.A.lmax;F.A.lmax=L;out=[]
    for mq in range(min(L,1)+1):
        V=Vy(F,y,mq);ls=list(range(mq,L+1));H=sl.block_diag(*[Dy(l,y) for l in ls])-c_*V;T=Tmat(y,mq,L);off=np.cumsum([0]+[len(D[l]) for l in ls])
        for i,l in enumerate(ls):
            for j,l2 in enumerate(ls): H[off[i]:off[i+1],off[j]:off[j+1]]-=(Q.U[l]*(c_**2*Q.r**2/kap*T[i,j]*Q.w))@Q.U[l2].T
        out.append(np.linalg.eigvalsh(H)[0])
    F.A.lmax=S;return min(out)
def highK(y,L,kap):
    global D
    D0=D;D=[M-(Q.U[l]*(kap/Q.r**2*Q.w))@Q.U[l].T if l>L else M for l,M in enumerate(D0)]
    try: return high(y,1e6,L)
    finally: D=D0
if __name__=='__main__':
    for y in (.8,1.15,1.6,2.2,3.,4.2,6.,8.5,12.,18.,28.): print('local K all l: y',y,'t %.4f'%high(y,1e6,-1),flush=True)
    for L in (1,2,3,4):
        for y in (.03,.14,.32,.62,1.15,2.2,4.2,8.5):
            res=[(k,lowT(y,L,k),highK(y,L,k)) for k in np.array([.4,.6,.8])*(L+1)*(L+2)/2];bb=max(res,key=lambda q:min(q[1:]));print('L',L,'y',y,'kap %.1f low %.4f high %.4f'%bb,'low without coupling %.4f'%low(y,1e-9,L),flush=True)
