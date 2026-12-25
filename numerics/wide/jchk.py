"""second check of jf_*.pkl: (1) the exact coupled operator (channels to l=9, different elements) must be >= t ; (2) m=1,2 sectors with the same fields"""
from jf import *
q=pickle.load(open(sys.argv[1],'rb'));x=q['x'];X=np.zeros((N,N));X[I_,J_]=x;X[J_,I_]=-x;print('t',q['t'])
def lowm(b,y,tv,LL,m):
    U=b.FU;r,w=b.Q.r,b.Q.w;n=len(U);lo=np.minimum(r,y);hi=np.maximum(r,y);X_=(U*(tv*w))@U.T;pw=[(U*(lo**q/hi**(q+1)*w))@U.T for q in range(2*LL+1)];ls=range(m,LL+1);H=np.zeros((n*len(ls),)*2)
    for i,l in enumerate(ls):
        H[i*n:(i+1)*n,i*n:(i+1)*n]+=(b.Cl[l] if l<6 else b.Cl[5]+(U*((l*(l+1)-30)/(2*r*r)*w))@U.T)+X_
        for j,l2 in enumerate(ls):
            for k_ in range(abs(l-l2),l+l2+1,2): H[i*n:(i+1)*n,j*n:(j+1)*n]-=.5*ckc(l,k_,l2,m)*pw[k_]
    return sl.eigh(H,eigvals_only=True,subset_by_index=[0,0])[0]
for i,y in enumerate(YS):
    s=PS[i]
    if i%2: continue
    b=withKP(cf.basis(y,n=5,split=1));tv=np.interp(b.Q.r,kn,X@s.hy);print('y %.3f'%y,'scheme >= %.4f'%q['t'],'exact m=0 (l<=7,n=5) %.4f'%lowm(b,y,tv,7,0),'m=1 %.4f'%lowm(b,y,tv,5,1),'m=2 %.4f'%lowm(b,y,tv,5,2),flush=True)
