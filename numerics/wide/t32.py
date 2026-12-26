import sys;sys.argv=['x','ws7.pkl'];from tm import *
import rx;D=pickle.load(open('dat7.pkl','rb'));T_=rx.CT(D);i=14;s=jf.PS[i];y=YS[i];r=s.r;tv=x@s.D4
print('ckc diff',max(abs(rx.ckc(l,k,l2,0)-jf.ckc(l,k,l2,0)) for l in range(5) for l2 in range(5) for k in range(abs(l-l2),l+l2+1,2)))
s.E=0*s.E;M,g=s.T(0,tv,0.);n=s.n
for L in (0,1,2,3,4,6,9,13): e=sl.eigh(M[:(L+1)*n,:(L+1)*n],eigvals_only=True,subset_by_index=[0,0])[0];print(L,'FE %.5f'%e,'Riccati %.5f'%rx.tmax(T_,y,L,0,None,lo=e-.1,hi=e+.1,it=12,tail=0.),flush=True)
