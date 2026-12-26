import sys;sys.argv=['x','ws7.pkl'];from tm import *
import rx;D=pickle.load(open('dat7.pkl','rb'));T_=rx.CT(D);i=14;s=jf.PS[i];y=YS[i];r=s.r;tv=x@s.D4;d=(s.UK+s.extra)-T_.pot(np.minimum(r,59.9))/np.minimum(r,59.9)
for R in (.003,.01,.03,.1,.3,1,3,10,30,55): j=np.argmin(abs(r-R));print(r[j].round(4),d[j].round(5),end='; ')
print()
for l in range(5):
    H=s.b.Cl[l]+(s.U*(tv*s.w))@s.U.T;e=np.linalg.eigvalsh(H)[0];print(l,'FE %.5f'%e,'Riccati %.5f'%rx.tmax(T_,y,l,0,None,lo=e-.1,hi=e+.1,it=12,vs=0.,tail=0.,ls_=[l]),flush=True)
for l in (0,1): P=np.array([s.U@(s.w*np.interp(r,jf.cf.rg,p)) for p in jf.cf.pf[l]]);print('PP',l,(P@s.b.Cl[l]@P.T).round(5).tolist(),D['PP%d'%l].round(5).tolist())
