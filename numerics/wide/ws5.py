import sys;sys.argv=['x','ws2.pkl'];from tm import *
i=10;s=jf.PS[i];tv=x@s.D4;t=-.3
def show(tag):
    M,g=s.T(0,tv,0. if s.g0.min()>0 else -.3);e,u=sl.eigh(M,subset_by_index=[0,1]);v=u[:,0].reshape(-1,s.n);p=(v**2).sum(1);d=((v[0]@s.U)**2*s.w);print(tag,'eig',e.round(4),'channel weights',p[:5].round(3),'rms r (l=0)',np.sqrt((d*s.r**2).sum()/d.sum()).round(2))
show('full');E0=s.E.copy();s.E=0*s.E;show('no tail');s.E=E0
for l in s.sch: s.b.Cl[l]=s.b.Cl[l]+(s.U*(s.sch[l]*s.w))@s.U.T
show('no K for l>=3')
P={l:np.array([s.U@(s.w*np.interp(s.r,jf.cf.rg,p)) for p in jf.cf.pf[l]]) for l in (0,1)}
C0=s.b.Cl[0];print('C on P',(P[0]@C0@P[0].T).round(4),(P[1]@s.b.Cl[1]@P[1].T).round(4))
for l in range(4): print(l,np.linalg.eigvalsh(s.b.Cl[l]+(s.U*(tv*s.w))@s.U.T)[:4].round(4))
