import sys;sys.argv=['x','fyo_g0.pkl'];from tm import *
import rx;D=pickle.load(open('datg.pkl','rb'));T_=rx.CT(D);i=14;s=jf.PS[i];y=YS[i];r,w,U,G=s.r,s.w,s.U,s.G;tv=x@s.D4;s.E=0*s.E;M,g=s.T(0,tv,0.);n=s.n;e,v=sl.eigh(M[:2*n,:2*n],subset_by_index=[0,0]);u0,u1=v[:n,0]@U,v[n:,0]@U;d0,d1=v[:n,0]@G,v[n:,0]@G;q=lambda f:(f*w).sum();print('eig',e,'norm',q(u0**2),q(u1**2))
rr=np.minimum(r,59.9);pot=T_.pot(rr)/rr;po=T_.orb(r)
v0=1/np.maximum(r,y);v1=np.minimum(r,y)/np.maximum(r,y)**2;v2=np.minimum(r,y)**2/np.maximum(r,y)**3
tt={}
tt['kin']=.5*(q(d0**2)+q(d1**2+2*u1**2/r**2));tt['pot+tau']=q((pot+tv)*(u0**2+u1**2));tt['V']=-.5*(q(v0*(u0**2+u1**2))+.4*q(v2*u1**2)+2/np.sqrt(3)*q(v1*u0*u1))
I0=lambda f:rx.itp(f)
from fx0 import *
su=[np.interp(RG,r,u) for u in (u0,u1)];s1,s2,p=T_.P;qd=lambda a,b:(a*b*WG).sum()
tt['K']=-sum((2*a+1)*rx.C3f(l,k,a)*qd(pa*su[l],Y(k,pa*su[l])) for l in (0,1) for a,pa in ((0,s1),(0,s2),(1,p)) for k in range(abs(l-a),l+a+1,2))
sg=[q(u0*po[0]),q(u0*po[1]),q(u1*po[2])];gg=[q(u0*T_.gf[0](r)),q(u0*T_.gf[1](r)),q(u1*T_.gf[2](rr))];b0=T_.b[0];tt['rank']=2*sum(a*b for a,b in zip(sg,gg))+sg[0]**2*b0[0,0]+2*b0[0,1]*sg[0]*sg[1]+b0[1,1]*sg[1]**2+T_.b[1][0,0]*sg[2]**2
print(tt,'sum',sum(tt.values()));print('overlaps',sg,gg)
Cv=lambda l,c:(c@s.b.Cl[l]@c);print('FE: C l=0',Cv(0,v[:n,0]),'l=1',Cv(1,v[n:,0]),'tau',q(tv*(u0**2+u1**2)),'V',e[0]-Cv(0,v[:n,0])-Cv(1,v[n:,0])-q(tv*(u0**2+u1**2)))
print('explicit C (kin+pot+K+rank)',tt['kin']+q(pot*(u0**2+u1**2))+tt['K']+tt['rank'],'V',tt['V'])
print('PP1 here',[(P_@s.b.Cl[l]@P_.T).round(5).tolist() for l in (0,1) for P_ in [np.array([s.U@(s.w*np.interp(r,jf.cf.rg,p)) for p in jf.cf.pf[l]])]],D['PP0'],D['PP1'])
# explicit per channel
for l,su_,du,c in ((0,u0,d0,v[:n,0]),(1,u1,d1,v[n:,0])):
    kin=.5*q(du**2+l*(l+1)*su_**2/r**2);pt=q(pot*su_**2);xx=su[l]
    # better interpolation
    from scipy.interpolate import CubicSpline
    _,o=np.unique(r,return_index=True);cs=CubicSpline(np.r_[0,r[o]],np.r_[0,su_[o]]);xx=cs(np.minimum(RG,r.max()))
    KK=[(2*a+1)*rx.C3f(l,k,a)*qd(pa*xx,Y(k,pa*xx)) for a,pa in ((0,s1),(0,s2),(1,p)) for k in range(abs(l-a),l+a+1,2)]
    ix=(0,1) if l==0 else (2,);ss=np.array([qd(xx,T_.P[i]) for i in ix]);hh=np.array([qd(xx,T_.gf[i](RG)) for i in ix]);rk=2*ss@hh+ss@T_.b[l]@ss
    fk=c@jf.kpfe(s.b,l)@c;Kq=np.interp(np.log(r),np.log(KW_),jf.cf.f.wz)
    print(l,'explicit',kin+pt-sum(KK)+rk,'FE',c@s.b.Cl[l]@c,'K',sum(KK),'FE K',fk,'<p|',ss,'<g|',hh)
