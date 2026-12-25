from jf import *
# derivative check
s=PS[17];x=X_.copy();z=s.z0();t=-.3
while s.ev(x,t,z,1e-3,False) is None: t*=1.5
print('y',s.y,'t',t);t0=time.time();v0,_,g0,H0,gz,Hz,Ht=s.ev(x,t,z,1e-3);print('time',time.time()-t0);rng=np.random.default_rng(1);nk=s.nk
for nm,sl_ in (('a',slice(0,nk)),('al',slice(nk,2*nk)),('a2',slice(2*nk,None))):
    d=np.zeros(s.nz);d[sl_]=rng.normal(size=nk)*1e-4;f=lambda h:s.ev(x,t,z+h*d,1e-3,False)[0];print(nm,gz@d,(f(1)-f(-1))/2,d@Hz@d,f(1)+f(-1)-2*v0)
d=rng.normal(size=NT)*1e-3;f=lambda h:s.ev(x+h*d,t,z,1e-3,False)[0];print('tau',g0[:-1]@d,(f(1)-f(-1))/2,d@H0[:-1,:-1]@d,f(1)+f(-1)-2*v0);f=lambda h:s.ev(x,t+h*1e-3,z,1e-3,False)[0];print('t',g0[-1]*1e-3,(f(1)-f(-1))/2,H0[-1,-1]*1e-6,f(1)+f(-1)-2*v0)
