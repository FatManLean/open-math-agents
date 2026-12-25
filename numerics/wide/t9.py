from jf import *
s=PS[17];q=pickle.load(open('jf_c2.pkl','rb'));x=q['x'];z=q['Z'][17];t=.002;mu=1e-5;rng=np.random.default_rng(1);nk=s.nk;Rs=rng.normal(size=(s.n*s.nc,3))*1e-3;t0=time.time();v0,c0,g0,H0,gz,Hz,Ht=s.ev(x,t,z,mu,True,Rs);print('time',time.time()-t0,'cost',c0,v0)
for nm,sl_ in (('a',slice(0,nk)),('al',slice(nk,2*nk)),('a2',slice(2*nk,None))):
    d=np.zeros(s.nz);d[sl_]=rng.normal(size=nk)*1e-5;f=lambda h:s.ev(x,t,z+h*d,mu,False,Rs)[0];print(nm,gz@d,(f(1)-f(-1))/2,d@Hz@d,f(1)+f(-1)-2*v0)
d=rng.normal(size=NT)*1e-4;f=lambda h:s.ev(x+h*d,t,z,mu,False,Rs)[0];print('tau',g0[:-1]@d,(f(1)-f(-1))/2,d@H0[:-1,:-1]@d,f(1)+f(-1)-2*v0);f=lambda h:s.ev(x,t+h*1e-4,z,mu,False,Rs)[0];print('t',g0[-1]*1e-4,(f(1)-f(-1))/2,H0[-1,-1]*1e-8,f(1)+f(-1)-2*v0)
