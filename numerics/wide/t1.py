from rnt import *
st=pickle.load(open('rnt.pkl','rb'));v=st['v'];s=mkrs(v);p=IP(s);x,t,Z=st['x'],st['t']-.003,st['Z'];mu=1e-6
v0,g0,H0,blk=p.ev(x,t,Z,mu);rng=np.random.default_rng(0)
# fd per y block
for iy in (3,14,22,30):
    gz,Hz,Hc=blk[iy];m=s.nk[iy]
    for nm,sl_ in (('a',slice(0,m)),('b',slice(m,2*m)),('s',slice(2*m,None))):
        d=np.zeros(len(gz));d[sl_]=rng.normal(size=len(d[sl_]))*np.minimum(np.abs(Z[iy][sl_]),1)*1e-4
        f=lambda h:p.ev(x,t,[z+(h*d if i==iy else 0) for i,z in enumerate(Z)],mu,False)[0]
        print(iy,nm,'g',gz@d,(f(1)-f(-1))/2,'H',d@Hz@d,f(1)+f(-1)-2*v0)
d=rng.normal(size=len(x))*1e-5;f=lambda h:p.ev(x+h*d,t,Z,mu,False)[0];print('tau',g0[:-1]@d,(f(1)-f(-1))/2,d@H0[:-1,:-1]@d,f(1)+f(-1)-2*v0)
f=lambda h:p.ev(x,t+h*1e-5,Z,mu,False)[0];print('t',g0[-1]*1e-5,(f(1)-f(-1))/2,H0[-1,-1]*1e-10,f(1)+f(-1)-2*v0)
for it in range(12):
    v,g0,H0,blk=p.ev(x,t,Z,mu);d,dz,dec=p.step(g0,H0,blk);h=1.
    # residual of newton system
    rt=-H0@d-sum(Hc.T@q for (_,_,Hc),q in zip(blk,dz))-g0;rz=max(np.abs(-Hz@q-Hc@d-gz).max()/np.abs(gz).max() for (gz,Hz,Hc),q in zip(blk,dz))
    while h>1e-10:
        xn,tn,Zn=x+h*d[:-1],t+h*d[-1],[z+h*q for z,q in zip(Z,dz)];vn=p.ev(xn,tn,Zn,mu,False)[0]
        if vn>=v+.1*h*dec: break
        h*=.5
    x,t,Z=xn,tn,Zn;print(it,'dec/mu %.3g h %.3g t %.5f'%(dec/mu,h,t),'res',np.abs(rt).max(),rz,flush=True)
