import sys;sys.argv=['x','ws7.pkl'];import os;from tm import *
import rx;D=pickle.load(open('dat7.pkl','rb'));T_=rx.CT(D)
for i in (14,18,6):
    s=jf.PS[i];y=YS[i];r=s.r;tv=x@s.D4
    print('y',y,'pot diff',np.abs((s.UK+s.extra)-T_.pot(np.minimum(r,59.9))/np.minimum(r,59.9))[(r>.01)&(r<59)].max(),'tau diff',np.abs(tv-T_.tau(r,y)).max())
    a=tmax(i,x)[0];E0=s.E.copy();s.E=0*s.E;b=tmax(i,x)[0];s.E=E0;c=rx.tmax(T_,y,s.L,0,D['FLD'].get(y));d=rx.tmax(T_,y,s.L,0,D['FLD'].get(y),tail=0.);print('FE %.4f  FE no tail %.4f   Riccati %.4f  no tail %.4f'%(a,b,c,d),flush=True)
    # tail strength
    from rx import *
    for R in (.5*y,.9*y,.99*y,1.1*y,2*y): j=np.argmin(abs(r-R));print('   r %.3f'%r[j],'E',(s.E[:4,j]).round(5),'gap',s.g0[j].round(4)+s.extra[j].round(4)+tv[j].round(4))
