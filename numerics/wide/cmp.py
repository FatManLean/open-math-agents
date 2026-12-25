from rnt import *
from fe import FE
import time
st=pickle.load(open('rnt.pkl','rb'));v=st['v'];s=mkrs(v);p=IP(s);X=p.unp(st['x']);f=FE(s.k) if hasattr(s.k,'g') else None
print('t radial',st['t'])
for iy in range(8,36,3):
    y=s.y[iy];f.build(y);tau=np.interp(f.r,s.kn,X@s.Hy[:,iy]);e8=f.low(y,tau,8);r1=f.low(y,tau,1);e0=f.low(y,tau,0);m1=f.low(y,tau,8,m=1)
    print('y %.2f exact lm8 %.4f  lm1 %.4f lm0 %.4f  m=1 %.4f'%(y,e8,r1,e0,m1),flush=True)
