from ex import *
E=fromsol('ws2s.pkl')
import fy;from fy import jf,WW
s=jf.PS[17];r=s.r;f=(-Z9/RG+E.J-E.U-E.Ve)
F=itp(f)(np.minimum(r,59.9))
for R in (.03,.1,.3,.6,1,1.5,2,3,4,6,8,12,20,40): j=np.argmin(abs(r-R));print('%.3f'%r[j],'UK %.5f'%(s.UK+s.extra)[j],'expl %.5f'%F[j],'diff %.5f'%((s.UK+s.extra)[j]-F[j]),'WZ %.4f'%np.interp(np.log(r[j]),np.log(fy.KW_),jf.cf.f.wz),'Ve %.5f'%itp(E.Ve)(r)[j],'J %.5f U %.5f'%(itp(E.J)(r)[j],itp(E.U)(r)[j]))
print(WW.v)
