"""independent check of the tail estimate: same C and multiplier, lm=8 exact channels, no tail term"""
import ns4,sys,kq
from ns4 import *
st=pickle.load(open('tl_6_keep.pkl','rb'));v,T,t0=st['v'],st['T'],st['t0'];out={}
import nf
kq.LMX[0]=int(sys.argv[1]);s,d=mk(v,t0);nf.NF.WZ=s.g.wz.copy()
for lm,tail in ((6,True),(int(sys.argv[1]),False)):
    kq.LMX[0]=lm;ns4.TAIL=tail;s,d=mk(v,t0);e=[min(np.linalg.eigvalsh(d.T(T,iy,m))[0] for m in range(2)) for iy in range(d.ny)];q,o,_=d.solve(T,(v[16],v[17]),t0,.002,False);out[lm]=(np.array(e),q);print('lm',lm,'tail term',tail,'value %.4f'%q,o.get('raw'),'min over y of T_y %.4f'%min(e),flush=True)
a,b=out[6],out[int(sys.argv[1])];print('per y',np.c_[d.y,a[0],b[0]].round(4).tolist());print('T_y(lm large) - T_y(lm6+tail): min %.5f'%(b[0]-a[0]).min(),'PASS' if (b[0]-a[0]).min()>-1e-6 and b[1]>=a[1]-1e-6 else 'FAIL')
