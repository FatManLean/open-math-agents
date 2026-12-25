from sc2 import *
from rich2 import RJ
import sys
T2,o=pickle.load(open('sc2_4.5.pkl','rb'))
for iy in map(int,sys.argv[1].split(',')):
    b=S.b[iy];tv=np.interp(b.Q.r,S.kn,T2@S.Hy[:,iy]);t0=time.time();out=[]
    for J in (1,2,3,4):
        q=RJ(b,0,J);z=None
        if J>1:
            z=q.z0();o0,o1=qp.o,q.o;z[:o0[3]]=zp[:o0[3]]
            for j in range(J): z[o1[3+j]:o1[4+j]]=zp[o0[3+j]:o0[4+j]]
            for j in range(J-1): z[o1[4+J+j]:o1[5+J+j]]=zp[o0[3+J+j]:o0[4+J+j]]
        t,zp,qp=solve_y(b,0,tv,z=z,qq=q,mus=(1e-4,1e-5,1e-6),eps=(.005,.001,.0003));out.append(round(float(t),4))
    S.f.build(S.y[iy]);print('y %.2f'%S.y[iy],'J=1..4',out,'exact %.4f'%S.f.low(S.y[iy],np.interp(S.f.r,S.kn,T2@S.Hy[:,iy]),8),'%.0fs'%(time.time()-t0),flush=True)
