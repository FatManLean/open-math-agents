"""check with a denser radial basis and more y nodes (same C, same multiplier, same W_x); also positivity of the block l>6"""
import ns4,sys,kq,nf,ns2
from ns4 import *
st=pickle.load(open('tl_6_keep.pkl','rb'));v,T,t0=st['v'],st['T'],st['t0'];kq.LMX[0]=6;ns4.TAIL=True
s,d=mk(v,t0);nf.NF.WZ=s.g.wz.copy()
for ext,ny in (((.12,60,8),28),((.08,120,14),28),((.08,120,14),64)):
    ns2.EXT=ext;s,d=mk(v,t0,ny);e=[min(np.linalg.eigvalsh(d.T(T,iy,m))[0] for m in range(2)) for iy in range(d.ny)];q,o,_=d.solve(T,(v[16],v[17]),0.,.002,False);print('ext',ext,'ny',d.ny,'dims',d.sz,'value (t0=0) %.4f'%q,o.get('raw'),'min T_y %.4f'%min(e),'low',o.get('low'),flush=True)
