import sys;sys.argv=['x']
from gwo import *
q=pickle.load(open('gwo_a.pkl','rb'));setup(q['v']);x,Z,om=q['x'].copy(),q['Z'],q['om'];tot=np.zeros(WW.ng);xi0=np.zeros(WW.ng);xo=q['xi'];nx=WW.nx;xi0[:nx+1]=xo[:nx+1];xi0[nx+2:]=xo[-2*NPHI:];absorb(xi0,tot)
# feasibility per y: largest t
for i,s in enumerate(jf.PS):
    t=.002
    while s.ev(x,t,Z[i],1e-6,False) is None: t-=.002
    print(round(s.y,3),'L',s.L,'t %.3f'%t,'gap %.3f'%s.g_[0].min(),'at r=%.2f'%s.r[np.argmin(s.g_[0])],end=' | ')
print()
