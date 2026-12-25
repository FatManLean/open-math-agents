import sys;sys.argv=['x']
from gwp import *
q=pickle.load(open('gwo_a.pkl','rb'));v=np.r_[np.array(q['v'])[:16],np.zeros(4)];q['v']=v
print('same',fixval((v,q,1e-5)) is not None)
def mins(v,q):
    setup(v);xi=np.zeros(WW.ng);xi[:WW.nx]=WW.E.T@WW.DD@(q['et']-WW.et0);xi[WW.nx:]=q['xi'][WW.nx:];absorb(xi,np.zeros(WW.ng));out=[]
    for i,s in enumerate(jf.PS):
        t=T0
        while s.ev(q['x'],t,q['Z'][i],1.,False) is None and t>-.1: t-=.0002
        out.append(round(t,4))
    return out,WW.et0[:6]
print(q['et'][:6],mins(v,q))
for h in (1e-4,1e-3): w=v.copy();w[12]+=h;print(h,mins(w,q))
