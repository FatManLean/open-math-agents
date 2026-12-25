"""second check of the full value: other elements (NN), min eigenvalue of T_y at t=0, cost with spline integration in ln y"""
import sys;src_=sys.argv[1];sys.argv=['x']
from gwo import *
from scipy.interpolate import CubicSpline
from scipy.integrate import quad
q=pickle.load(open(src_,'rb'));setup(q['v']);absorb(q['xi'],np.zeros(WW.ng));x,Z,om=q['x'],q['Z'],q['om'];e=[];mn=[];per=[]
for i,s in enumerate(jf.PS):
    mn.append(round(float(sl.eigh(mat(s,x,Z[i],0.)[0],eigvals_only=True,subset_by_index=[0,0])[0]),4));jg.T0=0.;F=jg.facs((i,x,Z[i]));t={}
    for key,M,wt,c,J in jg.SRC[i]: S_=c+J@om;t[key]=t.get(key,0)+wt*S_@sl.cho_solve(F[M],S_)
    per.append(t)
cs=np.array([[sum(jg.wfac(ww,k_)*v_ for k_,v_ in t.items()) for t in per] for ww in jg.WS]);tot=cs.sum(1);k=int(np.argmax(tot));e=cs[k]/YL*YS;sp=CubicSpline(np.log(YS),e);I=sp.integrate(np.log(YS[0]),np.log(YS[-1]));D=.5*WW.et0@WW.DD@WW.et0
print('NN',os.environ.get('NN','6'),'gap0 %.5f D %.5f cost(t=0): midpoint %.5f spline %.5f trapez %.5f'%(WW.gap0,D,tot[k],I,np.trapezoid(e,np.log(YS))),'value %.5f'%(WW.gap0-D-I));print('min T',mn);print('integrand',e.round(4))
