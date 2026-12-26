"""3D Schur bound for the exchange operator of the occupied shell: W = sum_a |p_a|/om_a * int om_a |p_a'| k_a(r,r')"""
import sys;sys.argv=['x'];from sto import *
from scipy.optimize import minimize
import wd,jf;from ldq import loadq
s1,s2,p=orb(RG)
q=loadq('gwo_a.pkl');wz=np.interp(np.log(RG),np.log(jf.cf.f and __import__('wd').KW_ if hasattr(wd,'KW_') else 0),jf.cf.f.wz) if hasattr(wd,'KW_') else None
c,wc=leggauss(400)
# finer grid for angular integral of 3|c|/|x-x'|
R1,R2=np.meshgrid(RG[::3],RG,indexing='ij')
c2=np.r_[(c+1)/2,-(c+1)/2];w2=np.r_[wc,wc]/2
def kern(f):
    out=np.zeros_like(R1)
    for ci,wi in zip(c2,w2): out+=.5*wi*f(ci)/np.sqrt(np.maximum((R1-R2)**2+2*R1*R2*(1-ci),1e-14))
    return out
k0=1/np.maximum(R1,R2);k1=kern(lambda c:3*abs(c));r=RG[::3]
def W(par):
    out=0
    for a,(pa,k) in enumerate(((s1,k0),(s2,k0),(p,k1))):
        lo=np.interp(np.log(RG),np.log(KN),par[a*len(KN):(a+1)*len(KN)]);om=np.exp(lo);out=out+np.abs(pa[::3])/om[::3]*(k@(om*np.abs(pa)*WG))
    return out
KN=np.array([.05,.15,.3,.6,1.,1.5,2.2,3.2,5.,8.])
wt=np.exp(-((np.log(r/1.5))**2)/(2*.6**2))/r
W0=np.interp(np.log(r),np.log(wd.KW_),jf.cf.f.wz)
obj=lambda x:(np.maximum(W(x),0)*wt).sum()/wt.sum()+1e-5*(np.diff(x)**2).sum()
x0=np.tile(np.log(KN/(1+KN)),3);b=minimize(obj,x0,method='L-BFGS-B',options=dict(maxiter=60));Wb=W(b.x)
print('weighted mean: LP',(W0*wt).sum()/wt.sum(),'Schur3D',b.fun)
for R in (.05,.1,.2,.4,.7,1,1.4,2,2.8,4,6,9): print(R,np.interp(R,r,W0).round(4),np.interp(R,r,Wb).round(4))
pickle.dump((KN,b.x,r,Wb),open('wc.pkl','wb'))
