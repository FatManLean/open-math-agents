import sys
from e1n import *
from e1L import load
ys=np.r_[.03,.08,.14,.22,.32,.45,.62,.85,1.15,1.6,2.2,3.,4.2,6.,8.5,12.,18.,28.]
g,C=load(sys.argv[1],4);e=E1(g,ys=ys);r=g.F.Q.r;Q=g.F.Q;z=None
for nm,tau in (('0',0*r),('.02/r',.02/r),('.05/r',.05/r),('.1/r',.1/r),('.01/r2',.01/r**2),('.03/r2',.03/r**2),('.3exp(-r)',.3*np.exp(-r)),('1exp(-2r)',np.exp(-2*r)),('.1/r/(1+r)',.1/r/(1+r)),('.1/r/(1+r)^2',.1/r/(1+r)**2),('.2/r/(1+r)^3',.2/r/(1+r)**3),('.05/r2/(1+r)^2',.05/r**2/(1+r)**2)):
    D=[C[l]-(Q.U[l]*(tau*Q.w))@Q.U[l].T for l in range(5)]
    b,up=e.solve(D,eps=.01,th=0.,tmax=40,init=z);z=b[1] if z is None else z;print(nm,'t %.4f up %.4f'%(b[0],up),flush=True)
