import sys;sys.argv=['x','fyo_g0.pkl'];from tm import *
s=jf.PS[14];r=s.r;br=np.r_[0,np.where(np.diff(r)<=1e-13*r[1:])[0]+1,len(r)];print(np.diff(br),r[br[:-1]].round(4));f=s.fine;print(np.isfinite(f[2]).all(),len(f[0]))
