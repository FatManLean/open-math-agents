import sys;sys.argv=['x','fyo_g0.pkl'];from tm import *
for s in jf.PS:
    f=s.fine;r=s.r.copy();r[0]=0;br=np.r_[0,np.where(np.diff(r)<=1e-13*r[1:])[0]+1,len(r)];ok=np.isfinite(f[2]).all() and all(np.isfinite(c).all() for c in s.b.Cl)
    if not ok or min(np.diff(br))<5: print(s.y,ok,np.diff(br)[:5],r[:3])
