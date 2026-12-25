import sys;sys.argv=['x','gwo_a.pkl','0']
exec(open('t12.py').read().split("np.set_printoptions")[0])
def tmE2(C,L):
    z_=lambda r:0*r+1e-9;lo,hi=-.08,.06
    if not ricF(C,L,z_,lambda r:0*r,lambda r:0*r,shift=lo,nst=1200,EXL=2)[0]: return -9
    for _ in range(8):
        m=(lo+hi)/2
        if ricF(C,L,z_,lambda r:0*r,lambda r:0*r,shift=m,nst=1200,EXL=2)[0]: lo=m
        else: hi=m
    return lo
for i in (0,2,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20):
    C=RC(i);t0=time.time();print('y %.2f'%C.y,'no field:',[(L,round(tmE2(C,L),4)) for L in (8,13)],'%.0fs'%(time.time()-t0),flush=True)
