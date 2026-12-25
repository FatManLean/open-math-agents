import sys;sys.argv=['x','gwo_a.pkl','0']
exec(open('t12.py').read().split("np.set_printoptions")[0])
for i in (15,16,17,18,19,20,21,22,23,24,25,26):
    C=RC(i);t0=time.time();print('y %.2f'%C.y,'no field:',[(L,round(tm0(C,L),4)) for L in (10,13,16)],'%.0fs'%(time.time()-t0),flush=True)
