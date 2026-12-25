import sys;sys.argv=['x','gwo_a.pkl','0']
from ric3 import *
def tm0(C,L):
    z_=lambda r:0*r+1e-9;lo,hi=-.08,.06
    if not ricF(C,L,z_,lambda r:0*r,lambda r:0*r,shift=lo,nst=500)[0]: return -9
    for _ in range(8):
        m=(lo+hi)/2
        if ricF(C,L,z_,lambda r:0*r,lambda r:0*r,shift=m,nst=500)[0]: lo=m
        else: hi=m
    return lo
np.set_printoptions(precision=3,suppress=True,linewidth=220)
for i in (9,13,15,16,17,19,21,23,25,26):
    C=RC(i);S_=C.S;k=S_.k;nk=S_.nk;z=Z[i];dal=np.diff(z[nk:2*nk])/np.diff(k)
    af=lambda r:np.interp(r,k,z[:nk]);al=lambda r:np.interp(r,k,z[nk:2*nk]);dl=lambda r:np.where((r>k[0])&(r<k[-1]),dal[np.clip(np.searchsorted(k,r)-1,0,nk-2)],0.)
    out=[]
    for L in (5,8):
        lo,hi=-.08,.06
        if not ricF(C,L,af,al,dl,shift=lo,nst=500)[0]: out.append((L,'fail gap %.3f'%ricF(C,L,af,al,dl,shift=lo,nst=5)[4]));continue
        for _ in range(8):
            m=(lo+hi)/2
            if ricF(C,L,af,al,dl,shift=m,nst=500)[0]: lo=m
            else: hi=m
        out.append((L,round(lo,4)))
    print('y %.2f'%C.y,out,'no field:',[(L,round(tm0(C,L),4)) for L in (6,8,10)],flush=True)
