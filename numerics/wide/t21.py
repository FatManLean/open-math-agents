import sys;sys.argv=['x','14'];import qr;from qr import *
from ldq import loadq
q=loadq('gwo_a.pkl');i=14;s,PO,lo,hi=prob(i);r,w,U,G,n,y=s.r,s.w,s.U,s.G,s.n,s.y;x=q['x'];tv=x@s.D4
for l in (0,1,2,3):
    H=s.b.Cl[l]+(U*(tv*w))@U.T;e=np.linalg.eigvalsh(H)[:4]
    if l<2:
        p=PO[l];F=np.linalg.svd(np.eye(n)-p@p.T)[0][:,:n-p.shape[1]];eq=np.linalg.eigvalsh(F.T@H@F)[:3];print(l,'C+tau',e,'on Q',eq,'on P',p.T@H@p)
    else: print(l,e)
    for a_ in (.02,.1,.3):
        D=(1-a_)*.5*(G*w)@G.T-.5*(G*w)@G.T;print('   a',a_,np.linalg.eigvalsh((F.T@(H+D)@F) if l<2 else H+D)[:2])
print('mass',np.abs((U*w)@U.T-np.eye(n)).max())
