import sys;sys.argv=['x','14'];import qr;from qr import *
from ldq import loadq
q=loadq('gwo_a.pkl');i=14;s,PO,lo,hi=prob(i);r,w,U,G,n,y=s.r,s.w,s.U,s.G,s.n,s.y;x=q['x'];tv=x@s.D4;I,H,A,tot,tot2=setf(s);nd=len(I);na=len(A)
z=np.r_[np.full(9,.9/y),np.full(7,1e-4),np.full(na,.05)];z[nd+3:]=.5
d,a=z[:nd],z[nd:]@A;om=d@I;al=1-om;Wf=om/(2*np.maximum(abs(r-y),1e-9))+d@np.abs(H)/4+al*al/(8*a);print('al',np.interp([.01,.5,1,1.5,2,2.15,2.5,5,20],r,al),'a',np.interp([.01,.5,1,1.5,2,2.15,2.5,5,20],r,a),'Wf',np.interp([.01,.5,1,1.5,2,2.15,2.5,5,20],r,Wf))
for l in (0,1,2,3):
    HH=s.b.Cl[l]+(U*(tv*w))@U.T-.5*(G*(a*w))@G.T-(U*((a*l*(l+1)/(2*r*r)+Wf)*w))@U.T
    if l<2: p=PO[l];F=np.linalg.svd(np.eye(n)-p@p.T)[0][:,:n-p.shape[1]];HH=F.T@HH@F
    print(l,np.linalg.eigvalsh(HH)[:3])
