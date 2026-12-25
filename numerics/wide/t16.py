import sys;sys.argv=['x','gwo_a.pkl','0']
from ric3 import *
np.set_printoptions(precision=4,suppress=True,linewidth=200)
C=RC(10);S_=C.S;L_=0
f=shape(C.y,(.5,.5,.1,.5,1.));ricF(C,6,lambda r:0*r+1e-9,lambda r:0*r,lambda r:0*r,nst=20);U=S_.U;j=C.j;qv=C.qv;r=S_.r;A=WW.k.g.A
Uf=np.interp(r,np.r_[0,A.r],np.r_[A.U[0],A.U]);p=np.interp(r,jf.cf.rg,jf.cf.pf[1][0]);P,G=C.fin[1];Pn=P[0][j]*qv;g=G[0][j]*qv;sgn=np.sign((Pn*p).sum());g=g*sgn
w=S_.w;c=((g-Uf*p)*p*w).sum()/((p*p)*w).sum();print('2p: g - U p - c p, c=',c,'max',np.abs(g-Uf*p-c*p).max(),'max g',np.abs(g).max())
kk=[np.argmin(abs(r-t)) for t in (.01,.03,.06,.1,.15,.2,.3,.4,.5,.7,.9,1.2,1.5,2.,2.5,3.,4.,5.,7.,10.)];print('r',r[kk]);P,G=C.fin[0]
print('p1 ',P[0][j[kk]]*qv[kk]);print('p2 ',P[1][j[kk]]*qv[kk]);print('g1 ',G[0][j[kk]]*qv[kk]);print('g2 ',G[1][j[kk]]*qv[kk]);print('s1 true',np.interp(r[kk],jf.cf.rg,jf.cf.pf[0][0]));print('s2 true',np.interp(r[kk],jf.cf.rg,jf.cf.pf[0][1]))
b=S_.b;Cl=b.Cl[0];Pm=np.array([U@(w*np.interp(r,jf.cf.rg,q_)) for q_ in jf.cf.pf[0]]);print('C on P (l=0)',Pm@Cl@Pm.T,'C 2p',(U@(w*p))@b.Cl[1]@(U@(w*p)));print('kap-type',WW.gap0,'eps',A.eps,'EP',A.EP,'F0',A.F0,'F2',A.F2,'mu',WW.v[6]+0)
print('eta coef',WW.et0)
