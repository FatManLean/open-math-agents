from ex import *
E=fromsol('ws2s.pkl');r,w,U,G=E.r,E.w,E.UU,E.GG;g,B,D,Pm,H=E.g[0];K=.5*(G*w)@G.T+(U*w)@U.T;R=np.linalg.cholesky(np.linalg.inv(K)).T
cand=[(m,z) for m in (0,1,2,3) for z in (.5,.75,1,1.5,2.25,3.5,5,8,9.5,11.5,13.5,17.5)];Q=np.eye(len(U))-Pm@Pm.T;F=np.array([R@(Q@(U@(w*r**m*np.exp(-z*r)))) for m,z in cand]).T;T=R@g;c=np.linalg.lstsq(F,T,rcond=1e-12)[0];e=T-F@c;print('all 48 functions: res',np.linalg.norm(e,axis=0));res=np.linalg.solve(R,e)
import fy
kn_=np.unique(np.round(fy.jf.PS[17].b.ed if hasattr(fy.jf.PS[17].b,'ed') else [],3));print(kn_)
f=(res.T@U);gg=g.T@U
for R_ in (.003,.006,.01,.02,.03,.05,.07,.1,.13,.17,.2,.25,.3,.4,.5,.7,1,1.5,2,3): j=np.argmin(abs(r-R_));print(r[j].round(4),'g',gg[:,j].round(3),'res',f[:,j].round(3))
