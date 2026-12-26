from ex import *
E=fromsol('ws2s.pkl');r,w,U,G=E.r,E.w,E.UU,E.GG
K=.5*(G*w)@G.T+(U*w)@U.T+(U*(1/r**2*w))@U.T;R=np.linalg.cholesky(np.linalg.inv(K)).T
g,B,D,Pm,H=E.g[1];Up=U@(w*itp(E.U*E.p)(np.minimum(r,59.9)));pp=Pm[:,0];Up-=pp*(pp@Up);h=g[:,0];print('g2p norm',np.linalg.norm(R@h),'Up',np.linalg.norm(R@Up),'diff',np.linalg.norm(R@(h-Up)))
for R_ in (.05,.1,.2,.4,.7,1,1.5,2,3,4,6): j=np.argmin(abs(r-R_));print(r[j].round(3),(h@U)[j].round(4),(Up@U)[j].round(4))
for l in (0,1):
    g,B,D,Pm,H=E.g[l];X=D-Pm@g.T-g@Pm.T-Pm@B@Pm.T;print(l,'rest in energy norm',np.linalg.svd(R@X@R.T)[1][:4])
