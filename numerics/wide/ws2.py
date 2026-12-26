from fy import *
d=pickle.load(open('ws1.pkl','rb'));mkworld(d['v']);W=WW;A=[];b=[]
for i,Co in d['C'].items():
    s=jf.PS[i];Y=W.ys[i];U,w,r=s.U,s.w,s.r
    for l in (0,1,2):
        new=s.b.Cl[l]
        K=.5*(s.G*w)@s.G.T+(U*((1/(r*r)*.5*l*(l+1)+1.)*w))@U.T;R=sl.sqrtm(np.linalg.inv(K)).real;f=lambda X:(R@X@R).ravel()
        A.append(np.array([f(Y.dT[g][l] if Y.dT[g][l] is not None else 0*new) if l<2 else f((U*(Y.dT[g][2]*w))@U.T if Y.dT[g][2] is not None else 0*new) for g in range(W.ng)]).T);b.append(f(Co[l]-new))
A=np.vstack(A);b=np.concatenate(b);sc=np.linalg.norm(A,axis=0)+1e-12;xi=np.linalg.lstsq(A/sc,b,rcond=1e-6)[0]/sc;print('fit residual',np.linalg.norm(A@xi-b),'of',np.linalg.norm(b));xi_=xi.copy();sh=xi_[W.nx+1];xi_[W.nx+1]=0;xi_[W.nx]-=sh;print('mu',xi_[W.nx],'chi',xi_[W.nl:].round(2));pickle.dump(dict(v=d['v'],x=d['x'],om=d['om'],xi=xi_,sh=-1),open('ws2.pkl','wb'))
