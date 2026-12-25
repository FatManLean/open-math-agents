from ns2 import *
v=pickle.load(open(sys.argv[1],'rb'))['bv'];s=build(v);b=maxmargin(s,10);R=b[1][None,:]-b[1][:,None];rh=1.5*np.exp(-s.ys);T,r=cont2(s,rh[None,:]-rh[:,None],.01,R,60,4);print('val',r[0])
g=s.g;S=g.S;C=S.Cm;P=S.Ct.P['0'];pp,qq=P.pp,P.qq;I=np.where(~qq)[0];Hx=P.one(C)-S.W0['0'];Kc,_=s.Kc(T);H2=(Hx-s.KM('0',s.fr(Kc)))[np.ix_(I,I)];e2,u2=np.linalg.eigh(H2);z=np.zeros(len(pp));z[I]=u2[:,0];z[pp]=0
D=np.zeros((7,len(s.Q.r)));s.dens('0',z,D);w=D*s.Q.w@s.k.H.T    # weight of each component at each knot
np.set_printoptions(linewidth=200,suppress=True);print('knot  y | contributions K_comp*weight  (11,12,22,1p,2p,par,per) | sum');print(np.c_[s.ys,(w*Kc.T).T,(w*Kc.T).sum(0)].round(4));print('K comps');print(np.c_[s.ys,Kc].round(3))
