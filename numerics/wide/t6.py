from rl3 import *
tag='c';v=pickle.load(open('ofb_%s.pkl'%tag,'rb'))['bv'];kq.LMX[0]=4;t,x,lo_,k=run(v,lm=4,EXT=(.08,60,10),nb=(4,)*5,show=False);print('t',t);cf=CF(k);kn=k.ys;N=len(kn);X=np.zeros((N,N));I=[i for i in range(N) for j in range(i)];J=[j for i in range(N) for j in range(i)];X[I,J]=x;X[J,I]=-x;pickle.dump((v,x,kn),open('c_tau.pkl','wb'));np.set_printoptions(precision=3,suppress=True,linewidth=200)
y=7.;b=cf.basis(y);tv=np.interp(b.Q.r,kn,X@np.array([np.interp(y,kn,np.eye(N)[i]) for i in range(N)]));kk=b.ak[0];print('knots',kk);print('U+tau',np.interp(kk,b.Q.r,b.UR+tv));print('tau',np.interp(kk,b.Q.r,tv))
for L in (2,3):
    s=R3(cf,b,y,tv,L);s.t=0.;lg=lambda p:np.log(p/(1-p))
    for fx in (0,1):
        s.fix=bool(fx);b0=np.exp(-(np.log(s.k/s.y)/.9)**2) if fx else 0*s.k;a0=np.clip(.45*s.k/1.2,.02,.9)*np.clip(b0,0.01,1);z0=np.r_[lg(a0),np.delete(b0,s.i0) if fx else b0,lg(np.clip(.35+.62*s.k**2/(s.k**2+4.),.05,.96))];nb=s.nk-1 if fx else s.nk;q=s.ev(z0,100);print('start',q[0],q[2],s.mg)
        for be in (100,800):
            f=lambda q:tuple(-x*50 for x in s.ev(q,be)[:2]);o=minimize(f,z0,jac=True,method='L-BFGS-B',bounds=[(-8,7)]*s.nk+[((-.5,2.5) if fx else (0.,0.9))]*nb+[(-7,7)]*s.nk,options=dict(maxiter=400));z0=o.x;q=s.ev(z0,be);print(L,fx,be,'val',q[0],'e',q[2],'mg',s.mg,o.message,o.nit,flush=True)
        a_,b_,s2=s.par(z0);print('a',a_);print('al',b_);print('s2',s2)
