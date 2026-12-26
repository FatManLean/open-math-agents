"""knot basis -> exponential basis for tau and Omega"""
import os,sys;os.environ['SM']='1';a_=sys.argv[1:];sys.argv=['x'];from fy import *
q=pickle.load(open(a_[0],'rb'));g=np.geomspace(.01,90,70);H0=np.array([np.interp(g,kn,np.eye(N)[i]) for i in range(N)]);H1=PSI(g);D0=np.array([np.outer(H0[a],H0[b])-np.outer(H0[b],H0[a]) for a,b in zip(I_,J_)]).reshape(NT,-1);D1=np.array([np.outer(H1[a],H1[b])-np.outer(H1[b],H1[a]) for a,b in zip(I_,J_)]).reshape(NT,-1)
T0_=(q['x']@D0);reg=1e-4
A=D1@D1.T+reg*np.eye(NT);x=np.linalg.solve(A,D1@T0_);e=x@D1-T0_;print('tau rms',np.sqrt((T0_**2).mean()),'error rms',np.sqrt((e**2).mean()),'max',np.abs(e).max(),'|x|',np.abs(x).max())
O0=(H0.T@q['om'].reshape(N,N)@H0).ravel();B=np.array([np.outer(H1[a],H1[b]).ravel() for a in range(N) for b in range(N)]);o=np.linalg.solve(B@B.T+1e-3*np.eye(N*N),B@O0);print('Omega error',np.sqrt(((o@B-O0)**2).mean()),np.abs(O0).max())
q=dict(q);q['x']=x;q['om']=o;q.setdefault('sh',-1);pickle.dump(q,open(a_[1],'wb'))
