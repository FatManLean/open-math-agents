"""re-fit tau so that it is frozen beyond r,y=30 (grid up to 400)"""
import os,sys;os.environ['SM']='1';a_=sys.argv[1:];sys.argv=['x'];from fy import *
q=dict(pickle.load(open(a_[0],'rb')));g=np.r_[np.geomspace(.01,30,75),np.geomspace(33,400,22)];c=np.minimum(g,30.);P0=PSI(c);P1=PSI(g);X=np.zeros((N,N))
for p,(a,b) in enumerate(zip(I_,J_)): X[a,b]+=q['x'][p];X[b,a]-=q['x'][p]
T0_=P0.T@X@P0;iu=np.triu_indices(len(g),1);D1=np.array([(np.outer(P1[a],P1[b])-np.outer(P1[b],P1[a]))[iu] for a,b in zip(I_,J_)]);t=T0_[iu];reg=1e-7;x=np.linalg.solve(D1@D1.T+reg*np.eye(NT),D1@t);e=np.zeros((len(g),)*2);e[iu]=np.abs(x@D1-t);e=e+e.T
print('error rms',np.sqrt((e**2).mean()),'max',e.max(),'max inside r,y<30, >1',e[45:75,45:75].max(),'|x|',np.abs(x).max(),np.abs(q['x']).max());q['x']=x;q['sh']=-1;pickle.dump(q,open(a_[1],'wb'))
