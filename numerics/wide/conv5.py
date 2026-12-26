"""tau frozen in the larger argument beyond 30; faded out only where both arguments are > ~2"""
import os,sys;os.environ['SM']='1';a_=sys.argv[1:];sys.argv=['x'];from fy import *
q=dict(pickle.load(open(a_[0],'rb')));g=np.r_[np.geomspace(.01,30,80),np.geomspace(33,400,20)];c=np.minimum(g,30.);P0=PSI(c);P1=PSI(g);X=np.zeros((N,N))
for p,(a,b) in enumerate(zip(I_,J_)): X[a,b]+=q['x'][p];X[b,a]-=q['x'][p]
S3=lambda u:(lambda v:v*v*(3-2*v))(np.clip(u,0,1));mx=np.maximum.outer(g,g);mn=np.minimum.outer(g,g);h=1-S3(np.log(mx/12.)/np.log(45/12.))*S3(np.log(mn/.3)/np.log(1.0/.3))
T0_=(P0.T@X@P0)*h;iu=np.triu_indices(len(g),1);D1=np.array([(np.outer(P1[a],P1[b])-np.outer(P1[b],P1[a]))[iu] for a,b in zip(I_,J_)]);t=T0_[iu];w=np.where(mx>4,4.,np.where(mx>1,2.,1.))[iu]*np.where(mn[iu]>.3,3.,1.);x=np.linalg.solve((D1*w**2)@D1.T+1e-7*np.eye(NT),(D1*w**2)@t);e=np.zeros((len(g),)*2);e[iu]=np.abs(x@D1-t);e=e+e.T
print('error rms',np.sqrt((e**2).mean()),'max',e.max(),'max for r,y>1',e[np.ix_(g>1,g>1)].max(),'|x|',np.abs(x).max());q['x']=x;q['sh']=-1;pickle.dump(q,open(a_[1],'wb'))
