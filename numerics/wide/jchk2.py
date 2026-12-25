import os,sys
from jf import *
import jf
def mat(s,x,z,t=0.):
    p=np.einsum('ajr,j->ar',s.D,z);p[4]=x@s.D4;R=s.O(p,t);n,nc=s.n,s.nc;w=s.w;M=np.zeros((n*nc,)*2);K=.5*(s.G*(p[0]*w))@s.G.T;TT=(s.U*((p[4]-t)*w))@s.U.T
    for i in range(nc):
        for j in range(nc): M[i*n:(i+1)*n,j*n:(j+1)*n]=-(s.U*(R[i,j]*w))@s.U.T
        M[i*n:(i+1)*n,i*n:(i+1)*n]+=s.b.Cl[s.ls[i]]+TT-K
    return M,s.g_.min()
if __name__=='__main__':
    q=pickle.load(open(sys.argv[1],'rb'));print('t',q['t'],'NN',os.environ.get('NN'));print([(float(y),round(float(sl.eigh(mat(s,q['x'],z)[0],eigvals_only=True,subset_by_index=[0,0])[0]),4),round(float(mat(s,q['x'],z)[1]),3)) for y,s,z in zip(YS,PS,q['Z'])])
