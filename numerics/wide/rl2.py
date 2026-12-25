"""low channels l<=L exact multipoles; cross terms to l>L exact v_h; tail-tail V bounded by the tail's own kinetic energy (constant a_h): local Schur potential E(r)"""
from ff2 import *
def tailE(b,y,tv,L,m,ah,Lb=60,t=0.,drop=1.):
    """E_{ll'}(r) = sum_{h>L} v_lh v_l'h / gap_h ; exact l-sum up to Lb"""
    r=b.Q.r;lo=np.minimum(r,y);hi=np.maximum(r,y);ls=list(range(m,L+1));E=np.zeros((len(ls),len(ls),len(r)));mg=9.
    for h in range(L+1,L+13):
        gap=(1-ah)*h*(h+1)/(2*r*r)+b.UR+tv-1/(8*ah)-t;mg=min(mg,gap.min());v=[]
        for l in ls: v.append(.5*sum(ck(l,q,h,m)*lo**q/hi**(q+1) for q in range(h-l,h+l+1,2)))
        v=np.array(v);E+=np.einsum('ir,jr->ijr',v,v)/np.maximum(gap,1e-6)
    return ls,E*1.0,mg
def margin(cf,b,y,tv,L,ah,m=0):
    ls,E,mg=tailE(b,y,tv,L,m,ah);U=b.FU;r,w=b.Q.r,b.Q.w;n=len(U);lo=np.minimum(r,y);hi=np.maximum(r,y);H=np.zeros((n*len(ls),)*2)
    for i,l in enumerate(ls):
        H[i*n:(i+1)*n,i*n:(i+1)*n]+=b.Cl[l]+(U*(tv*w))@U.T
        for j,l2 in enumerate(ls):
            v=.5*sum(ck(l,q,l2,m)*lo**q/hi**(q+1) for q in range(abs(l-l2),l+l2+1,2))+E[i,j];H[i*n:(i+1)*n,j*n:(j+1)*n]-=(U*(v*w))@U.T
    return sl.eigh(H,eigvals_only=True,subset_by_index=[0,0])[0],mg
if __name__=='__main__':
    tag='b';v=pickle.load(open('ofb_%s.pkl'%tag,'rb'))['bv'];kq.LMX[0]=4;t,x,lo_,k=run(v,lm=4,EXT=(.08,60,10),nb=(4,)*5,show=False);cf=CF(k);kn=k.ys;N=len(kn);X=np.zeros((N,N));I=[i for i in range(N) for j in range(i)];J=[j for i in range(N) for j in range(i)];X[I,J]=x;X[J,I]=-x
    for y in map(float,sys.argv[1].split(',')):
        t0=time.time();b=cf.basis(y);tv=np.interp(b.Q.r,kn,X@np.array([np.interp(y,kn,np.eye(N)[i]) for i in range(N)]));ex=low(cf,b,y,tv,8,(0,))[0];out=[]
        for L in (2,3,4,5):
            bb=max((margin(cf,b,y,tv,L,ah)+(ah,) for ah in (.3,.5,.7,.8,.9,.97)),key=lambda q:q[0] if q[1]>0 else -9);out.append((L,round(float(bb[0]),4),bb[2],round(float(bb[1]),3)))
        print('y %.2f'%y,'exact(8) %.4f'%ex,out,'%.0fs'%(time.time()-t0),flush=True)
