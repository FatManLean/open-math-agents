"""reserve W = t0 + del * Pi C_Q Pi, Pi = orthogonal to nB lowest eigenfunctions of C_Q per l"""
import sys
from lw import *
class NF6(NF5):
    def ev6(s,v,WM,full=0):
        s._WM=WM;Q=s.F.Q
        return s.ev5m(v,WM,full)
def resW(C,no,dl,nB,t0):
    out=[]
    for l,c in enumerate(C):
        q=slice(no[l],None);e,u=np.linalg.eigh(c[q,q]);d=dl*e;d[:nB[l]]=0;M=np.zeros_like(c);M[q,q]=(u*d)@u.T;out.append(M+t0*np.eye(len(c)))
    return out
import inspect
src=inspect.getsource(NF5.ev5).replace("def ev5(s,v,Wr,full=0)","def ev5m(s,v,Wf,full=0)").replace("W1=[(Q.U[l]*(Wr(l,Q.r)*Q.w))@Q.U[l].T for l in range(s.lm+1)]","W1=Wf(C)")
exec("class NF7(NF5):\n"+src)
if __name__=='__main__':
    fn=sys.argv[1];w=vec(fn);ys=np.r_[.03,.08,.14,.22,.32,.45,.62,.85,1.15,1.6,2.2,3.,4.2,6.,8.5,12.,18.,28.];g,C=load(fn,4);no=list(g.no);e=E1(g,ys=ys);z=None;hs=[]
    for nb,rg in (((5,5,4,3,3),(.35,14)),((7,7,6,5,4),(.27,30)),((9,9,8,6,5),(.25,40))): h=NF7(4,nb,rg,ext=(.12,60,8));h.fitW();h.mix={(1,0):'m0',(0,0):'zero'};hs.append(h)
    for dl,nB,t0 in ((.1,(0,0,0,0,0),.004),(.1,(2,2,1,0,0),.004),(.2,(2,2,1,0,0),.004),(.2,(3,3,2,1,0),.004),(.3,(3,3,2,1,0),.004),(.4,(4,4,3,2,1),.004)):
        W1=resW(C,no,dl,nB,t0);D=[C[l]-W1[l] for l in range(5)];b,up=e.solve(D,eps=0.,th=0.,tmax=25,init=z);z=b[1] if z is None else z;print('del',dl,'nB',nB,'t0',t0,'E1 rest %.4f'%b[0],flush=True)
        for h in hs: o=h.ev5m(w,lambda C_:resW(C_,no,dl,nB,t0),1);print('     slack %.4f'%o[0],o[1]['sec'],'cost',o[1]['cost'],'h0',o[1]['h0'],flush=True)
