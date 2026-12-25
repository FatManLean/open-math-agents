"""E1 with P replaced by Pi = P + nB lowest eigenfunctions of C_QQ (new C)"""
import sys
from e1n import *
st=pickle.load(open('snap_b1.pkl','rb'));v=st['bv'];w=np.zeros(14);w[:6]=v[:6];w[6]=v[6];w[7]=np.log(2e-4);w[9:14]=v[7:12];th=.05+.25/(1+np.exp(-v[12]));eps=np.exp(v[13])
ys=np.r_[.03,.08,.14,.22,.32,.45,.62,.85,1.15,1.6,2.2,3.,4.2,6.,8.5,12.,18.,28.]
g=NF(4,(4,)*5,(.25,40),ext=(.12,60,8));g.fitW();g.mix={(1,0):'m0',(0,0):'zero'};g.S.prep(getx('F',w));C0=[c.copy() for c in g.S.Cm];Q=g.F.Q;U0=[u.copy() for u in Q.U];G0=[u.copy() for u in Q.G];no0=list(g.no)
R=[]
for l in range(5):
    e,u=np.linalg.eigh(C0[l][no0[l]:,no0[l]:]);R.append(sl.block_diag(np.eye(no0[l]),u));print('l',l,'C_Q eig',e[:6].round(3))
def setB(nB):
    for l in range(5): Q.U[l]=R[l].T@U0[l];Q.G[l]=R[l].T@G0[l]
    g.no=[no0[l]+nB[l] for l in range(5)];return [R[l].T@C0[l]@R[l] for l in range(5)]
if __name__=='__main__':
    for nB in eval(sys.argv[1]):
        C=setB(nB);e=E1(g,ys=ys)
        for th_ in (th,):
            b,up=e.solve(C,eps=eps,th=th_,tmax=float(sys.argv[2]));print('nB',nB,'th %.3f t %.4f up %.4f'%(th_,b[0],up),'nu',b[1][:len(ys)].round(2).tolist(),'rho',b[1][len(ys):].round(2).tolist(),flush=True)
            pickle.dump(dict(nB=nB,z=b[1],t=b[0],th=th_,eps=eps),open('e1b_%s.pkl'%''.join(map(str,nB)),'wb'))
