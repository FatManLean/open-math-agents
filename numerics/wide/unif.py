"""lowest eigenvalue of C - (1/2)/|x-y| for a point y, on Q and on P+Q (axial blocks m)"""
from frb import *
from frt import cfg
from sympy.physics.quantum.cg import CG
from functools import lru_cache
@lru_cache(None)
def ck(l,k,lp,m): return float((CG(l,0,k,0,lp,0).doit()*CG(l,m,k,0,lp,m).doit())*np.sqrt((2*l+1)/(2*lp+1)))
def Vy(s,y,m,kmax=None):
    """matrix of 1/|x-y| in the (l>=m) basis"""
    Q=s.Q;lm=s.A.lmax;ls=range(m,lm+1);r=Q.r;lo=np.minimum(r,y);hi=np.maximum(r,y);n=[Q.U[l].shape[0] for l in ls];off=np.cumsum([0]+n);M=np.zeros((off[-1],)*2);pw=[lo**k/hi**(k+1)*Q.w for k in range(2*lm+1)]
    for i,l in enumerate(ls):
        for j,lp in enumerate(ls):
            if j<i: continue
            v=0
            for k in range(abs(l-lp),l+lp+1,2):
                c=ck(l,k,lp,m)
                if c: v=v+c*pw[k]
            b=(Q.U[l]*v)@Q.U[lp].T;M[off[i]:off[i+1],off[j]:off[j+1]]=b;M[off[j]:off[j+1],off[i]:off[i+1]]=b.T
    return M
def prof(s,C,ys,fac=.5,ms=(0,1,2)):
    no=s.A.no;lm=s.A.lmax;out=[]
    for y in ys:
        row=[]
        for m in ms:
            ls=list(range(m,lm+1));H=sl.block_diag(*[C[l] for l in ls])-fac*Vy(s,y,m);q=np.concatenate([np.arange(C[l].shape[0])>=no[l] for l in ls]);row.append((float(np.linalg.eigvalsh(H[np.ix_(q,q)])[0]),float(np.linalg.eigvalsh(H)[0])))
        out.append(row)
    return out
if __name__=='__main__':
    ys=np.r_[0.02,.1,.2,.35,.5,.7,.9,1.2,1.6,2.2,3.,4.5,7.,12.]
    for name,ext in (('F',(.12,60,10)),('Cl',(.1,80,10))):
        v=pickle.load(open(f'frs_{name}_s1.pkl','rb'))['bv'];s=FRB(name,6,8,cfg(name,6,(4,4,4,4,4,4,4),(.25,40),ext),v[:14])
        for nm,vv in (('frs',v),('e0',pickle.load(open(f'e0_{name}_v0.pkl','rb'))['bv'])):
            s.S.prep(getx(name,vv[:14]));C=s.S.Cm;print(name,nm,[b.shape[1] for b in s.A.bas],'C low',[round(float(np.linalg.eigvalsh(C[l][s.A.no[l]:,s.A.no[l]:])[0]),3) for l in range(7)])
            for y,row in zip(ys,prof(s,C,ys)): print('  y %.2f'%y,' '.join('m%d: Q %.3f P+Q %.3f'%(m,a,b) for m,(a,b) in enumerate(row)),flush=True)
