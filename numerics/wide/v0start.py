import sys,pickle
name=sys.argv[1]
if name=='F': import eschF as M; pk='eschF_v332.pkl';ne=11
else: import esch as M; pk='esch_v221.pkl';ne=7
from esch import *
bv=pickle.load(open(pk,'rb'))['bv'];lim=float(sys.argv[2]);nv=eval(sys.argv[3]);tag=sys.argv[4]
S=M.ES(4,9,nv) if name=='Cl' else (M.ES(4,9,nv) if hasattr(M,'ES') else None)
v=np.r_[bv[:14],np.zeros(sum(nv)),bv[14+ne],bv[15+ne]]
print(name,nv,S.ev(v,True),flush=True)
sc=np.r_[np.full(6,.06),.03,.2,.06,np.full(5,.1),np.full(sum(nv),.4),.4,.03]
st=cma(S.ev,v,sc,lim,f'e0_{name}_{tag}.pkl',3);print('END',st['best'],S.ev(st['bv'],True))
