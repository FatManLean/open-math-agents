from frk import *
from frt import cfg
import esch
name=sys.argv[1];v=pickle.load(open(f'e0_{name}_v0.pkl','rb'))['bv'][:14];rg=(.25,40) if name=='F' else (.2,50);ext=(.12,60,9) if name=='F' else (.1,80,9)
s=FRB(name,4,8,cfg(name,4,(8,8,7,6,5),rg,ext),v);S=s.S
def exact(v):
    """M+A+Y exact in the finite basis (AY dropped): Schur complement of the full QQ block"""
    x=getx(name,v);S.prep(x);C=S.Cm;out={}
    for k,P in S.Ct.P.items():
        W=S.W0[k];pp,q=P.pp,P.qq;H=P.one(C)-W;H[np.ix_(pp,q)]=0;H[np.ix_(q,pp)]=0;ii=~q;Hq=H[np.ix_(q,q)];eq=sl.eigh(Hq,eigvals_only=True,subset_by_index=[0,0])[0]
        if eq<=0: return None,eq
        out[k]=float(np.linalg.eigvalsh(H[np.ix_(ii,ii)]-H[np.ix_(ii,q)]@sl.solve(Hq,H[np.ix_(q,ii)],assume_a='pos'))[0]);out['q'+k]=round(float(eq),3)
    return {k:round(float(a),3) for k,a in out.items()},[round(float(np.linalg.eigvalsh(C[l][s.A.no[l]:,s.A.no[l]:])[0]),3) for l in range(5)]
for d in (-.03,0.,.03,.06,.1,.15):
    w=v.copy();w[6]+=d;print(name,'mu shift',d,exact(w),'cp',round(float(S.cp),3),'Dc',round(float(S.Dc),4),flush=True)
