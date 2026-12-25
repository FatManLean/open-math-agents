import sys,json,numpy as np
from gen_atom import *
A=make('Cl',9,3,8);Ct=Cert(A,None)
for nm in ('ex444','ex333','clA','clB'):
    d=json.load(open(f'atomsearch_{nm}.json'));x=np.array(d['x'])
    # exact V but PP-QQ dropped
    for P in Ct.P.values():
        P.setV=(lambda P:(lambda C0,K,EX:setattr(P,'V',W0(P))))(P)
    def W0(P):
        W=P.W.copy();W[np.ix_(P.pp,P.qq)]=0;W[np.ix_(P.qq,P.pp)]=0;return W
    o,z=Ct.ev(x[:8]);C=Ct.C;print(nm,'exact V, PP-QQ dropped',json.dumps(o))
    for k,P in Ct.P.items():
        H=P.H(C);e=lambda m:round(float(np.linalg.eigvalsh(H[np.ix_(m,m)])[0]),4)
        H2=H.copy();H2[np.ix_(P.m,P.qq)]=0;H2[np.ix_(P.qq,P.m)]=0
        H3=H.copy();H3[np.ix_(P.m,P.pp)]=0;H3[np.ix_(P.pp,P.m)]=0
        print('  ',k,'PP %s PQ %s QQ %s | no PQ-QQ coupling %.4f | no PP-PQ %.4f | full %.4f'%(e(P.pp),e(P.m),e(P.qq),np.linalg.eigvalsh(H2)[0],np.linalg.eigvalsh(H3)[0],np.linalg.eigvalsh(H)[0]),flush=True)
