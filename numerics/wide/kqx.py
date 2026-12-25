"""INDEPENDENT CHECK.  In every sector: exact elimination of QxQ, G_QQ = H_MQ H_QQ^-1 H_QM, must be <= K_hat (as a form on M), for the multiplier T."""
from ns2 import *
def check(s,T,label=''):
    g=s.g;S=g.S;C=S.Cm;Kc,_=s.Kc(T);ok=True
    if Kc is None: print(label,'T_y not positive');return False
    F=s.fr(Kc)
    for k,P in S.Ct.P.items():
        Hx=P.one(C)-S.W0[k];M=np.where(~P.pp&~P.qq)[0];q=np.where(P.qq)[0];G=Hx[np.ix_(M,q)]@np.linalg.solve(Hx[np.ix_(q,q)],Hx[np.ix_(q,M)]);K=s.KM(k,F)[np.ix_(M,M)];e=np.linalg.eigvalsh(K-G);print(label,k,'H_QQ min %.4f'%np.linalg.eigvalsh(Hx[np.ix_(q,q)])[0],'K-G: min %.4f max %.3f'%(e[0],e[-1]));ok&=e[0]>-1e-3
    return ok
if __name__=='__main__':
    v0=pickle.load(open('optnf_c1.pkl','rb'))['bv'];v=np.r_[v0[:12],.9,0.]
    for nm,ys in (('18 knots',None),('45 knots',np.geomspace(.02,30,45))):
        s=build(v,ys=ys);s.t0=.0;b=maxmargin(s,15);R=b[1][None,:]-b[1][:,None];print(nm,'margin %.4f'%b[0]);print(nm,'PASS' if check(s,R,nm) else 'FAIL',flush=True)
