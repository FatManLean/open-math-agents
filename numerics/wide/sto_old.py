"""the explicit orbitals: reduced radial functions sum c r^n exp(-z r), exponents in Z/4"""
from fx0 import *
SB=[(1,9.5),(2,2.25),(2,3.5),(2,8.)];PB=[(2,1.5),(2,2.25),(2,4.),(2,8.)]
def coeffs(dig=4):
    d=pickle.load(open('/home/claude/hfion/wide/porb.pkl','rb'));rn=d['r'];c1=fit(rn,d['s1'],SB)[0];c2=fit(rn,d['s2'],SB)[0];cp=fit(rn,d['p'],PB)[0]
    return np.round(-c1,dig),np.round(c2,dig),np.round(-cp,dig)
def orb(r):
    """orthonormal s1,s2,p on r (Gram-Schmidt with exact overlap by quadrature)"""
    c1,c2,cp=coeffs();f=lambda c,B,x:sum(a*x**n*np.exp(-z*x) for a,(n,z) in zip(c,B));q=lambda a,b:(a*b*WG).sum();s1,s2,p=f(c1,SB,RG),f(c2,SB,RG),f(cp,PB,RG);n1=np.sqrt(q(s1,s1));al=q(s1,s2)/n1**2;n2=np.sqrt(q(s2-al*s1,s2-al*s1));n3=np.sqrt(q(p,p));return f(c1,SB,r)/n1,(f(c2,SB,r)-al*f(c1,SB,r))/n2,f(cp,PB,r)/n3
def hook(s):
    a,b,p=orb(s.r);S=np.array([a*s.sw,b*s.sw]).T;S=np.linalg.qr(S)[0]*np.sign(np.diag(np.linalg.qr(S)[1]));P=(p*s.sw)[:,None];return S,P/np.linalg.norm(P)
