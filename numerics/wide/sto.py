"""the explicit orbitals: reduced radial functions sum c r^n exp(-z r), exponents in Z/4"""
from fx0 import *
SB=[(1,11.),(2,2.25),(2,3.5),(2,9.),(2,10.)];PB=[(2,1.5),(2,2.25),(2,4.),(2,8.)]
def cfit(rn,un):
    """least squares in H1 with the nuclear cusp condition: the terms r^0 of (-1/2 u'' - 9/r u) cancel"""
    c,_,f=fit(rn,un,SB);w=np.sqrt(WG*(1+1/(RG+.05)));A=np.array([RG**n*np.exp(-z*RG) for n,z in SB]).T*w[:,None];b=np.array([z-9. if n==1 else -1. for n,z in SB]);k=len(SB);n_=np.linalg.norm(A,axis=0);A=A/n_;b=b/n_;K=np.block([[2*A.T@A,b[:,None]],[b[None],np.zeros((1,1))]]);return np.linalg.lstsq(K,np.r_[2*A.T@(f*w),0.],rcond=1e-14)[0][:k]/n_
_CC={}
def coeffs(dig=4):
    if dig in _CC: return _CC[dig]
    d=pickle.load(open('/home/claude/hfion/wide/porb.pkl','rb'));rn=d['r'];c1=-cfit(rn,d['s1']);c2=cfit(rn,d['s2']);cp=-fit(rn,d['p'],PB)[0];c1,c2,cp=[np.round(c,dig) for c in (c1,c2,cp)]
    for c in (c1,c2): c[-1]=np.round((SB[0][1]-9.)*c[0]-c[1:-1].sum(),dig+2)
    _CC[dig]=(c1,c2,cp);return _CC[dig]
def orb(r):
    """orthonormal s1,s2,p on r (Gram-Schmidt with exact overlap by quadrature)"""
    c1,c2,cp=coeffs();f=lambda c,B,x:sum(a*x**n*np.exp(-z*x) for a,(n,z) in zip(c,B));q=lambda a,b:(a*b*WG).sum();s1,s2,p=f(c1,SB,RG),f(c2,SB,RG),f(cp,PB,RG);n1=np.sqrt(q(s1,s1));al=q(s1,s2)/n1**2;n2=np.sqrt(q(s2-al*s1,s2-al*s1));n3=np.sqrt(q(p,p));return f(c1,SB,r)/n1,(f(c2,SB,r)-al*f(c1,SB,r))/n2,f(cp,PB,r)/n3
def hook(s):
    a,b,p=orb(s.r);S=np.array([a*s.sw,b*s.sw]).T;S=np.linalg.qr(S)[0]*np.sign(np.diag(np.linalg.qr(S)[1]));P=(p*s.sw)[:,None];return S,P/np.linalg.norm(P)
