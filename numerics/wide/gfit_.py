"""initial g_1s,g_2s in the span of the given functions (and P)"""
import numpy as np,pickle
import sto
def g0(cand):
    r,w,gi=pickle.load(open('/home/claude/hfion/wide/gi.pkl','rb'));k=(r>.085)&(r<12);s1,s2,p=sto.orb(r[k]);W=np.sqrt(w[k]/(1+1/r[k]**2));F=np.array([r[k]**m*np.exp(-z*r[k]) for m,z in cand]).T;P=np.array([s1,s2]).T;T=gi[:,k].T;A=np.c_[P,F]*W[:,None];n=np.linalg.norm(A,axis=0);c=np.linalg.lstsq(A/n,T*W[:,None],rcond=1e-9)[0]/n[:,None];c=c[2:]
    return [(lambda r,a=a:sum(ci*r**m*np.exp(-z*r) for ci,(m,z) in zip(c[:,a],cand))) for a in (0,1)]
