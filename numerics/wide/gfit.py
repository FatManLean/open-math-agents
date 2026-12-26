"""smooth fit of g_1s,g_2s ; modulo P (the P-P block is fixed separately)"""
import numpy as np,pickle
from fx0 import *;import sto
r,w,gi=pickle.load(open('gi.pkl','rb'));k=(r>.085)&(r<12);s1,s2,p=sto.orb(r[k]);W=np.sqrt(w[k]/(1+1/r[k]**2))
cand=[(m,z) for m in (1,2,3) for z in (.5,.75,1,1.5,2.25,3.5,5,8,11.5,16)];F=np.array([r[k]**m*np.exp(-z*r[k]) for m,z in cand]).T;P=np.array([s1,s2]).T;T=gi[:,k].T
def res(sel):
    A=np.c_[P,F[:,sel]]*W[:,None];n=np.linalg.norm(A,axis=0);c=np.linalg.lstsq(A/n,T*W[:,None],rcond=1e-10)[0]/n[:,None];return np.linalg.norm(T*W[:,None]-(A@c),axis=0),c
sel=[]
for q in range(14):
    b=min(((np.linalg.norm(res(sel+[j])[0]*[1,2]),j) for j in range(len(cand)) if j not in sel));sel.append(b[1]);print(q+1,cand[b[1]],res(sel)[0].round(5),'of',np.linalg.norm(T*W[:,None],axis=0).round(3))
