import sys,pickle,time,numpy as np
import bv as B
from bv import *
v=pickle.load(open('bv_Cl_b7.pkl','rb'))['bv']
for lm,nb,nB in ((4,9,(7,)*5),(4,12,(9,)*5),(4,12,(7,)*5),(5,11,(8,)*5+(0,)),(5,11,(8,)*6)):
    t=time.time()
    S=AV('Cl',lm,nb,nB);best=None
    for c0 in (0.,-.01,-.02,-.035):
        w=v.copy();w[17:]+=c0;e=S.ev(w,True)
        if best is None or e[0]>best[0]: best=(e[0],c0,e[1])
    print(lm,nb,nB,[b.shape[1] for b in S.S.A.bas],'score %.4f'%best[0],best[1],{k:best[2].get(k) for k in ('pf','lam0','sec','cost','allowed')},round(time.time()-t),flush=True)
