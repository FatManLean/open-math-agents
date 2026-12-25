import pickle,time,sys
import cv as B
from cv import *
v=pickle.load(open('bv_Cl_b7.pkl','rb'))['bv']
for hm in (1,0):
    B.HM=hm
    for lm,nb,nB in ((4,9,(6,)*5),(4,12,(8,)*5),(5,11,(8,)*5+(0,))):
        S=AV('Cl',lm,nb,nB);best=None
        for c0 in (0.,-.02,-.04):
            for lw in (.08,.12,.17,.25,.35):
                w=v.copy();w[17:]+=c0;w[16]=np.log(lw)+1.5;e=S.ev(w,True)
                if best is None or e[0]>best[0]: best=(e[0],(c0,lw),e[1])
        print('HM',hm,lm,nb,nB,'score %.4f'%best[0],best[1],{k:best[2].get(k) for k in ('pf','lam0','sec','cost','allowed')},flush=True)
