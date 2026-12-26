import pickle,numpy as np,rx,cz
from rx import *
rx.CRU=2;rx.SPH=1;D=pickle.load(open('datl.pkl','rb'));T=CT(D)
print(cz.ric(T,2.15,13,0,None,dw=-.02)[:2]);print(cz.ric(T,5.3,13,0,D['FLD'][5.3],dw=-.02)[:2])
