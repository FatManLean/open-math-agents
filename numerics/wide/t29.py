from rx import *;from fyl import *
import time
D=pickle.load(open('dat7.pkl','rb'));T=CT(D)
for r0,nst in ((2e-3,1500),(2e-4,2000),(2e-5,2400),(2e-5,4800)):
    print(r0,nst,[round(tmax(T,YS[i],LYF(YS[i]),0,D['FLD'].get(YS[i]),r0=r0,nst=nst,it=7),4) for i in (6,10,14,18,22)],flush=True)
