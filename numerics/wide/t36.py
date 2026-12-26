import rx;from rx import *;from fyl import *
D=pickle.load(open('datg.pkl','rb'));T=CT(D)
for nm,EXL,cru in (('base',2,0),('EXL2 1/k(k+1)',2,1),('EXL1 1/k(k+1)',1,1)):
    rx.CRU=cru;print(nm,[round(tmax(T,YS[i],LYF(YS[i]),0,D['FLD'].get(YS[i]),it=7,EXL=EXL),4) for i in (4,8,10,12,14,16,18)],flush=True)
