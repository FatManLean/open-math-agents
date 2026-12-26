import rx;from rx import *;from fyl import *
D=pickle.load(open('datl.pkl','rb'));T=CT(D)
for nm,sp,dL in (('3D tail',0,0),('sphere tail',1,0),('sphere tail L+2',1,2)):
    rx.SPH=sp;print(nm,[round(tmax(T,YS[i],LYF(YS[i])+dL,0,D['FLD'].get(YS[i]),it=8,lo=-.03,hi=.05,nst=2400 if YS[i]<14 else 9000),4) for i in (2,4,6,8,10,12,14,16,18,19,20,21,22,23,24)],flush=True)
