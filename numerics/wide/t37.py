import rx;from rx import *;from fyl import *
D=pickle.load(open('datg.pkl','rb'));T=CT(D);rx.CRU=1
for m in (1,2):
    for L in (2,3,4,6,8,13):
        print('m',m,'L',L,[round(tmax(T,YS[i],L,m,D['FLD'].get(YS[i]),it=6,EXL=1,lo=-.2,hi=.2),3) for i in (4,8,12,14,16,18,19,20,22,24,26)],flush=True)
