import sys,io,contextlib
from gen import *
D=pickle.load(open('datm.pkl','rb'));F=Funs(D)
def ok(y,L,**k):
    with contextlib.redirect_stdout(io.StringIO()), np.errstate(all='ignore'):
        r=k.pop('res');o=run(F,y,L,0,3,2,sub=5,verb=0,res=r,**k)
    return o is not None and max(a[8] for a in o[0])<150
def tm(y,L,**k):
    r0=k.pop('res',dict(dw=0,dh=0,dchi=0,ds=0));lo,hi=-.004,.006
    for _ in range(6):
        t=(lo+hi)/2;lo,hi=(t,hi) if ok(y,L,res=dict(r0,dw=t),**k) else (lo,t)
    return lo

A=(.15,.08,.04,.02,.01,.005,.002);B=A[:-1]+(.0025,.00125,.0006);C=B+(.0003,.00015);E=(.15,.11,.08,.055,.04,.028,.02,.014,.01,.007,.005,.0035,.0025,.0017,.0012,.0008,.0005)
for y,L in ((2.6,13),(3.7,13)):
    print(y,*['%s %.4f'%(n,tm(y,L,near=N)) for n,N in (('A',A),('B',B),('C',C),('E',E))],flush=True)
