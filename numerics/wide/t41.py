from fx0 import *
import sto,itertools
d=pickle.load(open('porb.pkl','rb'));rn=d['r'];w=np.sqrt(WG*(1+1/(RG+.05)))
def cf(SB,un,cusp=True):
    c,_,f=fit(rn,un,SB);A=np.array([RG**n*np.exp(-z*RG) for n,z in SB]).T;b=np.array([z-9. if n==1 else -1. if n==2 else 0. for n,z in SB]);k=len(SB)
    if cusp: Aw=A*w[:,None];s=np.linalg.norm(Aw,axis=0);As=Aw/s;K=np.block([[2*As.T@As,(b/s)[:,None]],[(b/s)[None],np.zeros((1,1))]]);c=np.linalg.lstsq(K,np.r_[2*As.T@(f*w),0.],rcond=1e-14)[0][:k]/s
    e=A@c-f;return np.sqrt((e**2*w**2).sum()),c
print('old',cf([(1,9.5),(2,2.25),(2,3.5),(2,8.)],d['s1'],False)[0],cf([(1,9.5),(2,2.25),(2,3.5),(2,8.)],d['s2'],False)[0],'constrained',cf([(1,9.5),(2,2.25),(2,3.5),(2,8.)],d['s1'])[0])
o=[]
for z1 in (8.5,9.,9.5,10.,11.,12.):
    for z4 in (5.,6.,7.,8.,9.):
        for z5 in ((2,10.),(2,12.),(2,14.),(3,8.),(3,10.),(3,12.),(3,14.),(1,14.),(1,16.)):
            SB=[(1,z1),(2,2.25),(2,3.5),(2,z4),z5];o.append((np.hypot(cf(SB,d['s1'])[0],cf(SB,d['s2'])[0]),SB))
o.sort(key=lambda t:t[0])
for a in o[:6]: print(a, cf(a[1],d['s1'])[1].round(3),cf(a[1],d['s2'])[1].round(3))
