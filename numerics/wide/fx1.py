import sys;sys.argv=['x','gwo_a.pkl','0']
from gwo import *
from fx0 import *
q=pickle.load(open('gwo_a.pkl','rb'));setup(q['v']);A=WW.k.g.A;rn=np.r_[0,A.r];S1,S2,p=[np.r_[0,f/A.sw] for f in (A.S[:,0],A.S[:,1],A.p)];pickle.dump(dict(r=rn,s1=S1,s2=S2,p=p,EP=A.EP,eps=A.eps,gap0=WW.gap0),open('porb.pkl','wb'))
import itertools
def best(u,cands,k):
    out=[]
    for b in itertools.combinations(cands,k):
        c,e,_=fit(rn,u,b);out.append((e,np.abs(c).max(),b,c))
    return sorted(out,key=lambda z:z[0])[:4]
z4=lambda a:[x/4 for x in a]
print('2p 3 terms');[print('  %.2e'%o[0],o[2],o[3].round(4)) for o in best(p,[(2,z) for z in z4((4,5,6,7,8,9,10,12,14,16,18,20,24,28,32,40))],3)]
print('2p 4 terms');[print('  %.2e'%o[0],o[2],o[3].round(4)) for o in best(p,[(2,z) for z in z4((4,5,6,7,8,9,10,12,14,16,18,20,24,28,32,40))],4)]
