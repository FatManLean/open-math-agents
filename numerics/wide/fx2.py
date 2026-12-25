from fx0 import *
import itertools
d=pickle.load(open('porb.pkl','rb'));rn=d['r'];z4=lambda a:[x/4 for x in a]
def both(b): r=[fit(rn,d[s],b) for s in ('s1','s2')];return max(x[1] for x in r),[x[0] for x in r]
c1=[(1,z) for z in z4((32,34,36,38,40,44,48,56))];c2=[(2,z) for z in z4((5,6,7,8,9,10,12,14,16,20,24,32))]
for k1,k2 in ((1,3),(1,4),(2,3),(2,4)):
    out=[]
    for a in itertools.combinations(c1,k1):
        for b in itertools.combinations(c2,k2): e,c=both(a+b);out.append((e,a+b,c))
    out.sort(key=lambda z:z[0]);print(k1,k2,[('%.1e'%o[0],o[1]) for o in out[:3]]);print('   ',out[0][2][0].round(4),out[0][2][1].round(4))
