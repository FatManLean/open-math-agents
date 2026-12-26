from rx import *;from fyl import *
from multiprocessing import Pool
D=pickle.load(open(sys.argv[1],'rb'));T=CT(D)
def f(a):
    y,m=a;k=dict(nst=9000 if y>14 else 2400);r=ric(T,y,LYF(y),m,.002,D['FLD'].get(y),**k);return y,m,bool(r[0]),None if r[0] else r[1]
if __name__=='__main__':
    o=[f((y,m)) for y in YS[int(sys.argv[2]):int(sys.argv[3])] for m in (0,1,2,3)];print('failures:',[a for a in o if not a[2]]);print('tested',len(o))
