import ns4,sys
from ns4 import *
st=pickle.load(open(sys.argv[1],'rb'));v,T=st['v'],st['T']
for tail,t0 in ((False,.01),(True,.005),(True,.01)):
    ns4.TAIL=tail;T2,r,s=inner(v,T,t0,50,3);print('tail',tail,'t0',t0,'f %.4f'%r[0],r[2].get('raw'),r[2].get('low'),{k:q for k,q in r[2].get('q',{}).items() if q>.001},flush=True)
    if r[0]>-1: T=T2;pickle.dump(dict(v=v,T=T,f=r[0],t0=t0),open('tl_%d.pkl'%tail,'wb'))
