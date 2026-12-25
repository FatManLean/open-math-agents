import ns4,sys
from ns4 import *
st=pickle.load(open(sys.argv[1],'rb'));v,T=st['v'],st['T'];t0=float(sys.argv[2])
for k2,x in eval(sys.argv[3]):
    ns4.gain.__defaults__=(k2,x);T2,r,s=inner(v,T,t0,50,2);print('t0',t0,'k2',k2,'x',x,'g %.4f'%ns4.gain(s.g.A)[0],'f %.4f'%r[0],r[2].get('raw'),r[2].get('low'),{k:q for k,q in r[2].get('q',{}).items() if q>.001},flush=True)
