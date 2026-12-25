import sys
from pi2 import *
st=pickle.load(open('snap_b1.pkl','rb'));v=st['bv'];w=np.zeros(14);w[:6]=v[:6];w[6]=v[6];w[7]=np.log(2e-4);w[9:14]=v[7:12];th=.05+.25/(1+np.exp(-v[12]));eps=np.exp(v[13])
# basis: first the Pi functions (geometric nP), then a general geometric set : emulate by choosing geometric sets that contain the Pi exponents first
if __name__=="__main__":
  for nb,rg,nP,ts in eval(sys.argv[1]):
      h=NF2(4,nb,rg,ext=(.12,60,6));h.fitW();h.mix={(1,0):'m0',(0,0):'zero'}
      print('basis exps?',getattr(h.A,'zB',None) is not None)
      for t in ts: print('trial basis',nb,rg,'Pi',nP,'t',t,h.ev2(w,eps,t,th,nP),flush=True)
