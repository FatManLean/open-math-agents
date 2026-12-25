from ns2 import *
import ns2
v0=pickle.load(open('ns2_a.pkl','rb'))['bv']
for fac,kx,ph in ((1.,2e-4,1.),(1.,2e-4,.3),(.5,.1,.3),(.5,.2,.3),(.3,.15,.3),(.3,.3,.3),(0.,.15,.3),(0.,.3,.3),(0.,.3,0.),(0.,.3,1.)):
    v=np.r_[v0[:7],v0[7:12]*ph,v0[12:14],fac,np.log(kx)];ns2.ST['T']=None;ns2.ST['b']=-9;t=time.time();f,o=fitness(v,40,.01,2);print('fac',fac,'kx',kx,'phi*',ph,'%.4f'%f,o.get('margin'),{k:round(float(x),4) for k,x in o.get('low',{}).items()},round(time.time()-t,1),flush=True)
