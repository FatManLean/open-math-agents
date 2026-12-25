import sys
from e1n import *
for fn in sys.argv[1:]:
    st=pickle.load(open(fn,'rb'));v=st['bv'];w=np.zeros(14);w[:6]=v[:6];w[6]=v[6];w[7]=np.log(2e-4);w[9:14]=v[7:12];th=.05+.25/(1+np.exp(-v[12]));eps=np.exp(v[13]);print(fn,'best %.4f'%st['best'],'eta',v[:6].round(3),'mu %.4f'%v[6],'phi',v[7:12].round(3),'th %.3f eps %.4f'%(th,eps))
    base={(1,0):'m0',(0,0):'zero'}
    for nb,rg in (((7,7,6,5,4),(.27,30)),((9,9,8,6,5),(.25,40))):
        h=NF(4,nb,rg,ext=(.12,60,6));h.fitW();h.mix=base
        ex=h.ev(w,0,0,0,False);print('  B',nb,'exact %.4f'%ex[0],ex[1]['sec'],'cost',ex[1]['cost'],'Dc',ex[1]['Dc'])
        for t in (.004,.01,.02):
            o=h.ev(w,eps,t,0.,True,True,th,(.8,.5));print('     t',t,'dual %.4f'%o[0],{k:round(q,3) for k,q in o[1]['sec'].items()},'cost',o[1]['cost'],'h0',o[1]['h0'],flush=True)
