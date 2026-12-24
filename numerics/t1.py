import numpy as np,time
from hf import *
edges=[0,.15,.45,1.0,1.9,3.2,5,7.5,11,16,24,34]
def guess(a,shells):  # shells: list of (sigma,l,m,n)
    C=np.zeros((2*a.nb,len(shells)))
    for j,(sg,l,m,n) in enumerate(shells): C[sg*a.nb+a.lm.index((l,m))*a.nr+n,j]=1
    return C
s12=[(sg,0,0,n) for sg in(0,1) for n in(0,1)]
p=lambda sg:[(sg,1,m,0) for m in(-1,0,1)]
t=time.time()
a=Atom(9,edges,n=11,lmax=1,nr=14,vref=screened(9,9))
E,C,F,e=a.scf(guess(a,s12+p(0)+p(1))); print('F- closed',E,e,a.ev[:12],time.time()-t)
for lm,nr in((1,14),(2,13),(3,12)):
    a=Atom(9,edges,n=11,lmax=lm,nr=nr,vref=screened(9,9))
    E,C,F,e=a.scf(guess(a,s12+p(0)+p(1)[:1]+p(1)[2:])); print('F UHF lmax',lm,E,e,a.ev[:12],time.time()-t)
