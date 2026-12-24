import numpy as np,time
from hf import *
edges=[0,.06,.18,.45,1.0,1.9,3.2,5,7.5,11,16,24,34]
def guess(a,shells):
    C=np.zeros((2*a.nb,len(shells)))
    for j,(sg,l,m,n) in enumerate(shells): C[sg*a.nb+a.lm.index((l,m))*a.nr+n,j]=1
    return C
def core(ns,np_): return [(sg,0,0,n) for sg in(0,1) for n in range(ns)]+[(sg,1,m,n) for sg in(0,1) for n in range(np_) for m in(-1,0,1)]
def up(n,ms): return [(0,1,m,n) for m in ms]
def dn(n,ms): return [(1,1,m,n) for m in ms]
A=(-1,0,1)
cases={'C':(6,core(2,0)+up(0,(-1,1)),core(2,0)+up(0,A),0),
 'N':(7,core(2,0)+up(0,A),core(2,0)+up(0,A)+dn(0,(0,)),0),
 'O':(8,core(2,0)+up(0,A)+dn(0,(0,)),core(2,0)+up(0,A)+dn(0,(-1,1)),0),
 'F':(9,core(2,0)+up(0,A)+dn(0,(-1,1)),core(2,1),0),
 'Si':(14,core(3,1)+up(1,(-1,1)),core(3,1)+up(1,A),0),
 'P':(15,core(3,1)+up(1,A),core(3,1)+up(1,A)+dn(1,(0,)),0),
 'S':(16,core(3,1)+up(1,A)+dn(1,(0,)),core(3,1)+up(1,A)+dn(1,(-1,1)),0),
 'Cl':(17,core(3,1)+up(1,A)+dn(1,(-1,1)),core(3,2),0)}
import sys
for nm in sys.argv[1:]:
    Z,n0,n1,_=cases[nm]; res=[]
    for sh in (n0,n1):
        t=time.time(); a=Atom(Z,edges,n=11,lmax=2,nr=16,vref=screened(Z,Z),zr=[(0.35,3.0*Z),(0.3,2.0*Z),(0.4,1.2*Z)])
        E,C,F,e=a.scf(guess(a,sh),it=120); no=len(sh); res.append(E)
        print(nm,no,round(E,6),'%.1e'%e,'HOMO/LUMO',a.ev[no-1].round(4),a.ev[no].round(4),round(time.time()-t,1),flush=True)
    print('   ',nm,'HF E(N-1)-E(N) =',round(res[0]-res[1],5),'relative %.2e'%((res[0]-res[1])/abs(res[0])),flush=True)
