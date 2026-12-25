from pi3 import *
h=NF2(4,(7,7,6,5,4),(.27,30),ext=(.12,60,6));h.fitW();h.mix={(1,0):'m0',(0,0):'zero'};h.full=1
for t in (.003,.02):
    for nP in ((0,)*5,(1,0,0,0,0),(1,1,0,0,0),(2,2,0,0,0),(3,3,0,0,0),(4,4,0,0,0)): print('t',t,nP,h.ev2(w,eps,t,th,nP),flush=True)
