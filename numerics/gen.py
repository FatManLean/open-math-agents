from ep import *
import opt,numpy as np
zs=[Q(14,10),Q(21,10),Q(57,10),Q(85,10),Q(144,10)];ps=[Q(1),Q(2),Q(39,10),Q(81,10)]
s1=[Q(-1,10000),Q(3,5000),Q(129,5000),Q(1),Q(1147,10000)]
s2=[Q(-527,5000),Q(-1601,5000),None,Q(251,2000),Q(379,5000)]
p=[Q(297,10000),Q(307,1000),Q(1),Q(3523,10000)]
# try fewer digits
def tot(s1,s2,p,i0=2):
    g=lambda a,b:2*sum(x[0]*y[0]/(x[2]+y[2])**3 for x in a for y in b)
    S1=[(c,0,z) for c,z in zip(s1,zs)];rest=[(c,0,z) for i,(c,z) in enumerate(zip(s2,zs)) if i!=i0]
    c=-g(S1,rest)/g(S1,[(Q(1),0,zs[i0])]);S2=[(cc if i!=i0 else c,0,z) for i,(cc,z) in enumerate(zip(s2,zs))]
    P=[(c,0,z) for c,z in zip(p,ps)];return S1,S2,P,energy(S1,S2,P)
S1,S2,P,(e,N)=tot(s1,s2,p);print(float(e),e<=Q(-994593,10000))
r=lambda v,d:Q(round(v*10**d),10**d)
a1=[Q(0),Q(0),r(s1[2],3),Q(1),r(s1[4],3)];a2=[r(c,3) if c is not None else None for c in s2];ap=[r(c,3) for c in p]
S1b,S2b,Pb,(eb,Nb)=tot(a1,a2,ap);print('3 digits',float(eb),eb<=Q(-994593,10000),[str(c[0]) for c in S1b],[str(c[0]) for c in S2b],[str(c[0]) for c in Pb])
