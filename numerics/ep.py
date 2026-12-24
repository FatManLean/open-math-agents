from fractions import Fraction as Q
from math import factorial as f
# exponential polynomials: list of (coef, power, exponent)
def mul(a,b): return [(x[0]*y[0],x[1]+y[1],x[2]+y[2]) for x in a for y in b]
def sq(a): # combine like terms
    d={}
    for c,n,z in mul(a,a): d[(n,z)]=d.get((n,z),0)+c
    return [(c,n,z) for (n,z),c in d.items()]
def comb(a):
    d={}
    for c,n,z in a: d[(n,z)]=d.get((n,z),0)+c
    return [(c,n,z) for (n,z),c in d.items()]
def sc(k,a): return [(k*c,n,z) for c,n,z in a]
def sh(j,a): return [(c,n+j,z) for c,n,z in a]
def der(a): return [(-c*z,n,z) for c,n,z in a]+[(c*n,n-1,z) for c,n,z in a if n]
def I(a): return sum(c*Q(f(n))/z**(n+1) for c,n,z in a)
def Rk1(k,m,a,n,b):
    N=n+k;M=n-k-1;p=m-k-1
    r=Q(f(N))/b**(N+1)*Q(f(p))/a**(p+1)
    r-=sum(Q(f(N),f(j))/b**(N-j+1)*Q(f(p+j))/(a+b)**(p+j+1) for j in range(N+1))
    r+=sum(Q(f(M),f(j))/b**(M-j+1)*Q(f(m+k+j))/(a+b)**(m+k+j+1) for j in range(M+1))
    return r
def Rk(k,A,B): return sum(x[0]*y[0]*Rk1(k,x[1],x[2],y[1],y[2]) for x in A for y in B)
def energy(s1,s2,p):
    N1,N2,Np=I(sh(2,sq(s1))),I(sh(2,sq(s2))),I(sh(4,sq(p)))/3
    assert I(sh(2,mul(s1,s2)))==0
    one=0
    for s,N in ((s1,N1),(s2,N2)): one+=(I(sh(2,sq(der(s))))/2-9*I(sh(1,sq(s))))/N
    one+=((3*I(sh(2,sq(p)))+2*I(sh(3,mul(p,der(p))))+I(sh(4,sq(der(p)))))/2-9*I(sh(3,sq(p))))/Np
    s=lambda j,a:sh(j,comb(a))
    rho=s(2,sc(1/N1,sq(s1))+sc(1/N2,sq(s2))+sc(1/Np,sh(2,sq(p))))
    J=Rk(0,rho,rho)
    K=Rk(0,s(2,sq(s1)),s(2,sq(s1)))/N1**2+Rk(0,s(2,sq(s2)),s(2,sq(s2)))/N2**2+2*Rk(0,s(2,mul(s1,s2)),s(2,mul(s1,s2)))/(N1*N2)
    for u,N in ((s1,N1),(s2,N2)): q=s(3,mul(u,p));K+=Q(2,3)*Rk(1,q,q)/(N*Np)
    q=s(4,sq(p));K+=(Rk(0,q,q)/3+Q(2,15)*Rk(2,q,q))/Np**2
    return 2*one+2*J-K,(N1,N2,Np)
if __name__=='__main__':
    import opt,time,numpy as np
    from itertools import product
    def go(zs,ps,d):
        E,eps,U,V=opt.scf([(0,float(z)) for z in zs],[(1,float(z)) for z in ps],mode='anion')
        U=U/abs(U).max(0);V=V/abs(V).max();q=lambda v:Q(round(v*10**d),10**d)
        s1=[(q(U[i,0]),0,z) for i,z in enumerate(zs)];s2=[(q(U[i,1]),0,z) for i,z in enumerate(zs)];p=[(q(v),0,z) for v,z in zip(V,ps)]
        # exact orthogonality: solve for one coefficient of s2
        i0=int(np.argmax([abs(float(c)) for c,_,_ in s2]))
        g=lambda a,b:2*sum(x[0]*y[0]/(x[2]+y[2])**3 for x in a for y in b)
        rest=[x for i,x in enumerate(s2) if i!=i0];c=-g(s1,rest)/g(s1,[(Q(1),0,zs[i0])]);s2[i0]=(c,0,zs[i0])
        return s1,s2,p,E
    for lab,zs,ps in (('2dec',[Q(137,100),Q(206,100),Q(566,100),Q(854,100),Q(1444,100)],[Q(99,100),Q(2),Q(388,100),Q(812,100)]),
                      ('1/10',[Q(14,10),Q(21,10),Q(57,10),Q(85,10),Q(144,10)],[Q(1),Q(2),Q(39,10),Q(81,10)]),
                      ('1/2',[Q(3,2),Q(5,2),Q(11,2),Q(17,2),Q(29,2)],[Q(1),Q(2),Q(4),Q(8)])):
        for d in (4,5):
            s1,s2,p,E=go(zs,ps,d);t=time.time();e,N=energy(s1,s2,p);print(lab,d,'float',round(E,6),'exact',float(e),'ok',e<=Q(-994593,10000),'digits',len(str(e.numerator)),round(time.time()-t,2),'s')
            if d==4: print([str(c) for c,_,_ in s1],[str(c) for c,_,_ in s2][:5],[str(c) for c,_,_ in p])
