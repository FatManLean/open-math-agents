import numpy as np, scipy.linalg as sl, scipy.optimize as so
from fractions import Fraction as Q
from cert import energies
from math import factorial as f
def I(n,a): return f(n)/a**(n+1)
def inc(p,a,q,b): return sum(f(q)/f(j)/b**(q-j+1)*I(p+j,a+b) for j in range(q+1))
def Rk(k,n1,a,n2,b): return inc(n1+k,a,n2-k-1,b)+inc(n2+k,b,n1-k-1,a)
def mats(sb,pb,Z=9):
    def one(b,l):
        m=len(b);S=np.zeros((m,m));h=S.copy()
        for i,(n,a) in enumerate(b):
            for j,(k,c) in enumerate(b):
                S[i,j]=I(n+k+2,a+c);t=c*a*I(n+k+2,a+c)
                if n:t-=n*c*I(n+k+1,a+c)
                if k:t-=k*a*I(n+k+1,a+c)
                if n and k:t+=n*k*I(n+k,a+c)
                h[i,j]=t/2+l*(l+1)/2*I(n+k,a+c)-Z*I(n+k+1,a+c)
        return S,h
    def four(k,b1,b2,b3,b4):
        return np.array([[[[Rk(k,x[0]+y[0]+2,x[1]+y[1],z[0]+w[0]+2,z[1]+w[1]) for w in b4] for z in b3] for y in b2] for x in b1])
    return one(sb,0),one(pb,1),four(0,sb,sb,sb,sb),four(0,sb,sb,pb,pb),four(0,pb,pb,pb,pb),four(2,pb,pb,pb,pb),four(1,sb,pb,sb,pb)
def scf(sb,pb,mode='anion',it=200):
    (Ss,hs),(Sp,hp),ss,sp,p0,p2,x1=mats(sb,pb)
    e,cs=sl.eigh(hs,Ss);cs=cs[:,:2];e,cp=sl.eigh(hp,Sp);cp=cp[:,:1]
    a,b=(1,1) if mode=='anion' else (5/6,4/5)
    Ds=cs@cs.T;Dp=cp@cp.T
    for k in range(it):
        G=lambda t,D:np.einsum('ijkl,kl',t,D); Kq=lambda t,D:np.einsum('ikjl,kl',t,D)
        J_s=2*G(ss,Ds);J_p=np.einsum('ijkl,ij->kl',sp,Ds)*2
        Fs=hs+J_s+6*a*G(sp,Dp)-Kq(ss,Ds)-a*Kq(x1,Dp)
        def Fpp(o): return hp+J_p+6*o*G(p0,Dp)-np.einsum('kilj,kl->ij',x1,Ds)/3-o*(Kq(p0,Dp)+.4*Kq(p2,Dp))
        Fp=Fpp(b); es,U=sl.eigh(Fs,Ss);ep,V=sl.eigh(Fp,Sp)
        nDs=U[:,:2]@U[:,:2].T;nDp=V[:,:1]@V[:,:1].T;d=abs(nDs-Ds).max()/abs(Ds).max()+abs(nDp-Dp).max()/abs(Dp).max()
        Ds=.5*Ds+.5*nDs;Dp=.5*Dp+.5*nDp
        if d<1e-11:break
    F0=np.einsum('ij,ijkl,kl',Dp,p0,Dp);F2=np.einsum('ij,ijkl,kl',Dp,p2,Dp)
    J0=np.einsum('ij,ijkl,kl',Ds,ss,Ds);Jsp=np.einsum('ij,ijkl,kl',Ds,sp,Dp);K0=np.einsum('ij,ikjl,kl',Ds,ss,Ds);K1=np.einsum('ij,ikjl,kl',Ds,x1,Dp)
    E=2*np.sum(Ds*hs)+6*np.sum(Dp*hp)+(4*J0+24*Jsp+36*F0)/2-K0-2*K1-3*F0-1.2*F2
    eps=np.sum(Dp*hp)+2*Jsp+6*F0-K1/3-F0-.4*F2
    return E,eps,U[:,:2],V[:,0]
def run(mode,ns,x0):
    typ=[(0,),(0,),(1,),(1,),(1,)]
    def split(x): z=np.exp(x); return [(n,v) for (n,),v in zip(typ[:ns],z[:ns])],[(1,v) for v in z[ns:]]
    def obj(x):
        try: E,eps,_,_=scf(*split(x),mode=mode); return E if mode=='anion' else E-eps
        except Exception: return 0
    x=np.log(x0)
    for _ in range(3): r=so.minimize(obj,x,method='Nelder-Mead',options=dict(maxiter=700,xatol=1e-4,fatol=1e-8)); x=r.x
    return split(x),r.fun
def certify(mode,x0,ns=5):
    (sb,pb),fun=run(mode,ns,x0); sb=[(n,round(v,2)) for n,v in sb]; pb=[(n,round(v,2)) for n,v in pb]
    E,eps,U,V=scf(sb,pb,mode=mode); print(mode,'float',E,eps,'E-eps',E-eps,sb,pb)
    U=U/abs(U).max(0);V=V/abs(V).max()
    q=lambda v,d=6:Q(round(v*10**d),10**d); r2=lambda v:Q(round(v*100),100)
    cs=[[q(U[i,j]) for i in range(len(sb))] for j in range(2)];cp=[q(v) for v in V]
    Ee,ee=energies(9,[(n,r2(z)) for n,z in sb],[(n,r2(z)) for n,z in pb],cs,cp)
    print('  exact E(P)  =',float(Ee),' eps_2p =',float(ee),' E(P)-eps =',float(Ee-ee)); print('  cs',[[str(c) for c in r] for r in cs]);print('  cp',[str(c) for c in cp])
    return Ee,ee,sb,pb,cs,cp
if __name__=='__main__':
    import pickle
    A=certify('anion',[8.3,14,2.0,3.2,5.5,0.95,1.8,3.4,7.2])
    N=certify('neutral',[8.3,14,2.2,3.4,5.5,1.3,2.2,4.0,8.0])
    pickle.dump((A,N),open('cert.pkl','wb'))
    lo=Q(99459,1000); print('certified E(F-) <= -99.459 :',A[0]<=-lo,'; exact gap frozen-hole minus anion =',float((N[0]-N[1])-A[0]), (N[0]-N[1])-A[0]>=Q(1,20))
