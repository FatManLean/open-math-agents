import scipy.optimize as so
from pf1 import *
A,Ct,C,o=load(sys.argv[3],int(sys.argv[1]),int(sys.argv[2]));print(json.dumps(o['eig']),o['cost']);no=A.no;lm=A.lmax
rm=[np.ones(len(c),bool) for c in C];rm[0][no[0]-1]=0;rm[1][no[1]-1]=0;js,jp=no[0]-1,no[1]-1;P0=Ct.P['0']
nz=lambda f:f/f.sum();r=A.r;p2=A.p**2;s2=A.S[:,-1]**2;D=[p2,s2,nz(p2*r*r),nz(p2/r),nz(p2*r**4)];Y=[A.Y(0,f) for f in D];DD=np.array([[f@y for y in Y] for f in D])
def shift(G,w):
    ph=sum(a*y for a,y in zip(w,Y));d=w@DD@w;out=[]
    for l in range(lm+1): f=(A.bas[l]*ph[:,None]).T@A.bas[l];out.append(Kc[l]-f@G[l]-G[l]@f+d*G[l])
    return out
pre={}
for k,P in Ct.P.items():
    n=len(P.W);vv=np.zeros(n,bool);rr=np.zeros(n,bool)
    for i,(a,c) in enumerate(P.ch):
        ra,rc=rm[a],rm[c];s=slice(P.off[i],P.off[i+1]);vv[s]=((~ra)[:,None]&(~rc)[None]).ravel();rr[s]=(ra[:,None]&rc[None]).ravel()
    pre[k]=(~(vv|rr),P.one(C)-P.W)
def bound(w,ratio,G2,parts=False):
    K2=shift(G2,w);r=[]
    for k,P in Ct.P.items():
        m,H0=pre[k];add=np.zeros_like(H0)
        for i,(a,c) in enumerate(P.ch):
            s=slice(P.off[i],P.off[i+1]);qa=np.where(rm[a],0,1/(ratio if a==0 else 1.));qc=np.where(rm[c],0,1/(ratio if c==0 else 1.));add[s,s]=2*(np.kron(np.diag(qa),K2[c])+np.kron(K2[a],np.diag(qc)))
        r.append(float(np.linalg.eigvalsh((H0-add)[np.ix_(m,m)])[0]))
    return r if parts else min(r)
for ratio in (.4,.8,1.3,2.):
    Q=[np.zeros_like(c) for c in C];Q[0][js,js]=ratio;Q[1][jp,jp]=1.;KQ=Kop(A,Q);G2,e=solveT(A,P0,C,KQ,rm);Kc=Kop(A,G2)
    res=so.minimize(lambda w:-bound(w,ratio,G2),np.array([.8,0,0,0,0.]),method='Nelder-Mead',options=dict(maxiter=250));w=res.x
    print('ratio',ratio,'w',w.round(2),'M after shifted PF bound',np.round(bound(w,ratio,G2,True),4),flush=True)
