"""Condition (S') : gg-QQ exchange coupling dropped (X(A,B)>=0) and 1/|x-y| replaced by K_x+K_y on Q'xQ',
Q' = complement of P and of a few explicit orbitals.   python3 scan2.py thetas phis t0 mu0 seconds"""
from s7lib import *
from s5lib import Kbas
import time,sys,json
exec("def hsamples"+open('s7.py').read().split("def hsamples")[1].split("print('check")[0])
rng=np.random.default_rng(7);V=R.Y0
KP=(.02,1.,4,1);ka=lambda r:KP[0]+(KP[1]-KP[0])*r/(r+KP[2]);kd=lambda r:(KP[1]-KP[0])*KP[2]/(r+KP[2])**2
K=Kbas(R,ka,kd);EX=(8,8,7,6,5,4,4)+(3,)*10;no=(2,1)+(0,)*10
SECT={'0':(0,0),'1n':(1,0),'1u':(1,1),'2':(2,0)}
Pd={k:Pair(R,*[v[0]],par=v[1]) for k,v in SECT.items()};W0={k:P.W.copy() for k,P in Pd.items()}
def modify(C0):
    """returns modified interaction matrices for the given diagonal data C0"""
    B=[]
    for l in range(R.lmax+1):
        n=no[l];e,u=np.linalg.eigh((C0[l]-K[l])[n:,n:]);X=np.zeros((len(C0[l]),)*2);v=u[:,EX[l]:];X[n:,n:]=v@v.T;B.append(X)   # projector on Q'
    out={}
    for k,P in Pd.items():
        W=W0[k].copy();g=[];q=[]
        for a,b in P.ch:
            A=np.arange(len(C0[a]));D=np.arange(len(C0[b]));g.append(((A[:,None]<no[a])&(D[None]<no[b])).ravel());q.append(((A[:,None]>=no[a])&(D[None]>=no[b])).ravel())
        g=np.concatenate(g);q=np.concatenate(q);W[np.ix_(g,q)]=0;W[np.ix_(q,g)]=0
        n=len(W);QQ=np.zeros((n,n));KM=np.zeros((n,n))
        for i,(a,b) in enumerate(P.ch):
            o=slice(P.off[i],P.off[i+1]);QQ[o,o]=np.kron(B[a],B[b]);KM[o,o]=np.kron(B[a]@K[a]@B[a],B[b])+np.kron(B[a],B[b]@K[b]@B[b])
        out[k]=W-QQ@W@QQ+KM
    return out,B
def numin(th,phi,cs0,cp0,t,mu,n):
    if th==0: return 0.
    b=min(nu_of(h,cs0,cp0,t,mu,V) for h in hsamples(th,phi,n))
    if n>100:
        f=lambda x:nu_of(mkh(th,phi,(x[:6]+1j*x[6:12]).reshape(3,2),x[12:14]+1j*x[14:16]),cs0,cp0,t,mu,V)
        for h in sorted(hsamples(th,phi,40),key=lambda h:nu_of(h,cs0,cp0,t,mu,V))[:3]:
            x0=np.r_[h[2:].real.ravel(),h[2:].imag.ravel(),(h[0]+h[1]).real,(h[0]+h[1]).imag]+1e-3*rng.normal(size=16);b=min(b,so.minimize(f,x0,method='Powell',options=dict(maxiter=15)).fun)
    return min(b,0)
Z={}
def trial(th,phi,t,mu,full=False):
    C1=Cmat(R,1.,t,mu,V);cp0,cs0=C1[1][0,0],C1[0][:2,:2];nu=numin(th,phi,cs0,cp0,t,mu,300 if full else 20)
    C0=Cth(th,phi,t,mu,V,cp0+nu,cs0+nu*np.eye(2));Wm,B=modify(C0)
    for k in Pd: Pd[k].W=Wm[k]
    C,z=optC([Pd['0']],C0,z0=Z.get('z'),betas=(300,1500) if not full else (300,1500,4000),it=60 if not full else 120);Z['z']=z
    es={k:np.linalg.eigvalsh(P.H(C))[0] for k,P in (Pd.items() if full else [('0',Pd['0'])])};e=min(es.values())
    dl=min(np.linalg.eigvalsh((C0[l]-K[l])[no[l]:,no[l]:])[EX[l]] for l in range(R.lmax+1))
    if e<=0: return e,9,0,nu,dl
    HI={k:np.linalg.inv(P.H(C)) for k,P in Pd.items()}
    for k in Pd: Pd[k].W=W0[k]
    cp=Coup(Pd,C,phi,t,V);cp.HI=HI;c=max(cp.cost(h)[0] for h in hsamples(th,phi,150 if full else 4));return e,c,.5*R.F0*t*t,nu,dl
if __name__=='__main__':
    t0=time.time();x=[float(sys.argv[3]),float(sys.argv[4])];lim=float(sys.argv[5])
    for th in eval(sys.argv[1]):
      for phi in eval(sys.argv[2]):
        al=.05+wh(th,phi);sc=lambda r:r[0] if r[0]<=0 else min(r[0],5*(al-r[1]-r[2]))
        cur=(sc(trial(th,phi,*x)),list(x));st=[.03,.03]
        for it in range(8):
            imp=False
            for d in ((st[0],0),(-st[0],0),(0,st[1]),(0,-st[1])):
                y=[cur[1][0]+d[0],cur[1][1]+d[1]]
                if y[1]<.13 or y[0]<0: continue
                s=sc(trial(th,phi,*y))
                if s>cur[0]+1e-4: cur=(s,y);imp=True;break
            if not imp: st=[a/2 for a in st]
            if st[0]<.005: break
        x=cur[1];r=trial(th,phi,*x,full=True)
        print(json.dumps(dict(th=round(th,3),phi=phi,t=round(x[0],3),mu=round(x[1],3),nu=round(r[3],4),eig=round(float(r[0]),4),DQ=round(float(r[4]),4),coup=round(float(r[1]),4),D=round(r[2],4),total=round(float(r[1]+r[2]),4),allowed=round(al,4),ok=bool(r[0]>0 and r[1]+r[2]<al))),flush=True)
        if time.time()-t0>lim: sys.exit()
