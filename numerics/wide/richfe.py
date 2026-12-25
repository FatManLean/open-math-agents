"""rich.py with finite elements aligned to the knots of the fields"""
from rich import *
from fe import FE
from hf import lobatto
KG=np.array([.03,.07,.14,.25,.4,.6,.85,1.15,1.5,2.,2.7,3.6,5.,7.,10.,15.,25.,45.])
REL2=np.array([.25,.45,.65,.82,.93,1.,1.08,1.22,1.45,1.8,2.4,3.4])
class YB:
    """per-y basis object that mimics 's' for RY/solve_y"""
    def __init__(b,f,y,lm=3,n=5,split=1):
        k=np.sort(np.r_[KG[(KG<.2*y)|(KG>4*y)],REL2*y]);b.y=[y];b.ak=[k];b.lm=lm;ed=np.r_[0,k,k[-1]*1.8]
        if split>1: ed=np.unique(np.concatenate([np.linspace(p,q,split+1) for p,q in zip(ed[:-1],ed[1:])]))
        x,ww,D=lobatto(n);ne=len(ed)-1;N=ne*(n-1)+1;W=np.zeros(N);rq=np.zeros(ne*n);wq=np.zeros(ne*n);I=np.zeros((ne*n,N));G=np.zeros((ne*n,N))
        for e in range(ne): h=(ed[e+1]-ed[e])/2;i=np.arange(n)+e*(n-1);j=np.arange(n)+e*n;W[i]+=h*ww;rq[j]=ed[e]+h*(x+1);wq[j]=h*ww;I[j,i]=1;G[np.ix_(j,i)]=D/h
        rq[0]=1e-7;q=1/np.sqrt(W);rq2=rq.copy();rq2[0]=1.;I=(I*q)[:,1:-1];G=(G*q)[:,1:-1]-I/rq2[:,None];G[0]*=0;G[0]=((D[0]/((ed[1]-ed[0])/2)*q[:n])[None,:]@np.eye(n,N))[0,1:-1]*0  # u/r*r derivative -> 0 at origin
        class QQ: pass
        b.Q=QQ();b.Q.r=rq2.copy();b.Q.r[0]=1e-3;b.Q.w=wq;b.Q.U=[];b.Q.G=[];b.no=[0]*(lm+1);b.g=QQ();b.g.S=QQ();b.g.S.Cm=[]
        for l in range(lm+1):
            P=[I.T@(wq*np.where(rq<f.rm,g(np.minimum(rq,f.rm)),0)) for g in ([f.S,f.S2] if l==0 else [f.p] if l==1 else [])]
            Nl=np.eye(N-2)
            if P: u,_,_=np.linalg.svd(np.array(P).T,full_matrices=True);Nl=u[:,len(P):]
            U=(I@Nl).T;g=(G@Nl).T;b.Q.U.append(U);b.Q.G.append(g);ur=f.U(np.maximum(rq,1e-6));ur[0]=0.;b.g.S.Cm.append(.5*(g*wq)@g.T+(U*((ur+l*(l+1)/(2*b.Q.r**2))*wq))@U.T)
        b.rq=rq
def mkfe(v): s=mkrs(v);return s,FE(s.k)
if __name__=='__main__':
    import sys
    st=pickle.load(open('rnt.pkl','rb'));v=st['v'];s,f=mkfe(v);p=IP(s);X=p.unp(st['x'])
    for y in map(float,sys.argv[1].split(',')):
        hy=np.array([np.interp(y,s.kn,np.eye(s.n)[i]) for i in range(s.n)]);out=[]
        for sp in (1,2):
            b=YB(f,y,split=sp);tv=np.interp(b.Q.r,s.kn,X@hy);t0=time.time()
            low=min(np.linalg.eigvalsh(b.g.S.Cm[l]+(b.Q.U[l]*((tv-.5/np.maximum(b.Q.r,y))*b.Q.w))@b.Q.U[l].T)[0] for l in range(4))
            for u in ((0,0,0),(1,1,0),(1,1,1)) if sp==1 else ((1,1,1),): t,z,q=solve_y(b,0,tv,u);out.append(round(t,4))
        f.build(y);print('y %.2f'%y,'simple/+be+de/+ga, +ga finer:',out,'exact %.4f monopole %.4f'%(f.low(y,np.interp(f.r,s.kn,X@hy),8),low),'%.0fs'%(time.time()-t0),flush=True)
