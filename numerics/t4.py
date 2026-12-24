import numpy as np,time,sys
from hf import *
exec(open('t3.py').read().split("V=C[:,isV]")[0].replace("LM=3","LM=int(sys.argv[1])").replace("nr=12","nr=int(sys.argv[2])").replace("print(","(lambda *a,**k:None)("))
V=C[:,isV]; Cc=C[:,~isV]
exec("def hole"+open('t3.py').read().split("def hole")[1].split("tests=")[0])
# exact identity check + ratio test.   Phi_lam(gamma)=lam*tr F^d delta -1/2 X(delta) + d*1/2 D(delta) , gamma _|_ h, rank 9
def setup(h):
    g,hv=hole(h); F,E=a.fock(g); Pg=g@g.conj().T; Ph=np.outer(hv,hv.conj()); Q=np.eye(2*nb)-Pg-Ph
    Fd=Pg@F@Pg+Q@F@Q; return g,hv,F,E,Fd,Pg,Ph
def JKd(Cg,g):
    Call=np.concatenate([Cg.astype(complex) if np.iscomplexobj(Cg) or np.iscomplexobj(g) else Cg,g],1); oc=np.r_[np.ones(9),-np.ones(9)]
    return a.JK(Call,oc)
def run(lam,d,S,C0,it=60):
    g,hv,F,E,Fd,Pg,Ph=S; c=C0; last=1e9
    for k in range(it):
        J,K=JKd(c,g); dl=c@c.conj().T-Pg
        W=-K+d*np.kron(np.eye(2),J)
        cost=np.trace(Fd@dl).real; X=np.trace(K@dl).real; D=np.trace(np.kron(np.eye(2),J)@dl).real
        phi=lam*cost-0.5*X+0.5*d*D
        if abs(phi-last)<1e-7: break
        last=phi
        ev,U=np.linalg.eigh(lam*Fd+W+1e4*Ph); c=U[:,:9]
    return phi,cost,X,D,np.linalg.norm(dl)**2/2,k
if __name__=='__main__':
    rng=np.random.default_rng(5); h0=np.array([0,0,0,0,1,0.])
    S=setup(h0); g,hv,F,E,Fd,Pg,Ph=S
    # identity check on random rank-9 gamma _|_ h
    A=rng.normal(size=(2*nb,9))*np.exp(-0.0*np.arange(2*nb))[:,None]; A=g+0.15*A/np.sqrt(nb); A-=hv[:,None]*(hv@A); c,_=np.linalg.qr(A)
    J,K=JKd(c,g); dl=c@c.T-Pg; lhs=a.fock(c)[1]; rhs=E+np.trace(F@dl)+0.5*np.trace((np.kron(np.eye(2),J)-K)@dl); print('identity check',lhs,rhs)
    ev,U=np.linalg.eigh(Fd+1e4*Ph)
    starts=[]
    for t in range(6):   # excited determinants & random rotations
        c0=U[:,:9].copy(); 
        if t<3:
            for q in range(t+1): c0[:,8-q]=U[:,9+q+t]
        else:
            B=U[:,:9]+0.5*U[:,9:60]@rng.normal(size=(51,9))/3; c0,_=np.linalg.qr(B)
        starts.append(c0)
    for d in (0,1):
        for lam in (1.0,0.9,0.8,0.7,0.6,0.5,0.4,0.3):
            r=[run(lam,d,S,c0) for c0 in starts]; b=min(r,key=lambda x:x[0]); print('D kept' if d else 'D dropped','lam',lam,'min Phi=%.5f cost=%.4f X=%.4f D=%.4f |S|^2=%.4f'%b[:5],flush=True)
            if b[0]<-1e-4: break
