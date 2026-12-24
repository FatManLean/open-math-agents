import numpy as np,time,scipy.optimize as so
from hf import *
edges=[0,.15,.45,1.0,1.9,3.2,5,7.5,11,16,24,34]
rng=np.random.default_rng(1)
LM=3; a=Atom(9,edges,n=11,lmax=LM,nr=12,vref=screened(9,9)); nb=a.nb; nr=a.nr
def idx(l,m): return a.lm.index((l,m))*nr
def shellP(cs,cp):   # 10 spinorbitals from radial coefs cs (nr,2), cp (nr)
    C=np.zeros((2*nb,10)); k=0
    for sg in (0,1):
        for n in (0,1): C[sg*nb+idx(0,0):sg*nb+idx(0,0)+nr,k]=cs[:,n]; k+=1
        for m in (-1,0,1): C[sg*nb+idx(1,m):sg*nb+idx(1,m)+nr,k]=cp; k+=1
    return C
isV=np.array([0,0,1,1,1]*2,bool)
cs=np.eye(nr)[:,:2]; cp=np.eye(nr)[:,0]
for it in range(200):
    C=shellP(cs,cp); oc=np.where(isV,5/6,1.); ov=np.where(isV,4/5,1.)
    Fc,_=a.fock(C,oc); Fv,_=a.fock(C,ov)
    s=slice(idx(0,0),idx(0,0)+nr); p=slice(idx(1,0),idx(1,0)+nr)
    e1,U1=np.linalg.eigh(Fc[s,s]); e2,U2=np.linalg.eigh(Fv[p,p])
    ncs=U1[:,:2]*np.sign(np.sum(U1[:,:2]*cs,0)); ncp=U2[:,0]*np.sign(U2[:,0]@cp)
    d=np.abs(ncs-cs).max()+np.abs(ncp-cp).max(); 
    m=0.6; cs=np.linalg.qr(cs*(1-m)+m*ncs)[0]; cs*=np.sign(np.sum(cs*ncs,0)); cp=cp*(1-m)+m*ncp; cp/=np.linalg.norm(cp)
    if d<1e-10: break
C=shellP(cs,cp); FP,EP=a.fock(C); eps=np.einsum('ij,ik,kj->j',C,FP,C)
Eg=EP-eps[2]
print('it',it,'E(P) rank10',EP,' E(gamma_h)=',Eg,' eps_P',eps[:5])
print('budget to F- HF:',Eg+99.459454)
np.savez('avg.npz',cs=cs,cp=cp)
V=C[:,isV]; Cc=C[:,~isV]
def hole(h): # h in C^6 coefs in V order (dn? sigma0:m-1,0,1 ; sigma1: ...)
    h=h/np.linalg.norm(h); Q=np.linalg.svd(np.eye(6)-np.outer(h,h.conj()))[0][:,:5]
    return np.concatenate([Cc.astype(Q.dtype),V@Q],1), V@h
tests={'p0 dn':np.array([0,0,0,0,1,0.]),'p+ dn':np.array([0,0,0,1j,0,1])/2**.5,
 'entangled':np.array([0,1,0,1j,0,1])/3**.5,'rand1':rng.normal(size=6)+1j*rng.normal(size=6),'rand2':rng.normal(size=6)+1j*rng.normal(size=6)}
for k,h in tests.items():
    g,hv=hole(h); F,E=a.fock(g); Qp=np.eye(2*nb)-C@C.T
    G=Qp@F@g; t=time.time()
    e_occ=np.linalg.eigvalsh(g.conj().T@F@g)
    Fq=Qp@F@Qp; w=np.linalg.eigvalsh(Fq); 
    # second-order (uncoupled) estimate: sum <G_i|(Fqq - eps_i)^-1|G_i>
    ee,R=np.linalg.eigh(g.conj().T@F@g); Gi=G@R; e2=0
    ev,U=np.linalg.eigh(Fq+1e6*C@C.T); 
    X=U.conj().T@Gi; e2=(abs(X[:-10])**2/(ev[:-10,None]-ee[None])).sum()
    E1,C1,F1,er=a.scf(g,it=60)
    print(f'{k:10s} E(g_h)={E:.6f} |G|_F={np.linalg.norm(G):.4f} F_h occ max={ee[-1]:.4f} F_h on P^perp min={ev[0]:.4f} <h|F|h>={np.vdot(hv,F@hv).real:.4f} 2nd-order={-e2:.5f} SCF relax={E1-E:.5f} ({er:.0e}) E={E1:.6f}  t={time.time()-t:.0f}s',flush=True)
