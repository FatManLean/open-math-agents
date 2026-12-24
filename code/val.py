"""independent check of the relaxation through the 3D code hf.py (l<=2, spinor basis): 
 (1) identity E(gamma)-E(g) = -t^2 F0/2 + tr M_Q A + tr M_g B + 2Re tr L*Y - X/2 + D(rho_delta+t eta)/2
 (2) M_Q>=C_Q, M_g>=C_g   (3) adversarial minimisation of tr(C delta^2)-X(delta)/2 >= m tr A"""
import numpy as np,sys,pickle
src=open('t8.py').read();src=src.replace("sys.argv=['x','3','12']","sys.argv=['x','2','11']").split("print('E(P)-eps'")[0].replace("print('projection loss'","(lambda *a:None)('projection loss'")
exec(src)
from s7lib import R as RR,Utheta
rng=np.random.default_rng(9);t,mu=.16,.18
onr=lambda f:np.interp(a.r,RR.r,f)
Vb=onr(RR.Y0);U=onr(RR.Y0+.4*RR.Y2)
def locop(f): # spherical local potential in basis (spatial)
    M=np.zeros((nb,nb))
    for i,(l,m) in enumerate(a.lm): M[i*nr:(i+1)*nr,i*nr:(i+1)*nr]=(a.rad[l]*f[:,None]).T@a.rad[l]
    return np.kron(np.eye(2),M)
VB=locop(Vb);UB=locop(U);I2=np.eye(2*nb);PP=C@C.T;QQ=I2-PP
F0=RR.F0;ep=RR.F0-.2*RR.F2-RR.eps;S=RR.S
from s7lib import G1 as GG,Fsp,FPs
es=-FPs+Fsp-GG   # lower bound of -F_h on the s block
cs_=es+t*S.T@np.diag(RR.Y0)@S-mu*np.eye(2);cp_=ep+t*F0-mu
# s orbitals in this basis: columns of C per spin: 0,1 = s-type ; 2,3,4 = p
sgn=np.array([[C[idx(0,0):idx(0,0)+nr,j]@(a.rad[0].T@np.array([np.interp(a.r,RR.r,S[:,k]/RR.sw) for k in (0,1)]).T*1)[:,k]*0 for k in (0,1)] for j in (0,1)])
ov=np.array([[np.sum(a.rad[0]@C[idx(0,0):idx(0,0)+nr,j]/a.sw if hasattr(a,'sw') else 0) for k in (0,1)] for j in (0,1)])
u=np.array([a.rad[0]@C[idx(0,0):idx(0,0)+nr,j]/np.sqrt(a.w) for j in (0,1)]).T;v=np.array([np.interp(a.r,RR.r,S[:,k]/RR.sw) for k in (0,1)]).T
O=u.T@(v*a.w[:,None]) # overlap u_j|S_k
CgP=np.zeros((10,10))
for sgm in (0,1):
    CgP[5*sgm:5*sgm+2,5*sgm:5*sgm+2]=O@cs_@O.T;CgP[5*sgm+2:5*sgm+5,5*sgm+2:5*sgm+5]=np.eye(3)*cp_
Cg=C@CgP@C.T;CQ=QQ@(FP-UB-t*VB)@QQ+mu*QQ
for nm,h in (('p0 dn',np.eye(10)[4]),('random complex 2p',np.r_[rng.normal(size=6)+1j*rng.normal(size=6),np.zeros(4)])):
    h=h/np.linalg.norm(h);g,hv=hole(h);F,Eg=a.fock(g);Pg=g@g.conj().T;Ph=np.outer(hv,hv.conj())
    MQ=QQ@(F-t*VB)@QQ+mu*QQ;Mg=Pg@(-F+t*VB-mu*I2)@Pg
    wq=np.linalg.eigvalsh(MQ-CQ+1e3*PP)[0];wg=np.linalg.eigvalsh(Mg-Pg@Cg@Pg+1e3*(I2-Pg))[0];print(nm,'min(M_Q-C_Q)=%.5f min(M_g-C_g)=%.5f'%(wq,wg))
    # identity
    X0=rng.normal(size=(2*nb,9));c=g+.12*X0/np.sqrt(nb);c=c-hv[:,None]*(hv.conj()@c);c,_=np.linalg.qr(c);gam=c@c.conj().T;dl=gam-Pg
    def JKd(cc): return a.JK(np.concatenate([cc.astype(complex),g],1) if np.iscomplexobj(g) or np.iscomplexobj(cc) else np.concatenate([cc,g],1),np.r_[np.ones(9),-np.ones(9)])
    J,K=JKd(c);J2=np.kron(np.eye(2),J);Dd=np.trace(J2@dl).real;Xx=np.trace(K@dl).real
    A=QQ@dl@QQ;B=-Pg@dl@Pg;Y=QQ@dl@Pg;L_=QQ@(F-t*VB)@Pg
    rhs=-.5*t*t*F0+np.trace(MQ@A).real+np.trace(Mg@B).real+2*np.trace(L_.conj().T@Y).real-.5*Xx
    Dfull=.5*Dd+t*np.trace(VB@dl).real+.5*t*t*F0
    print('   identity: E(gamma)-E(g)=%.8f  rhs+D/2=%.8f   D/2>=0: %.4f'%(a.fock(c)[1]-Eg,rhs+Dfull,Dfull))
    # adversarial
    Fd=CQ-Pg@Cg@Pg;ev,Uu=np.linalg.eigh(Fd+1e4*Ph);worst=9;n=0
    import time;t0=time.time()
    while time.time()-t0<(100 if not np.iscomplexobj(g) else 200):
        k=int(rng.integers(1,8));c0=Uu[:,:9].copy()
        if n%2: oc=rng.choice(np.arange(9),k,replace=False);c0[:,oc]=Uu[:,9+rng.choice(40,k,replace=False)]
        else: c0=np.linalg.qr(np.concatenate([Uu[:,:9-k],Uu[:,9:49]@rng.normal(size=(40,k))],1))[0]
        n+=1;last=9
        for it in range(30):
            J,K=JKd(c0);dl=c0@c0.conj().T-Pg;phi=np.trace(Fd@dl).real-.5*np.trace(K@dl).real;q=np.trace(QQ@dl).real
            if q>1e-4: worst=min(worst,phi/q)
            if abs(phi-last)<1e-7: break
            last=phi;c0=np.linalg.eigh(Fd-K+1e4*Ph)[1][:,:9]
    print('   adversarial: starts',n,' min [tr C delta^2 - X/2]/tr A = %.4f (operator bound predicts >= about 0.07)'%worst,flush=True)
