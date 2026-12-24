"""General (complex-spinor capable) Hartree-Fock for atoms, FE-DVR radial grid + real spherical harmonics.
Atomic units.  Orbitals stored as u(r)=r*psi in DVR coefficients (u_i*sqrt(w_i))."""
import numpy as np, scipy.linalg as sl
from numpy.polynomial import legendre as L
def lobatto(n):
    P=L.Legendre.basis(n-1); x=np.concatenate(([-1.],np.sort(P.deriv().roots().real),[1.])); w=2/(n*(n-1)*P(x)**2)
    D=np.zeros((n,n)); Px=P(x)
    for i in range(n):
        for j in range(n):
            if i!=j: D[i,j]=Px[i]/Px[j]/(x[i]-x[j])
    D[0,0]=-n*(n-1)/4; D[-1,-1]=n*(n-1)/4
    return x,w,D
class Atom:
    def __init__(s,Z,edges,n=12,lmax=2,nr=14,vref=None,zr=None):
        s.Z=Z; s.lmax=lmax; s.zr=zr or [(0.45,3.0*Z)]+[(0.45,1.6*Z)]*lmax
        x,w,D=lobatto(n); ne=len(edges)-1; N=ne*(n-1)+1
        r=np.zeros(N); W=np.zeros(N); T=np.zeros((N,N))
        for e in range(ne):
            a,b=edges[e],edges[e+1]; h=(b-a)/2; idx=np.arange(n)+e*(n-1)
            r[idx]=a+h*(x+1); W[idx]+=h*w
        for e in range(ne):
            h=(edges[e+1]-edges[e])/2; idx=np.arange(n)+e*(n-1)
            T[np.ix_(idx,idx)]+=D.T@np.diag(w)@D/h
        sq=np.sqrt(W); T=T/np.outer(sq,sq)       # <u'|v'> matrix
        # drop r=0 and r=R (Dirichlet)
        k=slice(1,N-1); s.r=r[k]; s.w=W[k]; s.D2=T[k,k]; s.R=r[-1]; s.N=len(s.r)
        s.lm=[(l,m) for l in range(lmax+1) for m in range(-l,l+1)]; s.nlm=len(s.lm)
        Lmax=2*lmax; s.LM=[(l,m) for l in range(Lmax+1) for m in range(-l,l+1)]
        s.gaunt=s.make_gaunt(lmax,Lmax)
        # Coulomb kernels 1/r12 = sum 4pi/(2L+1) r<^L/r>^(L+1) Y Y ; symmetric square roots in DVR coefs of densities
        s.B=[]
        sw=np.sqrt(s.w)
        for l in range(Lmax+1):
            A=s.D2+np.diag(l*(l+1)/s.r**2); Ainv=np.linalg.inv(A)
            G=(2*l+1)*Ainv/np.outer(s.r*sw,s.r*sw)+np.outer(s.r**l,s.r**l)/s.R**(2*l+1)
            s.B.append(np.linalg.cholesky((G+G.T)/2*4*np.pi/(2*l+1)+1e-13*np.eye(s.N)))
        s.h=[0.5*s.D2+np.diag(l*(l+1)/(2*s.r**2)-Z/s.r) for l in range(lmax+1)]
        v=np.zeros(s.N) if vref is None else vref(s.r)
        s.rad=[]; s.er=[]
        for l in range(lmax+1):
            zmin,zmax=s.zr[l]; z=zmin*(zmax/zmin)**(np.arange(nr)/(nr-1))
            S=(s.r[:,None]**(l+1)*np.exp(-np.outer(s.r,z)))*np.sqrt(s.w)[:,None]; S/=np.linalg.norm(S,axis=0)
            q,_=np.linalg.qr(S[:,::-1]); e,U=np.linalg.eigh(q.T@(s.h[l]+np.diag(v))@q); s.rad.append(q@U); s.er.append(e)
        s.nr=nr; s.nb=nr*s.nlm
        s.hb=np.zeros((s.nb,s.nb))
        for i,(l,m) in enumerate(s.lm):
            s.hb[i*nr:(i+1)*nr,i*nr:(i+1)*nr]=s.rad[l].T@s.h[l]@s.rad[l]
        s.Bbig=s.B
    def make_gaunt(s,lmax,Lmax):
        from scipy.special import lpmv,factorial
        nt=2*lmax+Lmax//2+4; ct,wt=np.polynomial.legendre.leggauss(nt); nph=4*lmax+2*0+Lmax+4; ph=2*np.pi*np.arange(nph)/nph
        def Y(l,m):
            a=abs(m); nrm=np.sqrt((2*l+1)/(4*np.pi)*factorial(l-a)/factorial(l+a)); P=nrm*lpmv(a,l,ct)
            f=np.ones_like(ph) if m==0 else (np.sqrt(2)*np.cos(a*ph) if m>0 else np.sqrt(2)*np.sin(a*ph))
            return np.outer(P,f).ravel()
        wq=np.outer(wt,np.full(nph,2*np.pi/nph)).ravel()
        Ys=np.array([Y(*q) for q in s.lm]); YL=np.array([Y(*q) for q in s.LM])
        g=np.einsum('aq,bq,cq,q->abc',Ys,Ys,YL,wq,optimize=True); g[abs(g)<1e-12]=0
        return g
    def grid(s,C):  # C: (nb,k) coefs -> (nlm,N,k)
        C=C.reshape(s.nlm,s.nr,-1)
        return np.stack([s.rad[l]@C[i] for i,(l,m) in enumerate(s.lm)])
    def Mmat(s,psi): # psi (nlm,N) one spatial comp -> M[(a),(LM,q)] = potentials half-transformed
        t=np.einsum('abc,bn->acn',s.gaunt,psi,optimize=True)   # (lm_a,LM,N)
        out=np.empty((s.nb,len(s.LM)*s.N),dtype=psi.dtype)
        for i,(l,m) in enumerate(s.lm):
            R=s.rad[l]
            for c,(LL,MM) in enumerate(s.LM):
                if np.abs(t[i,c]).max()<1e-14: out[i*s.nr:(i+1)*s.nr,c*s.N:(c+1)*s.N]=0; continue
                out[i*s.nr:(i+1)*s.nr,c*s.N:(c+1)*s.N]=(R*t[i,c][:,None]).T@s.B[LL]
        return out
    def JK(s,C,occ=None):
        """C (2*nb,nocc) spinor coefs; returns J (nb,nb) and K (2nb,2nb)"""
        nb=s.nb; no=C.shape[1]; cplx=np.iscomplexobj(C); occ=np.ones(no) if occ is None else occ
        K=np.zeros((2*nb,2*nb),C.dtype); rho=np.zeros(len(s.LM)*s.N)
        for j in range(no):
            Ms=[]
            for sg in (0,1):
                c=C[sg*nb:(sg+1)*nb,j]
                if np.abs(c).max()<1e-14: Ms.append(None); continue
                M=s.Mmat(s.grid(c)[:,:,0]); Ms.append(M)
                rho+=occ[j]*(np.conj(c)@M).real
            for a in (0,1):
                for b in (0,1):
                    if Ms[a] is None or Ms[b] is None: continue
                    K[a*nb:(a+1)*nb,b*nb:(b+1)*nb]+=occ[j]*(Ms[a]@np.conj(Ms[b]).T)
        # J: rho already transformed by B^T; potential = B rho~ , matrix elements
        nLM=len(s.LM); pot=np.stack([s.B[l]@rho.reshape(nLM,s.N)[c] for c,(l,m) in enumerate(s.LM)])
        J=np.zeros((nb,nb)); t=np.einsum('abc,cn->abn',s.gaunt,pot,optimize=True)
        for i,(l,m) in enumerate(s.lm):
            for k,(l2,m2) in enumerate(s.lm):
                if np.abs(t[i,k]).max()<1e-14: continue
                J[i*s.nr:(i+1)*s.nr,k*s.nr:(k+1)*s.nr]=(s.rad[l]*t[i,k][:,None]).T@s.rad[l2]
        return J,K
    def fock(s,C,occ=None):
        J,K=s.JK(C,occ); H=np.kron(np.eye(2),s.hb); F=H+np.kron(np.eye(2),J)-K
        o=np.ones(C.shape[1]) if occ is None else occ
        E=0.5*np.einsum('ij,jk,ki,i->',np.conj(C.T),H+F,C,o,optimize=True).real
        return F,E
    def scf(s,C,it=80,tol=1e-9,verbose=False,shift=0.0,aufbau=True):
        no=C.shape[1]; Fs=[];Rs=[];Eold=0
        for k in range(it):
            F,E=s.fock(C); P=C@np.conj(C.T); r=F@P-P@F; e=np.linalg.norm(r)
            if verbose: print(k,E,e)
            if e<tol**0.5*0.03 and abs(E-Eold)<tol: break
            Eold=E; Fs.append(F);Rs.append(r); Fs=Fs[-8:];Rs=Rs[-8:]; m=len(Fs)
            if m>1:
                A=np.zeros((m+1,m+1)); 
                for i in range(m):
                    for j in range(m): A[i,j]=np.vdot(Rs[i],Rs[j]).real
                A[:m,:m]/=max(A[m-1,m-1],1e-300); A[m,:m]=A[:m,m]=1; b=np.zeros(m+1);b[m]=1
                c=np.linalg.lstsq(A,b,rcond=None)[0][:m]; F=sum(ci*Fi for ci,Fi in zip(c,Fs))
            ev,U=np.linalg.eigh(F-shift*P); C=U[:,:no]
        F,E=s.fock(C); s.ev=np.linalg.eigvalsh(F); return E,C,F,e
def screened(Z,N): # crude screening for reference radial basis
    return lambda r: (N-1)/r*(1-np.exp(-1.2*r)*(1+0.6*r)) if N>1 else 0*r
