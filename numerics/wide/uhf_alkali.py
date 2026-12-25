"""spherical UHF (radial orbitals differ for the two spins).  occ[spin][l] = number of filled l-shells."""
import sys,numpy as np
sys.path.insert(0,'..');sys.path.insert(0,'../wide')
from hf import lobatto
from sympy.physics.wigner import wigner_3j
from functools import lru_cache
@lru_cache(None)
def c3(a,k,b): return float(wigner_3j(a,k,b,0,0,0)**2)
class G:
    def __init__(s,edges,n,kmax=8):
        x,w,D=lobatto(n);ne=len(edges)-1;N=ne*(n-1)+1;r=np.zeros(N);W=np.zeros(N);T=np.zeros((N,N))
        for e in range(ne):
            a,b=edges[e],edges[e+1];h=(b-a)/2;i=np.arange(n)+e*(n-1);r[i]=a+h*(x+1);W[i]+=h*w;T[np.ix_(i,i)]+=D.T@np.diag(w)@D/h
        q=np.sqrt(W);T/=np.outer(q,q);k=slice(1,N-1);s.r=r[k];s.sw=np.sqrt(W[k]);s.T=T[k,k];s.R=r[-1];s.N=len(s.r)
        s.G=[(2*l+1)*np.linalg.inv(s.T+np.diag(l*(l+1)/s.r**2))/np.outer(s.r*s.sw,s.r*s.sw)+np.outer(s.r**l,s.r**l)/s.R**(2*l+1) for l in range(kmax+1)]
def scf(g,Z,occ,U0=None,it=400,mix=.5,tol=1e-9,lev=0.):
    lm=max(len(o) for o in occ);h=[.5*g.T+np.diag(l*(l+1)/(2*g.r**2)-Z/g.r) for l in range(lm)]
    if U0 is None:
        U=[[np.linalg.eigh(h[l]+np.diag(.75*(Z-1)/g.r*(1-np.exp(-g.r*(1.5+.1*sp)))))[1][:,:occ[sp][l]] for l in range(len(occ[sp]))] for sp in range(2)]
    else: U=U0
    P=[[u@u.T for u in U[sp]] for sp in range(2)];E0=0
    for i in range(it):
        rho=sum((2*l+1)*np.diag(P[sp][l]) for sp in range(2) for l in range(len(P[sp])));V=np.diag(g.G[0]@rho);E=0;new=[];eps=[]
        for sp in range(2):
            Fs=[]
            for l in range(len(occ[sp])):
                K=np.zeros((g.N,g.N))
                for m in range(len(occ[sp])):
                    for k in range(abs(l-m),l+m+1,2): K+=(2*m+1)*c3(l,k,m)*P[sp][m]*g.G[k]
                F=h[l]+V-K;E+=(2*l+1)*.5*np.sum((h[l]+F)*P[sp][l]);Fs.append(F-lev*P[sp][l])
            e=[np.linalg.eigh(F) for F in Fs];eps.append([x[0][:occ[sp][l]+1]+np.r_[np.full(occ[sp][l],lev),0] for l,x in enumerate(e)]);new.append([x[1][:,:occ[sp][l]]@x[1][:,:occ[sp][l]].T for l,x in enumerate(e)])
        d=max(np.abs(new[s_][l]-P[s_][l]).max() for s_ in range(2) for l in range(len(P[s_])))
        P=[[(1-mix)*P[s_][l]+mix*new[s_][l] for l in range(len(P[s_]))] for s_ in range(2)]
        if d<tol: break
    return E,eps,P,i,d
if __name__=='__main__':
    ed=np.r_[0,.02,.06,.15,.35,.7,1.2,2.,3.,4.5,6.5,9.,12.,16.,22.,30.,42.,60.,90.];g=G(ed,9)
    for nm,Z,neu,an in (('Li',3,((2,),(1,)),((2,),(2,))),('Na',11,((3,1),(2,1)),((3,1),(3,1))),('K',19,((4,2),(3,2)),((4,2),(4,2)))):
        a=scf(g,Z,neu);print(nm,'neutral',round(a[0],6),[[x.round(4).tolist() for x in e] for e in a[1]],a[3:],flush=True)
        P=[[p.copy() for p in q] for q in a[2]];# start: outer electron very diffuse
        b=scf(g,Z,an,lev=.0);print(nm,'anion(sym start)',round(b[0],6),[[x.round(4).tolist() for x in e] for e in b[1]],b[3:],'gap',a[0]-b[0],flush=True)
        # broken-symmetry start: spin up = neutral orbitals, spin down: eigenvectors of neutral Fock
        rho=sum((2*l+1)*np.diag(a[2][sp][l]) for sp in range(2) for l in range(len(neu[0])));h0=.5*g.T-np.diag(Z/g.r)+np.diag(g.G[0]@rho)
        K=np.zeros((g.N,g.N))
        for m in range(len(neu[1])): K+=(2*m+1)*c3(0,m,m)*a[2][1][m]*g.G[m]
        e,u=np.linalg.eigh(h0-K);print('   static field for the opposite spin:',e[:neu[1][0]+2].round(5))
        U0=[[np.linalg.eigh(p)[1][:,-an[sp][l]:] for l,p in enumerate(a[2][sp])] for sp in range(2)];U0[1][0]=u[:,:an[1][0]]
        c=scf(g,Z,an,U0=U0,it=1500,mix=.3);print(nm,'anion(broken start)',round(c[0],6),[[x.round(4).tolist() for x in e] for e in c[1]],c[3:],'gap',a[0]-c[0],flush=True)
