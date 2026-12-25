"""Hartree-Fock energies of closed-shell anions and of the np^5 neutral atoms (average of configuration = exact for a single hole): the gap that has to be proved."""
import numpy as np,sys
from hf import lobatto
from gen_atom import c3
def scf(Z,shells,edges,n=11,it=400):
    """shells: list of (l, count of radial functions, occupation of the last one)"""
    x,w,D=lobatto(n);ne=len(edges)-1;N=ne*(n-1)+1;r=np.zeros(N);W=np.zeros(N);T=np.zeros((N,N))
    for e in range(ne):
        a,b=edges[e],edges[e+1];h=(b-a)/2;i=np.arange(n)+e*(n-1);r[i]=a+h*(x+1);W[i]+=h*w;T[np.ix_(i,i)]+=D.T@np.diag(w)@D/h
    q=np.sqrt(W);T/=np.outer(q,q);k=slice(1,N-1);r=r[k];sw=np.sqrt(W[k]);T=T[k,k];R=edges[-1];m=len(r)
    L=max(s[0] for s in shells);G=[(2*l+1)*np.linalg.inv(T+np.diag(l*(l+1)/r**2))/np.outer(r*sw,r*sw)+np.outer(r**l,r**l)/R**(2*l+1) for l in range(2*L+1)]
    h=[.5*T+np.diag(l*(l+1)/(2*r**2)-Z/r) for l in range(L+1)];ns={l:c for l,c,o in shells};oc={l:np.r_[np.ones(c-1),o/(4*l+2)] for l,c,o in shells}
    scr=lambda r:Z/r*(1-1/(1+r*Z**(1/3)/.8)**2)*.97
    O={l:np.linalg.eigh(h[l]+np.diag(scr(r)))[1][:,:ns[l]] for l in ns}
    def ex(l,u,l2): return sum((2*l2+1)*np.outer(u,u)*G[k]*c3(l,k,l2) for k in range(abs(l-l2),l+l2+1,2))
    E=0
    for t in range(it):
        rho=sum((4*l+2)*(O[l]**2)@oc[l] for l in O);V=G[0]@rho;F={l:h[l]+np.diag(V)-sum(oc[l2][j]*ex(l,O[l2][:,j],l2) for l2 in O for j in range(ns[l2])) for l in O}
        Fo={}
        for l in O:
            f=oc[l][-1]
            if f<1:
                u=O[l][:,-1];g=4*l+2;d=np.diag(g*(G[0]@(u*u)))-ex(l,u,l);n_=f*g;Fo[l]=F[l]+((n_-1)/(g-1)-f)*d
        En=0
        for l in O:
            for j in range(ns[l]):
                u=O[l][:,j];Fx=Fo[l] if (l in Fo and j==ns[l]-1) else F[l];En+=(4*l+2)*oc[l][j]*(u@(h[l]+Fx)@u)/2
        d=0
        for l in O:
            if l in Fo:
                c=ns[l]-1;C=np.linalg.eigh(F[l])[1][:,:c] if c else np.zeros((m,0));P=np.eye(m)-C@C.T;U=np.linalg.eigh(P@Fo[l]@P+1e4*C@C.T)[1][:,:1];X=np.concatenate([C,U],1)
            else: X=np.linalg.eigh(F[l])[1][:,:ns[l]]
            X*=np.sign((X*O[l]).sum(0));d=max(d,np.abs(X-O[l]).max());O[l]=np.linalg.qr(.6*O[l]+.4*X)[0];O[l]*=np.sign((X*O[l]).sum(0))
        if d<1e-9: break
    return En,t,d
if __name__=='__main__':
    H=dict(F=(9,[(0,2,2),(1,1,6)]),Cl=(17,[(0,3,2),(1,2,6)]),Br=(35,[(0,4,2),(1,3,6),(2,1,10)]),I=(53,[(0,5,2),(1,4,6),(2,2,10)]))
    for nm,(Z,sh) in H.items():
        s=9/Z;ed=np.r_[0,np.geomspace(.12*s,45,13)];Ea,t1,d1=scf(Z,sh,ed);sh2=[(l,c,5 if l==1 else o) for l,c,o in sh];En,t2,d2=scf(Z,sh2,ed)
        print('%-2s anion %.5f neutral %.5f gap %.4f  (iterations %d %d, residual %.0e %.0e)'%(nm,Ea,En,En-Ea,t1,t2,d1,d2),flush=True)
