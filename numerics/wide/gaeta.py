"""patch: orbitals P = eigenfunctions of F_P - V_eta"""
import gen_atom4,inspect,numpy as np
src=inspect.getsource(gen_atom4.At.__init__)
ins='''        if STO is not None: S,Pp=STO(s)
        elif ETA is not None:
            nz=lambda f:f/f.sum()
            for it in range(400):
                V,F=fock(S,Pp,np.ones(npocc),False);p2=Pp[:,-1]**2;DB=[p2,S[:,-1]**2,nz((S[:,:-1]**2).sum(1)),nz(p2*s.r**2),nz(p2/s.r),nz(p2*s.r**4)];Ve=np.diag(sum(e*s.Y(0,f) for e,f in zip(ETA,DB)))
                S2=np.linalg.eigh(F[0]-Ve)[1][:,:nsocc];P2=np.linalg.eigh(F[1]-Ve)[1][:,:npocc];S2=S2*np.sign((S*S2).sum(0));P2=P2*np.sign((Pp*P2).sum(0));d=np.abs(S2-S).max()+np.abs(P2-Pp).max();S=np.linalg.qr(.5*S+.5*S2)[0];Pp=np.linalg.qr(.5*Pp+.5*P2)[0];S=S*np.sign((S*S2).sum(0));Pp=Pp*np.sign((Pp*P2).sum(0))
                if d<1e-8: break
'''
key="        s.S,s.Pp,s.p=S,Pp,Pp[:,-1]"
assert key in src
src=src.replace(key,ins+key);ns=gen_atom4.__dict__;ns['ETA']=None;ns['STO']=None
exec(inspect.cleandoc("x=0")+"\n"+"def _init_eta(s,Z,nsocc,npocc,edges,n,lmax,nb,zr):\n"+src.split("\n",1)[1],ns)
gen_atom4.At.__init__=ns['_init_eta']
