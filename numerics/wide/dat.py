"""plain-number data of the closed-form certificate from a solution file"""
import os,sys;os.environ['SM']='1'
def extract(name,out):
    a_=sys.argv;sys.argv=['x'];from fy import WW,mkworld,absorbF,jf,NT,N,ZT,_PC,I_,J_,YS,PSI,FLD;import numpy as np,pickle,ex,scipy.linalg as sl;sys.argv=a_
    q=pickle.load(open(name,'rb'));mkworld(q['v']);W=WW;xi=np.zeros(W.ng);xi[:len(q['xi'])]=q['xi'];absorbF(xi,np.zeros(W.ng));D={}
    D['ez']=[(2,z) for z in W.ez]+[(4,z) for z in (1.,2.,4.)];D['et']=W.et0.copy();D['mu']=q['v'][6]+xi[W.nx]-xi[W.nx+1];nch=len(W.chi)
    import gfit_;r,w,gi=pickle.load(open('gi.pkl','rb'))
    # g0 coefficients : refit with the same routine
    k=(r>.085)&(r<12);s1,s2,p=ex.sto.orb(r[k]);Wt=np.sqrt(w[k]/(1+1/r[k]**2));F=np.array([r[k]**m*np.exp(-z*r[k]) for m,z in W.cb]).T;P=np.array([s1,s2]).T;T=gi[:,k].T;A=np.c_[P,F]*Wt[:,None];n=np.linalg.norm(A,axis=0);c=np.linalg.lstsq(A/n,T*Wt[:,None],rcond=1e-9)[0]/n[:,None];g=c[2:].T
    D['cb']=list(W.cb);D['g']=np.array([g[a]+xi[W.nl+a*nch:W.nl+(a+1)*nch]@W.cc for a in (0,1)])
    s=jf.PS[17];U,w_=s.U,s.w
    for l in (0,1):
        P=np.array([U@(w_*np.interp(s.r,jf.cf.rg,p)) for p in jf.cf.pf[l]]);N_=sl.sqrtm(np.linalg.inv(P@P.T)).real;P=N_@P;D['PP%d'%l]=P@s.b.Cl[l]@P.T
    X=np.zeros((N,N))
    for p_,(a,b) in enumerate(zip(I_,J_)): X[a,b]+=q['x'][p_];X[b,a]-=q['x'][p_]
    D['tau']=_PC.T@X@_PC;D['Om']=_PC.T@np.array(q['om']).reshape(N,N)@_PC;D['z']=ZT.copy();D['FLD']=dict(FLD)
    # b_ij by quadrature so that C on P has the target values
    E=ex.local(D['et'],D['ez']);RG,WG=ex.RG,ex.WG;c1,c2,cp=ex.sto.coeffs();qd=lambda a,b:(a*b*WG).sum()
    pickle.dump(D,open(out,'wb'));return D
if __name__=='__main__':
    D=extract(sys.argv[1],sys.argv[2]);print({k:(v if not hasattr(v,'shape') or v.size<13 else v.shape) for k,v in D.items() if k!='FLD'})
