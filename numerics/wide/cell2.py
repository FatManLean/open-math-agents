"""defect of the polynomial interpolant of Sigma on (t,y) cells: D = Sigma' - rhs, measured in natural units (states scaled by powers of r)"""
import time
from cell import *
def run(T,y0,L,m,rho,eps,p,q,EXL=1,shift=-.03,sub=4,par=None):
    cb=np.polynomial.chebyshev;xs=np.sort(np.cos(np.pi*(np.arange(p)+.5)/p));xq=np.sort(np.cos(np.pi*(np.arange(q)+.5)/q));g=(1+rho)/(1-rho);kmax=int(np.ceil(np.log(45/y0)/np.log(g)));kmin=-int(np.ceil(np.log(y0/.004)/np.log(g)));ed=g**np.arange(kmin,kmax+1.);nodes=np.concatenate([(a+b)/2+(b-a)/2*xs for a,b in zip(ed[:-1],ed[1:])]);tg=np.r_[ed[-1],nodes[::-1]];nc_=len(ed)-1
    Sg=np.array([solve(T,y0*(1+eps*s_),L,m,tg,EXL,sub=sub,shift=shift,par=par)[1:][::-1] for s_ in xq]).reshape(q,nc_,p,-1);n=int(np.sqrt(Sg.shape[-1]));Vt=np.linalg.inv(cb.chebvander(xs,p-1));Vq=np.linalg.inv(cb.chebvander(xq,q-1));C=np.einsum('ab,bcdP,ed->acP'.replace('acP','aceP'),Vq,Sg,Vt)
    # test points
    st=np.linspace(-1,1,2*p+1);sq=np.linspace(-1,1,2*q+1);Bt=cb.chebvander(st,p-1);dB=np.array([cb.chebval(st,cb.chebder(np.eye(p)[k])) if k else 0*st for k in range(p)]).T;Bq=cb.chebvander(sq,q-1);worst=[]
    for c in range(nc_):
        a,b=ed[c],ed[c+1];tt=(a+b)/2+(b-a)/2*st
        for iq,s_ in enumerate(sq):
            y=y0*(1+eps*s_);rf=y*tt;O=ops(T,y,L,m,rf,EXL,shift=shift,par=par);f=rhsf(O,rf);S=np.einsum('a,aeP,te->tP',Bq[iq],C[:,c],Bt).reshape(-1,n,n);dS=np.einsum('a,aeP,te->tP',Bq[iq],C[:,c],dB).reshape(-1,n,n)*2/(b-a)/y
            for j in range(len(tt)): D=dS[j]-f(S[j],j);worst.append((c,np.abs(D[:L+1-m,:L+1-m]).max()*rf[j]**2,np.abs(D).max(),np.linalg.eigvalsh(D+D.T)[0]/2))
    w=np.array(worst);return ed,n,[(ed[c].round(4),w[w[:,0]==c,1].max(),w[w[:,0]==c,2].max()) for c in range(nc_)]
if __name__=='__main__':
    D=pickle.load(open('dath.pkl','rb'));T=CT(D);y0=float(sys.argv[1])
    for rho,eps,p,q in ((.1,.05,9,5),(.1,.05,12,6)):
        t0=time.time() if 'time' in globals() else 0;ed,n,o=run(T,y0,int(sys.argv[2]),0,rho,eps,p,q);print('rho',rho,'eps',eps,'deg',p-1,q-1,'n',n,'cells',len(ed)-1);print('  (t, defect*r^2 on w-block, max defect):',[(float(a),float('%.1e'%b),float('%.1e'%c)) for a,b,c in o[::4]])
