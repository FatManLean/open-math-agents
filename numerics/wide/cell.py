"""how many cells / what degree: Chebyshev fit of the Riccati solution Sigma(t,y) on cells in t=r/y and y"""
from rx import *;import rx;from fyl import *
from scipy.integrate import solve_ivp
def ops(T,y,L,m,rf,EXL,par=None,shift=0.,tail=1.,TK=160):
    """all coefficient functions at the points rf : ML, ex, st"""
    ls=list(range(m,L+1));nc=len(ls);po=T.orb(rf);pot=T.pot(rf)/rf;tau=T.tau(rf,y);aa,al,dal=field(par,rf);lo=np.minimum(rf,y);hi=np.maximum(rf,y);qq=lo/hi;k_=np.arange(TK+1)[:,None];wk=np.exp(k_*np.log(qq))/hi;nr=np.array([rf*wk[k]-y*((k/(2*k-1)*wk[k-1] if k else 0)+(k+1)/(2*k+3)*wk[k+1]) for k in range(TK)]);res=(1-al)/2*wk[:TK]-dal/4*nr;sq=res**2/(2*np.arange(TK)[:,None]+1);cum=np.cumsum(sq,0);tot=cum[-1]+((1-al)/2/hi)**2*qq**(2*TK)*np.minimum(1/((2*TK+1)*np.maximum(1-qq**2,1e-12)),.5*np.log(1/np.maximum(TK*(1-qq),1e-9)+1))
    pa=[(0,po[0]),(0,po[1]),(1,po[2])];A=(L+1)*(L+2)/(2*rf**2);Wb=al**2/(8*aa)*(al>0);one=1-al;a2=np.minimum(np.clip(one/np.sqrt(8*A),1e-4,None),.99-aa);gap=(1-aa-a2)*A+pot+tau-Wb-one**2/(8*a2)-shift
    el=np.array([np.sqrt((2*l+1)*np.maximum(tot-cum[L-l],0)) for l in range(L+1)])*tail;bl=np.array([.01+.1*l*(l+1)/(2*rf**2) for l in range(L+1)]);SS=(el/np.sqrt(bl)).sum(0);ML=np.zeros((len(rf),nc,nc))
    for i,l in enumerate(ls):
        ML[:,i,i]=pot+tau-shift+(1-aa)*l*(l+1)/(2*rf**2)-Wb-el[l]*np.sqrt(bl[l])*SS/gap-(0 if l<=EXL else sum(CR(l,k,a)*p**2*(2*k+1)/(k*(k+1)) for a,p in pa for k in range(abs(l-a),l+a+1,2)))
        for j,l2 in enumerate(ls): ML[:,i,j]-=sum(ckc(l,k,l2,m)*res[k] for k in range(abs(l-l2),l+l2+1,2))
    st=[];Bp=[]
    for l,ix in ((0,(0,1)),(1,(2,))):
        if l not in ls: continue
        c=ls.index(l);n0=len(st)
        for i in ix: st.append((c,po[i]))
        for i in ix: st.append((c,T.gf[i](rf)))
        Bp.append((n0,len(ix),T.b[l]))
    exs=[(ls.index(l),k,(2*a+1)*C3f(l,k,a),p) for l in ls if l<=EXL for a,p in pa for k in range(abs(l-a),l+a+1,2)]
    ns,ne=len(st),len(exs);n=nc+ns+ne;B=np.zeros((n,n))
    for n0,q,b in Bp:
        o=nc+n0;B[o:o+q,o:o+q]=b
        for i in range(q): B[o+i,o+q+i]=B[o+q+i,o+i]=1.
    return ML,st,exs,B,nc,ns,ne,gap
def rhsf(O,rf,delta=0.):
    ML,st,exs,B,nc,ns,ne,gap=O;n=nc+ns+ne;qx=np.array([q for _,q in st]);ch=np.array([c for c,_ in st]);qe=np.array([p for *_,p in exs]);che=np.array([c for c,*_ in exs]);ke=np.array([k for _,k,_,_ in exs],float);ce=np.array([c for _,_,c,_ in exs]);AI=np.arange(nc);es=np.arange(ns);ee=np.arange(ne)
    def f(X,g):
        r=rf[g];M=np.zeros((n,n));M[:nc,:nc]=ML[g];Am=np.zeros((n,n));Am[AI,AI]=1/r;v=ce*qe[:,g]/r;M[che,nc+ns+ee]-=v;M[nc+ns+ee,che]-=v;Am[nc+ns+ee,che]=qe[:,g];Am[nc+ns+ee,nc+ns+ee]=-ke/r;Am[nc+es,ch]=qx[:,g];SA=X@Am;Sw=X[:,:nc];return -(M+SA+SA.T-2*Sw@Sw.T)+delta*np.eye(n)
    return f
def solve(T,y,L,m,tgr,EXL,sub=6,delta=0.,**k):
    """Sigma at r=y*tgr (decreasing); sub RK4 steps between consecutive grid points"""
    t=[tgr[0]]
    for a,b in zip(tgr[:-1],tgr[1:]): t+=list(a*(b/a)**(np.arange(1,2*sub+1)/(2*sub)))
    t=np.array(t);rf=y*t;O=ops(T,y,L,m,rf,EXL,**k);f=rhsf(O,rf,delta);X=O[3].copy();out=[X.copy()]
    for i in range(0,len(t)-1,2):
        r0,r1,r2=rf[i],rf[i+1],rf[i+2];h=np.log(r2/r0);k1=r0*f(X,i);k2=r1*f(X+h/2*k1,i+1);k3=r1*f(X+h/2*k2,i+1);k4=r2*f(X+h*k3,i+2);X=X+h/6*(k1+2*k2+2*k3+k4)
        if (i//2+1)%sub==0: out.append(X.copy())
    return np.array(out)
if __name__=='__main__':
    D=pickle.load(open('datg.pkl','rb'));T=CT(D);y0=float(sys.argv[1]);L=int(sys.argv[2]);EXL=1
    cb=np.polynomial.chebyshev;p=9;q=5;xs=np.cos(np.pi*(np.arange(p)+.5)/p);xq=np.cos(np.pi*(np.arange(q)+.5)/q)
    for rho,eps in ((.05,.05),(.1,.05),(.1,.1)):
        # cells: t in [tc(1-rho),tc(1+rho)] : geometric edges through t=1
        g=(1+rho)/(1-rho);kmax=int(np.ceil(np.log(45/y0)/np.log(g)));kmin=-int(np.ceil(np.log(y0/.004)/np.log(g)));ed=g**np.arange(kmin,kmax+1.);nodes=np.sort(np.concatenate([(a+b)/2+(b-a)/2*xs for a,b in zip(ed[:-1],ed[1:])]))[::-1];tg=np.r_[ed[-1],nodes]
        Sg=[]
        for s_ in xq: y=y0*(1+eps*s_);Sg.append(solve(T,y,L,0,tg,EXL,sub=3,shift=-.03)[1:][::-1])
        Sg=np.array(Sg);nc_=len(ed)-1;Sg=Sg.reshape(q,nc_,p,*Sg.shape[2:]);Vt=np.linalg.inv(cb.chebvander(np.sort(xs),p-1));Vq=np.linalg.inv(cb.chebvander(xq,q-1));C=np.einsum('ab,bcd...,ed->acePQ'.replace('PQ','...'),Vq,Sg,Vt)   # coefficient [sigma-degree, cell, t-degree]
        mg=np.abs(C).max((3,4));print('rho',rho,'eps',eps,'cells',nc_,'size n',Sg.shape[-1],'finite',np.isfinite(Sg).all())
        print('  decay in t-degree (max over cells, sigma-degree 0):',[float('%.1e'%v) for v in mg[0].max(0)]);print('  decay in y-degree:',[float('%.1e'%v) for v in mg.max((1,2))])
        j=np.argmax(mg[0][:,6]);print('  worst cell t=%.3f'%(ed[j]),[float('%.1e'%v) for v in mg[0][j]])
