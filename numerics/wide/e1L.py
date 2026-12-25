"""E1 at theta=0: exact block l<=L(y), coupling to the tail paid by delta*angular energy, tail l>L by a radial local bound; or purely local bound (L=-1) at large y"""
import sys
from e1n import *
from numpy.polynomial.legendre import leggauss,legval
from scipy.special import lpmv,gammaln
from scipy.optimize import minimize
tt,wt=leggauss(140)
def ylm(LX,m,t): return np.array([np.sqrt((2*l+1)/2*np.exp(gammaln(l-m+1)-gammaln(l+m+1)))*lpmv(m,l,t) for l in range(m,LX+1)])
def Tw(r,y,m,L,de,LX=70):
    rl=np.minimum(r,y);rg=np.maximum(r,y);Y=ylm(LX,m,tt);nl=L-m+1;V=np.zeros((nl,LX-L,len(r)))
    for k in range(0,LX+L+1):
        Pk=legval(tt,np.eye(LX+L+1)[k]);A3=(Y[:nl]*Pk*wt)@Y[nl:].T
        if np.abs(A3).max()<1e-12: continue
        V+=A3[:,:,None]*(rl**k/rg**(k+1))[None,None]
    lp=np.arange(L+1,LX+1);V*=np.sqrt(2/(de*lp*(lp+1)))[None,:,None];return np.einsum('ikr,jkr->ijr',V,V)*r**2
kk6=np.geomspace(.03,30,16)
class E1L:
    def __init__(s,g,ys,Ls,des,c):
        """g: NF with lm>=max L"""
        s.g=g;s.Q=g.F.Q;s.ys=ys;s.n=len(ys);s.Ls=Ls;s.des=des;s.c=c;s.LM=g.lm;Q=s.Q;s.no=list(g.no)+[0]*20;s.H=np.array([np.interp(Q.r,ys,np.eye(s.n)[i]) for i in range(s.n)]);s.M0=[]
        A=g.F.A;S0=A.lmax
        for y,L,de in zip(ys,Ls,des):
            row=[]
            for m in range(min(L,1)+1):
                A.lmax=L;V=Vy(g.F,y,m);ls=list(range(m,L+1));T=Tw(Q.r,y,m,L,de);off=np.cumsum([0]+[Q.U[l].shape[0] for l in ls]);M=-c*V
                for i,l in enumerate(ls):
                    for j,l2 in enumerate(ls): M[off[i]:off[i+1],off[j]:off[j+1]]-=(Q.U[l]*(c**2*T[i,j]*Q.w))@Q.U[l2].T
                row.append((ls,off,M))
            s.M0.append(row)
        A.lmax=S0
    def solve(s,C,s_=.05,tmax=60,init=None,tr=.1):
        Q=s.Q;no=s.no;n=s.n;H=s.H;Lm=max(s.Ls);NV=2*n;HU=[np.array([(Q.U[l]*(H[i]*Q.w))@Q.U[l].T for i in range(n)]) for l in range(Lm+1)];HN=[]
        for l in range(Lm+1): h=HU[l].copy();h[:,:no[l],:]=0;h[:,:,:no[l]]=0;HN.append(h*(1+s_))
        P=[np.diag((np.arange(len(C[l]))<no[l])*1.) for l in range(Lm+1)]
        def cuts(z,nc=2):
            D=[C[l]-np.tensordot(z[:n],HN[l],1)-np.tensordot(z[n:],HU[l],1) for l in range(Lm+1)];A_=[];R=[];low=[]
            for iy in range(n):
                for ls,off,M0 in s.M0[iy]:
                    M=M0+sl.block_diag(*[D[l]+z[iy]*P[l] for l in ls])+z[n+iy]*np.eye(len(M0));e,u=np.linalg.eigh(M);low.append(e[0])
                    for k in range(nc):
                        g=np.zeros(NV);g[n+iy]=1
                        for j,l in enumerate(ls):
                            uu=u[off[j]:off[j+1],k];g[iy]+=np.sum(uu[:no[l]]**2);g[:n]-=np.einsum('a,iab,b->i',uu,HN[l],uu);g[n:]-=np.einsum('a,iab,b->i',uu,HU[l],uu)
                        A_.append(g);R.append(e[k]-g@z)
            return np.array(A_),np.array(R),np.array(low)
        z=np.r_[.3*np.exp(-(s.ys/1.)**2),.25*np.exp(-s.ys/3)] if init is None else init.copy();z[n-1]=z[2*n-1]=0;best=(-9,z,None);AA=np.zeros((0,NV));RR=np.zeros(0);t0=time.time();up=9;trr=tr
        while time.time()-t0<tmax:
            a,r,low=cuts(z);v=low.min()
            if v>best[0]+1e-5: best=(v,z.copy(),low);trr=min(trr*1.4,.5)
            else: trr=max(trr*.8,2e-3)
            AA=np.r_[AA,a][-4000:];RR=np.r_[RR,r][-4000:];zb=best[1];lo=zb-trr;hi=zb+trr;lo[:n]=np.maximum(lo[:n],0);lo[[n-1,2*n-1]]=hi[[n-1,2*n-1]]=0
            q=np.zeros(NV+1);q[-1]=-1;so_=linprog(q,A_ub=np.c_[-AA,np.ones(len(AA))],b_ub=RR,bounds=[*zip(lo,hi),(None,None)],method='highs')
            if so_.x is None: break
            z=so_.x[:-1];up=so_.x[-1]
            if up-best[0]<1e-4 and trr>.05: break
        s.z=best[1];s.C=C;s.s_=s_;return best,up
    def D(s,l,y):
        Q=s.Q;n=s.n;U=Q.U[l];no=s.no[l];nu=s.z[:n]@s.H;rh=s.z[n:]@s.H;M=s.C[l]-(U*(Q.w*rh))@U.T;q=slice(no,None);M[q,q]-=(1+s.s_)*(U[q]*(Q.w*nu))@U[q].T;return M+np.diag((np.arange(len(M))<no)*np.interp(y,s.ys,s.z[:n])+np.interp(y,s.ys,s.z[n:]))
    def loc(s,y,L,de,ramp,z0=None,betas=(30,100,300),it=60):
        """tail l>L: D_l - delta l(l+1)/2r^2 - K >= ?"""
        Q=s.Q;c=s.c;r=Q.r;ra,rb,Ra,Rb=ramp;al=np.clip((r-ra)/(rb-ra),0,1)*np.clip((Rb-r)/(Rb-Ra),0,1);ex=np.where(al<1,c*(1-al)/np.maximum(np.abs(r-y),1e-9),0)+.5*c*(((r>ra)&(r<rb))/(rb-ra)+((r>Ra)&(r<Rb))/(Rb-Ra));ls=list(range(L+1,s.LM+1));C2=[s.D(l,y)-(Q.U[l]*((ex+de*l*(l+1)/2/r**2)*Q.w))@Q.U[l].T for l in ls];lr=np.log(r);lk=np.log(kk6);nn=len(kk6);idx=np.clip(np.searchsorted(lk,lr)-1,0,nn-2);t=np.clip((lr-lk[idx])/(lk[idx+1]-lk[idx]),0,1)
        def ev(z,beta):
            a=np.exp((1-t)*z[idx]+t*z[idx+1]);E=[];V=[]
            for j,l in enumerate(ls):
                G=Q.G[l];U=Q.U[l];K=.5*(G*(a*Q.w))@G.T+(U*(Q.w*(l*(l+1)*a/(2*r**2)+al**2*c*c/(2*a))))@U.T;ee,u=np.linalg.eigh(C2[j]-K);E.append(ee);V.append(u)
            em=min(x[0] for x in E);Z=0;gr=np.zeros(len(r))
            for j,l in enumerate(ls):
                ww=np.exp(-beta*(E[j]-em));k=ww>1e-10;Z+=ww.sum();uu=V[j][:,k].T@Q.U[l];gp=V[j][:,k].T@Q.G[l];gr+=ww[k]@(.5*gp**2+l*(l+1)/(2*r**2)*uu**2-al**2*c*c*uu**2/(2*a**2))
            gr=-gr*Q.w/Z*a;return -(em-np.log(Z)/beta),-(np.bincount(idx,gr*(1-t),nn)+np.bincount(idx,gr*t,nn)),em,[round(float(x[0]),3) for x in E]
        z=np.log(np.where(kk6<ra,2e-4,np.clip(c*kk6/(L+2.5),.02,.9))) if z0 is None else z0
        for bb in betas: z=minimize(lambda q:ev(q,bb)[:2],z,jac=True,method='L-BFGS-B',bounds=[(-12.,.0)]*nn,options=dict(maxiter=it)).x
        o=ev(z,betas[-1]);return o[2],o[3],np.exp(z)
    def best_loc(s,y,L,de):
        b=(-9,)
        for f in ((-.02,-.01,1.5,4.),(-.02,-.01,3.,9.),(.05,.3,1.5,4.),(.05,.3,3.,9.),(.2,.6,1.5,3.),(.2,.6,2.5,6.),(.35,.85,1.3,2.5),(.35,.85,2.,5.)):
            o=s.loc(y,L,de,tuple(q*y for q in f));b=max(b,(o[0],f,o[1]),key=lambda q:q[0])
        return b
def load(fn,LM,ext=(.12,60,8)):
    v=pickle.load(open(fn,'rb'))['bv'];w=np.zeros(14);w[:6]=v[:6];w[6]=v[6];w[7]=np.log(2e-4);w[9:14]=v[7:12];g=NF(LM,(4,)*(LM+1),(.25,40),ext=ext);g.fitW();g.mix={(1,0):'m0',(0,0):'zero'};g.S.prep(getx('F',w));return g,[c.copy() for c in g.S.Cm]
if __name__=='__main__':
    ys=np.r_[.03,.08,.14,.22,.32,.45,.62,.85,1.15,1.6,2.2,3.,4.2,6.,8.5,12.,18.,28.];n=len(ys);LM=int(sys.argv[2]);g,C=load(sys.argv[1],LM);c=.505
    for Lf in eval(sys.argv[3]):
        Ls=[min(LM-1,Lf(y)) for y in ys];de=[.45 if y<5 else .3 for y in ys];e=E1L(g,ys,Ls,de,c);b,up=e.solve(C,tmax=70);print('Ls',Ls,'t %.4f up %.4f'%(b[0],up),flush=True)
        for y,L,d in zip(ys[:-1],Ls,de): o=e.best_loc(y,L,d);print('   y',y,'L',L,'tail %.3f'%o[0],o[1],o[2][:3],flush=True)
