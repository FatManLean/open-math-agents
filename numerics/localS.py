"""Best LOCAL one-body bound S0 = -1/2 div(a grad)+U with S0_x+S0_y >= 1/|x-y| (all pair functions), measured by R=C-S0 on P(valence) and on Q.
C is optimised too (eta, C_PQ free -> only the blocks P and Q matter, coupling handled by R_PQ:=0)."""
import sys,json,time,numpy as np,scipy.optimize as so
from gen_atom4 import *
from newk import quad
class L:
    def __init__(s,A,lp,nbp):
        s.A=A;s.rr,s.ww,s.fn=quad(A,10);nz=lambda f:f/f.sum();p2=A.p**2;s2=A.S[:,-1]**2;r=A.r;no=A.no
        s.DB=[p2,s2,nz(p2*r**2),nz(p2/r),nz(p2*r**4),nz(p2*r**8),nz(p2*r**16)];s.YB=[A.Y(0,f) for f in s.DB];s.DD=np.array([[f@y for y in s.YB] for f in s.DB])
        b=A.bas;s.Fb=[b[l].T@A.FP[l]@b[l] for l in range(A.lmax+1)];s.Ub=[(b[l]*A.U[:,None]).T@b[l] for l in range(A.lmax+1)];s.Vb=np.array([[ (b[l]*y[:,None]).T@b[l] for y in s.YB] for l in range(A.lmax+1)],dtype=object)
        s.kn=np.array([.05,.15,.3,.5,.8,1.2,1.7,2.3,3.,4.,5.5,8.,12.,18.,28.]);from scipy.interpolate import interp1d
        s.H=np.array([interp1d(np.log(s.kn),np.eye(len(s.kn))[i],bounds_error=False,fill_value=(np.eye(len(s.kn))[i][0],np.eye(len(s.kn))[i][-1]))(np.log(s.rr)) for i in range(len(s.kn))]);s.K=len(s.kn)
        # smooth pair basis (no orthogonality to P): even tempered r^{l+1}e^{-zr}, L=0 pairs (l l)
        s.pb=[]
        from scipy.interpolate import InterpolatedUnivariateSpline as Sp
        rg=np.r_[0,A.r,A.R]
        for l in range(lp+1):
            z=.22*(9/.22)**(np.arange(nbp)/(nbp-1));M=(A.r[:,None]**(l+1)*np.exp(-np.outer(A.r,z)))*A.sw[:,None];M/=np.linalg.norm(M,axis=0);u,sv,_=np.linalg.svd(M,full_matrices=False);M=u[:,sv>1e-4];U=[];G=[]
            for j in range(M.shape[1]): f=Sp(rg,np.r_[0,M[:,j]/A.sw,0],k=5);u=f(s.rr);U.append(u);G.append(f.derivative()(s.rr)-u/s.rr)
            s.pb.append((M,np.array(U),np.array(G)))
        s.off=np.cumsum([0]+[m[0].shape[1]**2 for m in s.pb]);n=s.off[-1];s.W=np.zeros((n,n))
        for i in range(lp+1):
            for j in range(i,lp+1):
                bl=0;B1,B2=s.pb[i][0],s.pb[j][0];f1=np.einsum('ra,rc->acr',B1,B2).reshape(-1,A.N)
                for k in range(abs(i-j),i+j+1,2):
                    if k>2*A.lmax: continue
                    g=ang(i,i,j,j,0,k)
                    if g: bl=bl+g*(f1@A.G[k]@f1.T)
                n1,n2=B1.shape[1],B2.shape[1];bl=bl.reshape(n1,n2,n1,n2).transpose(0,2,1,3).reshape(n1*n1,n2*n2);s.W[s.off[i]:s.off[i+1],s.off[j]:s.off[j+1]]=bl;s.W[s.off[j]:s.off[j+1],s.off[i]:s.off[i+1]]=bl.T
        # exchange-symmetric projector
        Sy=[]
        for i in range(lp+1):
            m=s.pb[i][0].shape[1]
            for a in range(m):
                for c in range(a,m): v=np.zeros(n);v[s.off[i]+a*m+c]+=1;v[s.off[i]+c*m+a]+=1;Sy.append(v/np.linalg.norm(v))
        s.Sy=np.array(Sy).T;s.Ws=s.Sy.T@s.W@s.Sy
    def mats(s,fnl,l,a,U): Uu,Gd=fnl;return .5*(Gd*(a*s.ww))@Gd.T+(Uu*(s.ww*(l*(l+1)*a/(2*s.rr**2)+U)))@Uu.T
    def fg(s,x,b,capD,wt=1.):
        A=s.A;no=A.no;K=s.K;et=x[:7];mu=x[7];la,Uc=x[8:8+K],x[8+K:8+2*K];a=np.exp(-np.logaddexp(0,-(la@s.H)));da=a*(1-a);U=Uc@s.H;iv=no[1]-1;p=A.p;G=np.zeros_like(x)
        VV=sum(e*y for e,y in zip(et,s.YB));Vb=[sum(e*v for e,v in zip(et,s.Vb[l])) for l in range(A.lmax+1)];Vpp=Vb[1][iv,iv];th=s.th
        def soft(es,b):
            mn=min(e[0] for e,_ in es);Z=sum(np.exp(-b*(e-mn)).sum() for e,_ in es);return mn-np.log(Z)/b,[(u*(np.exp(-b*(e-mn))/Z))@u.T for e,u in es],mn
        def kg(l,fnl,rho,sg):
            Uu,Gd=fnl;t=((rho@Gd)*Gd).sum(0);n=((rho@Uu)*Uu).sum(0);G[8:8+K]+=sg*(s.H@(s.ww*da*(.5*t+l*(l+1)/(2*s.rr**2)*n)));G[8+K:8+2*K]+=sg*(s.H@(s.ww*n))
        # Q block
        q=[slice(no[l],None) for l in range(A.lmax+1)];fQ=[(s.fn[l][0][no[l]:],s.fn[l][1][no[l]:]) for l in range(A.lmax+1)]
        es=[np.linalg.eigh((s.Fb[l]-(1+th)*s.Ub[l]-Vb[l])[q[l],q[l]]+mu*np.eye(len(fQ[l][0]))-s.mats(fQ[l],l,a,U)) for l in range(A.lmax+1)];f1,r1,m1=soft(es,b)
        for l in range(A.lmax+1):
            kg(l,fQ[l],r1[l],-1);G[7]+=np.trace(r1[l])
            for j in range(7): G[j]-=(r1[l]*s.Vb[l][j][q[l],q[l]]).sum()
        # valence P: 3p scalar cp - S0, 3s : -F+(1+th)(Fsp-Gsp)+V-mu-kap
        cp=(1+th)*(A.F0-.2*A.F2)-A.eps+Vpp-mu;kap=cp-(A.eps-Vpp+mu)+.03;js=no[0]-1;S=A.S
        fs=(s.fn[0][0][js:js+1],s.fn[0][1][js:js+1]);fp=(s.fn[1][0][iv:iv+1],s.fn[1][1][iv:iv+1]);S3=S[:,js]
        cs=-s.Fb[0][js,js]+(1+th)*((S3*A.Y0)@S3-(S3*p)@A.G[1]@(S3*p)/3)+Vb[0][js,js]-(mu+kap)
        vp=cp-s.mats(fp,1,a,U)[0,0];vs=cs-s.mats(fs,0,a,U)[0,0];f2,r2,m2=soft([(np.array([vp]),np.eye(1)),(np.array([vs]),np.eye(1))],b);wp,ws=r2[0][0,0],r2[1][0,0]
        kg(1,fp,r2[0],-1);kg(0,fs,r2[1],-1);dV=np.array([s.Vb[1][j][iv,iv] for j in range(7)]);dS=np.array([s.Vb[0][j][js,js] for j in range(7)])
        G[:7]+=wp*dV+ws*(dS-2*dV);G[7]+=-wp+ws*(-1+2-1+0)
        # d kap/d mu = -1 -1 = -2 ; cs has -(mu+kap) -> -1+2 = +1
        G[7]+=ws*1
        # pair operator
        H=np.zeros_like(s.W)
        for l,(M,Uu,Gd) in enumerate(s.pb): m=s.mats((Uu,Gd),l,a,U);I=np.eye(len(m));o=slice(s.off[l],s.off[l+1]);H[o,o]=np.kron(m,I)+np.kron(I,m)
        e,u=np.linalg.eigh(s.Sy.T@H@s.Sy-s.Ws);f3,r3,m3=soft([(e,u)],b);rho=s.Sy@r3[0]@s.Sy.T
        for l,(M,Uu,Gd) in enumerate(s.pb):
            m=len(Uu);o=slice(s.off[l],s.off[l+1]);r=rho[o,o].reshape(m,m,m,m);kg(l,(Uu,Gd),np.einsum('ijkj->ik',r)+np.einsum('ijil->jl',r),1)
        D=.5*et@s.DD@et;ex=max(0,D-capD);f=f1+f2+f3-4000*ex**2;G[:7]-=8000*ex*(s.DD@et);s.last=dict(RQ=[round(float(e_[0]),3) for e_,_ in es],R3p=round(float(vp),3),R3s=round(float(vs),3),pair=round(float(m3),3),total=round(float(m1+m2+m3),4),D=round(float(D),4),mu=round(float(mu),3),cp=round(float(cp),3));return -f,-G
if __name__=='__main__':
    th=float(sys.argv[1]);A=make('Cl',9,4,8);s=L(A,4,8);s.th=th;K=s.K;t=time.time()
    x=np.r_[.03,.16,0,0,0,0,0,.22,np.log(np.clip(.3*s.kn,.02,3)),1/(8*np.clip(.3*s.kn/(1+.3*s.kn),.02,1))]
    f,g=s.fg(x,60,.0);e=1e-5;rng=np.random.default_rng(0);print('gradcheck',max(abs((s.fg(x+e*d,60,0.)[0]-s.fg(x-e*d,60,0.)[0])/2/e-g@d) for d in rng.normal(size=(6,len(x)))),'pair dim',s.Ws.shape,flush=True)
    # scaled variables, repeated restarts from the best point
    sc=np.r_[np.full(7,.3),.1,np.full(K,.5),np.maximum(.1,.2/s.kn)]
    bd=[(-6,6)]*7+[(-10,20)]+[(-18,18)]*K+[(None,None)]*K;y=x/sc;rng=np.random.default_rng(1);best=(-9,y)
    F=lambda y,b:(lambda r:(r[0],r[1]*sc))(s.fg(y*sc,b,.03))
    while time.time()-t<float(sys.argv[2]):
        for b in (20,40,80,160,320,640):
            r=so.minimize(F,y,args=(b,),jac=True,method='L-BFGS-B',bounds=bd,options=dict(maxiter=400,maxcor=30,ftol=1e-13,gtol=1e-9));y=r.x
        F(y,640.);T=s.last['total']
        if T>best[0]: best=(T,y.copy());print('th',th,round(time.time()-t),s.last,flush=True);json.dump((y*sc).tolist(),open(f'localS_{th}.json','w'))
        y=best[1]+rng.normal(size=len(y))*.3*rng.random()
    x=best[1]*sc;print('a',np.round(np.exp(-np.logaddexp(0,-x[8:8+K])),2),'U',np.round(x[8+K:],2),'eta',np.round(x[:7],2))
