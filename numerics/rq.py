import sys,numpy as np
from newk2 import *
class Rq(Two):
    def fg2(s,x,b,capD,cpT,c2=1.):
        """max softmin(C_Q - c2-weighted K) with cp fixed = cpT ; K_c = 1/2 p a p + c2/(8a)"""
        A=s.A;no=A.no;et,kx,la=x[:7],.03,x[8:];iv=no[1]-1
        _,_,_,_,cp0=s.parts(et,0.,kx);mu=cp0-cpT;CQ,CP,D,kap,cp=s.parts(et,mu,kx);a=1/(1+np.exp(-(la@s.H)));da=a*(1-a);G=np.zeros_like(x);es=[]
        for l in range(A.lmax+1):
            U,Gd=s.fn[l];U=U[no[l]:];Gd=Gd[no[l]:];k=.5*(Gd*(a*s.ww))@Gd.T+(U*(s.ww*(l*(l+1)*a/(2*s.rr**2)+c2/(8*a))))@U.T;es.append(np.linalg.eigh(CQ[l]-k)+(U,Gd))
        mn=min(e[0][0] for e in es);Z=sum(np.exp(-b*(e[0]-mn)).sum() for e in es);f=mn-np.log(Z)/b
        dmu=np.array([s.Vb[1][j][iv,iv] for j in range(7)])
        for l,(e,u,U,Gd) in enumerate(es):
            rho=(u*(np.exp(-b*(e-mn))/Z))@u.T;q=slice(no[l],None);t=((rho@Gd)*Gd).sum(0);n=((rho@U)*U).sum(0);G[8:]-=s.H@(s.ww*da*(.5*t+l*(l+1)/(2*s.rr**2)*n-c2*n/(8*a*a)))
            for j in range(7): G[j]+=-(rho*s.Vb[l][j][q,q]).sum()+dmu[j]*np.trace(rho)
        ex=max(0,D-capD);f-=4000*ex**2;G[:7]-=8000*ex*(s.DD@et);s.last=(mn,[float(e[0][0]) for e in es],D,mu,a,x[:7]);return -f,-G
if __name__=='__main__':
    A=make('Cl',9,3,9);O=Rq(A);x0=np.r_[.07,.2,-.05,0,0,.1,0,0,np.log(np.clip(.3*O.kn,.02,3))];bd=[(-3,3)]*7+[(0,0)]+[(-7,7)]*len(O.kn)
    f,g=O.fg2(x0,100,.0,.34);e=1e-5;print('gradcheck',max(abs((O.fg2(x0+e*d,100,0.,.34)[0]-O.fg2(x0-e*d,100,0.,.34)[0])/2/e-g@d) for d in np.eye(len(x0))[[0,3,9,12]]))
    for c2 in (1.,0.):
        for cpT in (.34,.3):
            for capD in (.02,.05,.1):
                x=x0
                for b in (100,400,2000): x=so.minimize(O.fg2,x,args=(b,capD,cpT,c2),jac=True,method='L-BFGS-B',bounds=bd,options=dict(maxiter=600)).x
                mn,es,D,mu,a,et=O.last;print('c2',c2,'cp',cpT,'D/2 %.3f mu %.3f'%(D,mu),'min R_Q',np.round(es,3),'a',np.round(1/(1+np.exp(-x[8:])),2),'eta',np.round(et,2),flush=True)
