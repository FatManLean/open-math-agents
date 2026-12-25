import sys,numpy as np,scipy.optimize as so,time,json,warnings
warnings.filterwarnings('ignore')
from newk import *
class Two(One):
    def fg(s,x,b,capD,pen=400.):
        """maximise softmin(R_Q)+softmin(R_P) with D/2<=capD ; x=[eta(7), log kx, la]; mu fixed 0 (irrelevant for the sum)"""
        A=s.A;no=A.no;et,kx,la=x[:7],np.exp(x[7]),x[8:];CQ,CP,D,kap,cp=s.parts(et,0.,kx);K,a=s.K(la);iv=no[1]-1;da=a*(1-a);G=np.zeros_like(x);tot=0
        def soft(Ms):
            es=[np.linalg.eigh(M) for M in Ms];mn=min(e[0] for e,_ in es);Z=sum(np.exp(-b*(e-mn)).sum() for e,_ in es);return mn-np.log(Z)/b,[(U*(np.exp(-b*(e-mn))/Z))@U.T for e,U in es],mn
        fq,rq,mq=soft([CQ[l]-K[l][no[l]:,no[l]:] for l in range(A.lmax+1)]);fp,rp,mp=soft([CP[l]-K[l][:no[l],:no[l]] for l in (0,1)])
        def kg(l,U,Gd,rho): # d(-K)/d la
            t=((rho@Gd)*Gd).sum(0);n=((rho@U)*U).sum(0);return -(s.H@(s.ww*da*(.5*t+l*(l+1)/(2*s.rr**2)*n-n/(8*a*a))))
        for l in range(A.lmax+1):
            U,Gd=s.fn[l];G[8:]+=kg(l,U[no[l]:],Gd[no[l]:],rq[l]);q=slice(no[l],None)
            for j in range(7): G[j]-=(rq[l]*s.Vb[l][j][q,q]).sum()
        dV=np.array([s.Vb[1][j][iv,iv] for j in range(7)]);trP=np.trace(rp[0])+np.trace(rp[1][:iv,:iv]);o0=slice(0,no[0]);o1=slice(0,iv)
        for l in (0,1):
            U,Gd=s.fn[l];G[8:]+=kg(l,U[:no[l]],Gd[:no[l]],rp[l])
        for j in range(7): G[j]+=(rp[0]*s.Vb[0][j][o0,o0]).sum()+(rp[1][:iv,:iv]*s.Vb[1][j][o1,o1]).sum()+rp[1][iv,iv]*dV[j]-2*dV[j]*trP
        G[7]-=trP*kx
        f=fq+fp-pen*max(0,D-capD)**2*10;G[:7]-=pen*20*max(0,D-capD)*(s.DD@et)
        s.last=(mq,mp,D,kap,cp,a);return -f,-G
def run(A,capD,tries=1):
    O=Two(A);x=np.r_[.09,.26,-.02,-.02,-.07,.02,0,-3.,np.log(np.clip(.3*O.kn,.02,3))]
    bd=[(-3,3)]*7+[(np.log(.03),1)]+[(-7,7)]*len(O.kn)
    for b in (100,400,1500,5000): x=so.minimize(O.fg,x,args=(b,capD),jac=True,method='L-BFGS-B',bounds=bd,options=dict(maxiter=800)).x
    return O,x
if __name__=='__main__':
    nm=sys.argv[1];A=make(nm,9,3,9)
    O=Two(A);x=np.r_[.09,.26,-.02,-.02,-.07,.02,0,-3.,np.log(np.clip(.3*O.kn,.02,3))];f,g=O.fg(x,100,.0);e=1e-5
    print('gradcheck',max(abs((O.fg(x+e*d,100,0.)[0]-O.fg(x-e*d,100,0.)[0])/2/e-g@d) for d in np.eye(len(x))))
    for capD in (.0,.02,.04,.06):
        O,x=run(A,capD);mq,mp,D,kap,cp,a=O.last;q,p,*_=O.ev(np.r_[x[:7],0,np.exp(x[7]),x[8:]])
        print(nm,'D/2<=',capD,'sum of min eigs %.4f'%(mq+mp),'Q',np.round(q,4),'P',np.round(p,4),'eta',np.round(x[:7],3),'a',np.round(1/(1+np.exp(-x[8:])),3),'K3p %.3f cp(mu=0) %.3f'%(O.K(x[8:])[0][1][A.no[1]-1,A.no[1]-1],cp),flush=True)
