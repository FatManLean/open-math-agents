import sys,json,os,time,numpy as np
from scal2 import *
class DS(S2):
    def alpha(s,rho): r=s.A.r;A=1/(4*rho);return np.where(r<=rho,A,1/(r+rho)-A)
    def ev(s,v,full=False):
        """v = x(9: eta6,mu,log kx,theta) , log rho, log s"""
        A=s.A;no=A.no;lm=A.lmax;b=A.bas;rho,sv=np.exp(v[9]),np.exp(v[10]);x=np.r_[v[:9],np.zeros(6)];x[7]=np.exp(x[7]);x[8]=abs(x[8]);al=s.alpha(rho);AL=[(b[l]*al[:,None]).T@b[l] for l in range(lm+1)]
        s._al=AL;s.prep(x);C=s.Cm;th=x[8];P0=s.P0;qq=P0.qq;Sy=s.SyQ
        H=P0.one([c+a/sv for c,a in zip(C,AL)])-(1+1/sv)*P0.W;pf=float(np.linalg.eigvalsh(Sy.T@H@Sy)[0]);out={};costs={};Ct=s.Ct;iv=s.jp
        for k,P in Ct.P.items():
            pp,qQ=P.pp,P.qq;m=~(pp|qQ);ii=pp|m;H=P.one(C)-P.W;D=sv*(P.W-P.one(AL));H2=H.copy();H2[np.ix_(m,m)]-=D[np.ix_(m,m)];Hi=H2[np.ix_(ii,ii)];out[k]=float(np.linalg.eigvalsh(Hi)[0])
            if full: out['M'+k]=float(np.linalg.eigvalsh(H2[np.ix_(m,m)])[0]);out['M0'+k]=float(np.linalg.eigvalsh(H[np.ix_(m,m)])[0]);out['PP'+k]=float(np.linalg.eigvalsh(H[np.ix_(pp,pp)])[0])
            if k=='1n' or min(out[j] for j in Ct.P if j in out)<=.002: continue
            L=P.L;v_=np.zeros(P.off[-1]);i=P.ch.index((1,1));v_[P.off[i]:P.off[i+1]]=np.outer(np.eye(len(C[1]))[iv],np.eye(len(C[1]))[iv]).ravel();Wv=P.W@v_;phi=aL(1,1,L)*4*np.pi/(2*L+1)*A.Y(L,A.p**2);Jv=np.zeros(P.off[-1])
            for j,(a,c) in enumerate(P.ch): Jv[P.off[j]:P.off[j+1]]=aL(a,c,L)*((b[a]*phi[:,None]).T@b[c]).ravel()
            aa=np.zeros(P.off[-1]);av=np.r_[np.zeros(no[1]),-s.m0];MM=np.zeros((len(C[1]),)*2);MM[:,iv]+=av;MM[iv,:]+=av;aa[P.off[i]:P.off[i+1]]=MM.ravel();pm=P.m;sol=lambda y:float(y[ii]@np.linalg.solve(Hi,y[ii]));x0=(1+th)*pm*(Wv-2*Jv);x1=(1+th)*pm*Wv
            if L==0:
                base=np.zeros(P.off[-1])
                for j,(a,c) in enumerate(P.ch): base[P.off[j]:P.off[j+1]]=(-1)**a*np.sqrt(2*a+1)*(s.Fb[a]-s.Vb[a]).ravel()
                costs[0,0]=('fix',sol(np.sqrt(2)*pm*base-(x0+aa)/np.sqrt(6)))
            else: costs[L,0]=('w',sol(x0+aa))
            costs[L,1]=('w',sol(x1+aa))
        em=min(out[k] for k in Ct.P);alw=s.gap0-A.eps*th;o=dict(pf=round(pf,4),sec={k:round(v,3) for k,v in out.items()},cp=round(float(s.cp),3),rho=round(float(rho),2),s=round(float(sv),3),Dc=round(float(s.Dc),4),allowed=round(float(alw),4),cost=None)
        if min(em,pf)<=.002: return -1+min(em,pf)-3*max(0,s.Dc-.05),o
        c=max(.5*sum(q if t=='fix' else ww[k]*q for k,(t,q) in costs.items()) for ww in Ct.ws)+s.Dc;o['cost']=round(float(c),4);return min(em,pf,alw-c),o
    def C(s,x):
        Cs,Dc,cp,kap=PF.C(s,x);no=s.A.no
        for l in (0,1):   # C_PQ := alpha_PQ ; then redo the kx correction of the QQ block
            o=slice(0,no[l]);q=slice(no[l],None);iv=no[1]-1
            if l==1:
                m_old=s.m0-Cs[1][iv,no[1]:];Cs[1][q,q]+=np.outer(m_old,m_old)/x[7]
            Cs[l][o,q]=s._al[l][o,q];Cs[l][q,o]=Cs[l][o,q].T
            if l==1: m=s.m0-Cs[1][iv,no[1]:];Cs[1][q,q]-=np.outer(m,m)/x[7]
        return Cs,Dc,cp,kap
    def __init__(s,lm,nb,name='Cl'):
        super().__init__(lm,nb,name);P=s.Ct.P['0'];n=len(P.W);Sy=[];b=s.A.bas;no=s.A.no
        for i,(a,c) in enumerate(P.ch):
            m=b[a].shape[1]
            for p in range(no[a],m):
                for q in range(p,m): v=np.zeros(n);v[P.off[i]+p*m+q]+=1;v[P.off[i]+q*m+p]+=1;Sy.append(v/np.linalg.norm(v))
        s.SyQ=np.array(Sy).T
if __name__=='__main__':
    tag,seed,lim,lm,nb=sys.argv[1],int(sys.argv[2]),float(sys.argv[3]),int(sys.argv[4]),int(sys.argv[5]);S=DS(lm,nb);x=np.array(json.load(open('pf4_w.json'))['x'])[:9];x[7]=np.log(x[7])
    for rho in (1.8,2.5,3.5):
        for sv in (.3,.6,1.,2.): print(rho,sv,S.ev(np.r_[x,np.log(rho),np.log(sv)],True)[1],flush=True)
    v=np.r_[x,np.log(2.3),np.log(.6)];sc=np.r_[np.full(6,.12),.05,.4,.12,.2,.4];st=cma(S.ev,v,sc,lim,f'dsch_{tag}.pkl',seed);print('END',st['best'],S.ev(st['bv'],True),st['bv'].round(3).tolist())
