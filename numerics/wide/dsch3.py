"""D-scheme with extra virtual shells in the exact block.  zeta1 = (v'v' without PP) + v'R ,  Y = RR.
 -V(zeta1+Y) = -alpha terms - dV ;  dV>=0 pointwise ; CS with s(x,y) const.  R exact complement of v' ; v' = lowest eigenvectors of Q(C-alpha)Q ."""
import sys
from dsch import *
class DV(DS):
    kna=np.log(np.array([.6,1.2,2.,3.2,5.,9.]))
    def __init__(s,lm,nb,nv,name='Cl'):
        super().__init__(lm,nb,name);s.nv=nv;A=s.A;no=A.no;s.rm=[np.arange(b.shape[1])>=no[l]+nv[l] for l,b in enumerate(A.bas)];s.ix2={}
        for k,P in s.Ct.P.items():
            rr=np.zeros(len(P.W),bool)
            for i,(a,c) in enumerate(P.ch): rr[P.off[i]:P.off[i+1]]=(s.rm[a][:,None]&s.rm[c][None]).ravel()
            # exchange-(anti)symmetric reduction
            s.ix2[k]=rr
        P=s.Ct.P['0'];Sy=[];n=len(P.W)
        for i,(a,c) in enumerate(P.ch):
            m=A.bas[a].shape[1]
            for p in range(no[a]+nv[a],m):
                for q in range(p,m): v=np.zeros(n);v[P.off[i]+p*m+q]+=1;v[P.off[i]+q*m+p]+=1;Sy.append(v/np.linalg.norm(v))
        s.SyR=np.array(Sy).T;s.W0={k:P.W.copy() for k,P in s.Ct.P.items()}
    def afun(s,v):
        r=s.A.r;f=s.alpha(np.exp(v[9]))+np.interp(np.log(r),s.kna,v[11:17]);g=np.r_[0.,r,1e6];fe=np.r_[f[0],f,f[-1]];fc=np.min(1/(r[:,None]+g[None]+1e-12)-fe[None],axis=1)
        return .5*(f+fc)
    def ev(s,v,full=False):
        A=s.A;no=A.no;lm=A.lmax;b=A.bas;sv=np.exp(v[10]);assert len(v)==17+s.nv[0]+s.nv[1];x=np.r_[v[:9],np.zeros(6)];x[7]=np.exp(x[7]);x[8]=abs(x[8]);al=s.afun(v);AL=[(b[l]*al[:,None]).T@b[l] for l in range(lm+1)];s._al=AL;s.prep(x);C=s.Cm;th=x[8];U=[]
        for l in range(lm+1):
            n=len(C[l]);u=np.eye(n);q=slice(no[l],n)
            if s.nv[l]: u[q,q]=np.linalg.eigh((C[l]-AL[l])[q,q])[1]
            U.append(u)
        rot=lambda X:[U[l].T@X[l]@U[l] for l in range(lm+1)];C=rot(C);AL=rot(AL);kk=17
        for l in (0,1):
            for j in range(s.nv[l]): C[l][no[l]-1,no[l]+j]+=v[kk];C[l][no[l]+j,no[l]-1]+=v[kk];kk+=1
        ;Fb=rot(s.Fb);Vb=rot(s.Vb);out={};costs={};Ct=s.Ct;iv=s.jp;m0=U[1][no[1]:,no[1]:].T@s.m0;bb=[b[l]@U[l] for l in range(lm+1)];W={}
        for k,P in Ct.P.items():
            T=np.zeros_like(s.W0[k])
            for i,(a,c) in enumerate(P.ch): o=slice(P.off[i],P.off[i+1]);T[o,o]=np.kron(U[a],U[c])
            W[k]=T.T@s.W0[k]@T
        P0=s.P0;Sy=s.SyR;H=P0.one([c+a/sv for c,a in zip(C,AL)])-(1+1/sv)*W['0'];pf=float(np.linalg.eigvalsh(Sy.T@H@Sy)[0]);rr0=float(np.linalg.eigvalsh(Sy.T@(P0.one(C)-W['0'])@Sy)[0])
        for k,P in Ct.P.items():
            pp,qQ=P.pp,P.qq;rr=s.ix2[k];z1=~(pp|rr);ii=~rr;Wd=W[k].copy();Wd[np.ix_(pp,qQ)]=0;Wd[np.ix_(qQ,pp)]=0;H=P.one(C)-Wd;D=sv*(W[k]-P.one(AL));H2=H.copy();H2[np.ix_(z1,z1)]-=D[np.ix_(z1,z1)];Hi=H2[np.ix_(ii,ii)];out[k]=float(np.linalg.eigvalsh(Hi)[0])
            if full: out['z'+k]=float(np.linalg.eigvalsh(H2[np.ix_(z1,z1)])[0]);out['z0'+k]=float(np.linalg.eigvalsh(H[np.ix_(z1,z1)])[0])
            if k=='1n' or min(out[j] for j in Ct.P if j in out)<=.002: continue
            L=P.L;v_=np.zeros(P.off[-1]);i=P.ch.index((1,1));v_[P.off[i]:P.off[i+1]]=np.outer(np.eye(len(C[1]))[iv],np.eye(len(C[1]))[iv]).ravel();Wv=W[k]@v_;phi=aL(1,1,L)*4*np.pi/(2*L+1)*A.Y(L,A.p**2);Jv=np.zeros(P.off[-1])
            for j,(a,c) in enumerate(P.ch): Jv[P.off[j]:P.off[j+1]]=aL(a,c,L)*((bb[a]*phi[:,None]).T@bb[c]).ravel()
            aa=np.zeros(P.off[-1]);av=np.r_[np.zeros(no[1]),-m0];MM=np.zeros((len(C[1]),)*2);MM[:,iv]+=av;MM[iv,:]+=av;aa[P.off[i]:P.off[i+1]]=MM.ravel();pm=P.m;sol=lambda y:float(y[ii]@np.linalg.solve(Hi,y[ii]));x0=(1+th)*pm*(Wv-2*Jv);x1=(1+th)*pm*Wv
            if L==0:
                base=np.zeros(P.off[-1])
                for j,(a,c) in enumerate(P.ch): base[P.off[j]:P.off[j+1]]=(-1)**a*np.sqrt(2*a+1)*(Fb[a]-Vb[a]).ravel()
                costs[0,0]=('fix',sol(np.sqrt(2)*pm*base-(x0+aa)/np.sqrt(6)))
            else: costs[L,0]=('w',sol(x0+aa))
            costs[L,1]=('w',sol(x1+aa))
        em=min(out[k] for k in Ct.P);alw=s.gap0-A.eps*th;o=dict(pf=round(pf,4),rr0=round(rr0,3),sec={k:round(v,3) for k,v in out.items()},cp=round(float(s.cp),3),rho=np.round(np.exp(v[9]),2),s=round(float(sv),3),Dc=round(float(s.Dc),4),allowed=round(float(alw),4),cost=None)
        if min(em,pf)<=.002: return -1+min(em,pf)-3*max(0,s.Dc-.05),o
        c=max(.5*sum(q if t=='fix' else ww[k]*q for k,(t,q) in costs.items()) for ww in Ct.ws)+s.Dc;o['cost']=round(float(c),4);return min(em,pf,alw-c),o
if __name__=='__main__':
    tag,seed,lim,lm,nb,nv=sys.argv[1],int(sys.argv[2]),float(sys.argv[3]),int(sys.argv[4]),int(sys.argv[5]),eval(sys.argv[6]);S=DV(lm,nb,nv);x=np.array(json.load(open('pf4_w.json'))['x'])[:9];x[7]=np.log(x[7])
    ne=nv[0]+nv[1];v=np.r_[x,np.log(1.5),np.log(.4),np.zeros(6),np.zeros(ne)]
    for src in sys.argv[7:]:
        if os.path.exists(src): o_=pickle.load(open(src,'rb'))['bv'];v[:min(11,len(o_))]=o_[:11];(len(o_)>=17) and v.__setitem__(slice(11,17),o_[11:17])
    print(S.ev(v,True),flush=True);sc=np.r_[np.full(6,.12),.05,.4,.12,.2,.4,np.full(6,.03),np.full(ne,.05)];st=cma(S.ev,v,sc,lim,f'dsch3_{tag}.pkl',seed);print('END',st['best'],S.ev(st['bv'],True),st['bv'].round(3).tolist())
