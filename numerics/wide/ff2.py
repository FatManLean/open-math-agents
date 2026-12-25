"""second, independent check of the full fibre: finite elements for every y, C nonlocal = Q F Q + P C P + cross, channels up to LL"""
from ff1 import *
from richfe import YB
from fe import FE
class CF:
    """C as operator on the FE basis of YB (no projection)"""
    def __init__(s,k):
        s.k=k;s.f=FE(k);S=k.g.S;Q=k.Q;r=np.r_[0,Q.r];s.no=k.no;s.C=S.Cm;s.pf=[];s.cf=[]
        for l in (0,1):
            n=s.no[l];U=Q.U[l];s.pf.append([np.r_[0,U[i]] for i in range(n)]);s.cf.append([np.r_[0,s.C[l][i,n:]@U[n:]] for i in range(n)])
        s.rg=r
    def basis(s,y,n=5,split=1):
        b=YB(s.f,y,lm=2,n=n,split=split);U,G=b.Q.U[2],b.Q.G[2];rq,w=b.Q.r,b.Q.w;UR=s.f.U(np.maximum(b.rq,1e-6));UR[0]=0;b.FU,b.FG=U,G;b.UR=UR;b.Cl=[]
        for l in range(9):
            H=.5*(G*w)@G.T+(U*((UR+l*(l+1)/(2*rq*rq))*w))@U.T
            if l<2:
                P=np.array([U@(w*np.interp(rq,s.rg,p)) for p in s.pf[l]]);c=np.array([U@(w*np.interp(rq,s.rg,q)) for q in s.cf[l]]);nn=s.no[l];N=np.linalg.inv(P@P.T);PP=P.T@N@P;Q_=np.eye(len(H))-PP;H=Q_@H@Q_+P.T@s.C[l][:nn,:nn]@P+P.T@(c@Q_)+(c@Q_).T@P
            b.Cl.append(H)
        return b
def low(cf,b,y,tv,LL,ms=(0,1,2)):
    U=b.FU;r,w=b.Q.r,b.Q.w;n=len(U);lo=np.minimum(r,y);hi=np.maximum(r,y);out=[];X=(U*(tv*w))@U.T;pw=[(U*(lo**q/hi**(q+1)*w))@U.T for q in range(2*LL+1)]
    for m in ms:
        ls=range(m,LL+1);H=np.zeros((n*len(ls),)*2)
        for i,l in enumerate(ls):
            H[i*n:(i+1)*n,i*n:(i+1)*n]+=b.Cl[l]+X
            for j,l2 in enumerate(ls):
                for q in range(abs(l-l2),l+l2+1,2): H[i*n:(i+1)*n,j*n:(j+1)*n]-=.5*ck(l,q,l2,m)*pw[q]
        out.append(sl.eigh(H,eigvals_only=True,subset_by_index=[0,0])[0])
    return out
if __name__=='__main__':
    for tag in sys.argv[1].split(','):
        v=pickle.load(open('ofb_%s.pkl'%tag,'rb'))['bv'];t0=time.time()
        for lm,EXT in ((3,(.08,60,8)),(4,(.08,60,12))):
            t,x,lo_,k=run(v,lm=lm,EXT=EXT,nb=(4,)*5,show=False);cf=CF(k);kn=k.ys;X=np.zeros((len(kn),)*2);I=[i for i in range(len(kn)) for j in range(i)];J=[j for i in range(len(kn)) for j in range(i)];X[I,J]=x;X[J,I]=-x;S=k.g.S;res=[]
            for y in (.02,.05,.1,.17,.26,.4,.56,.8,1.05,1.36,1.8,2.4,3.2,4.3,6.,8.7,12.,18.,30.):
                b=cf.basis(y);tv=np.interp(b.Q.r,kn,X@np.array([np.interp(y,kn,np.eye(len(kn))[i]) for i in range(len(kn))]));res.append((y,)+tuple(round(float(e),4) for LL in (4,8) for e in low(cf,b,y,tv,LL,(0,1) if LL==4 else (0,))))
            print(tag,'basis run lm',lm,'t %.4f'%t,'gap0 %.4f D %.4f'%(S.gap0,S.Dc),'%.0fs'%(time.time()-t0));print('   (y, L4 m0, L4 m1, L8 m0)',res,flush=True)
