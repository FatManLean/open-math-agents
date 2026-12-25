"""S3 with v' = P + span of given STO primitives (exponents are parameters); residual (C v)_R included in N."""
import sys
from s3b import *
class D3(B3):
    def setC(s,x,prim=None):
        if prim is not None: s.prim=prim
        A=s.A;lm=s.lm;no=A.no;U0=[]
        # rotation: virtual v' = prims projected on Q
        s._nv_save=s.nv
        super_nv=s.nv
        B3.setC(s,x)          # builds C in the original basis (s.U from C-phi, replaced below)
        # recover C in the original basis
        C=[s.U[l]@s.Cr[l]@s.U[l].T for l in range(lm+1)];U=[]
        for l in range(lm+1):
            n=len(C[l]);u=np.eye(n);q=slice(no[l],n);k=s.nv[l]
            if k:
                M=np.array([(A.r**(l+1)*A.r**p*np.exp(-z*A.r)*A.sw) for z,p in s.prim[l]]).T;Mc=(A.bas[l].T@M)[no[l]:];Mc/=np.linalg.norm(M,axis=0);w,_=np.linalg.qr(Mc);w=w[:,:k];pr=w@w.T;Cq=C[l][q,q];e,t=np.linalg.eigh(w.T@Cq@w);w=w@t
                ee,tt=np.linalg.eigh((np.eye(n-no[l])-pr)@Cq@(np.eye(n-no[l])-pr)+1e6*pr);u[q,q]=np.concatenate([w,tt[:,:n-no[l]-k]],1)
            else: u[q,q]=np.linalg.eigh(C[l][q,q])[1]
            U.append(u)
        s._apply(U,C)
    def _apply(s,U,C):
        A=s.A;lm=s.lm;s.U=U;s.Cr=[U[l].T@C[l]@U[l] for l in range(lm+1)];s.vb=[A.bas[l]@U[l] for l in range(lm+1)];s.fnr=[(U[l].T@s.fn[l][0],U[l].T@s.fn[l][1]) for l in range(lm+1)]
        et=s.x[:6];Vb=[sum(e*v[l] for e,v in zip(et,s.Vbj)) for l in range(lm+1)];s.FV=[U[l].T@(s.Fb[l]-Vb[l])@U[l] for l in range(lm+1)]
        vb=s.vb;sh=s.sh;ns=len(sh);kM=2*lm;v=np.array([vb[l][:,j] for l,j in sh]);s.v=v
        s.dirp=np.zeros((ns,ns,kM+1,A.N))
        for i in range(ns):
            for j in range(i,ns):
                for k in range(abs(sh[i][0]-sh[j][0]),min(kM,sh[i][0]+sh[j][0])+1,2): s.dirp[i,j,k]=s.dirp[j,i,k]=A.G[k]@(v[i]*v[j])
        s.xg=[[None]*(kM+1) for _ in range(ns)]
        for i in range(ns):
            for k in range(kM+1): s.xg[i][k]={lx:(vb[lx]*v[i][:,None]).T@A.G[k] for lx in range(lm+1) if (lx+sh[i][0]+k)%2==0 and abs(lx-sh[i][0])<=k<=lx+sh[i][0]}
        s.res=np.array([vb[l][:,s.rm[l]]@s.Cr[l][j,s.rm[l]] for l,j in sh])
    def Npot(s,om):
        A=s.A;sh=s.sh;n=len(sh);N=A.N;out={};lmx=max(l for l,_ in sh);w=1/(om[:,None]+om[None]);vr=s.v
        for m in range(lmx+1):
            Nm=np.zeros((N,n,n))
            for l2 in range(m,s.kmax+1):
                F=np.zeros((n,N,N));act=[]
                for i,(l,j) in enumerate(sh):
                    if l<m: continue
                    for k in range(abs(l-l2),min(l+l2,s.kmax)+1,2):
                        a=Aang(l,m,k,l2)
                        if a: F[i]+=a*s.gk[k]*vr[i][None]
                    if l==l2: F[i]-=s.res[i][None]
                    act.append(i)
                vp=[i for i,(l,_) in enumerate(sh) if l==l2];Fa=F[act];G=np.einsum('ixy,jxy,xy->xij',Fa,Fa,w,optimize=True)
                if vp:
                    B=vr[vp];X=np.einsum('ixy,by,xy->xib',Fa,B,w,optimize=True);S=np.einsum('by,cy,xy->xbc',B,B,w,optimize=True);G-=np.einsum('xib,xbc,xjc->xij',X,np.linalg.inv(S),X,optimize=True)
                Nm[np.ix_(range(N),act,act)]+=G
            out[m]=Nm
        return out,None
def dflt(name,nv):
    if name=='F': z=dict(s=[1.3,2.2,4.0,8.,.8],p=[1.2,2.4,5.,.7],d=[1.8,3.3,1.0,6.],f=[2.4,4.2],g=[3.])
    else: z=dict(s=[.8,1.5,2.6,5.,10.],p=[.8,1.5,3.,6.],d=[1.1,2.0,3.6,.6],f=[1.5,2.8],g=[2.])
    return [[(z[c][i],0) for i in range(nv[l])] for l,c in enumerate('spdfg') if l<len(nv)]+[[]]*(len(nv)-5)
def pack(pr): return np.array([np.log(z) for l in pr for z,_ in l])
def unpack(v,nv):
    o=[];i=0
    for l in range(len(nv)): o.append([(float(np.exp(v[i+j])),0) for j in range(nv[l])]);i+=nv[l]
    return o
def main(name,tag,lim,lm,nb,nv,src,seed,zr):
    kn=[.03,.12,.3,.6,1.1,1.8,2.8,4.5,8.,16.] if name=='F' else [.03,.12,.35,.8,1.6,2.6,4.,6.5,11.,22.]
    B=D3(name,lm,nb,nv,zr=zr,kn=kn);t0=time.time();K=len(kn);fn=f's3d_{tag}.json';rk=np.exp(B.kn)
    sc=lambda o:(-1+o['eig']) if o['cost'] is None else min(o['eig'],o['allowed']-o['cost'])
    d=json.load(open(fn if os.path.exists(fn) else src));x=np.array(d['x'])[:14];z=np.array(d['z']) if 'z' in d else pack(dflt(name,nv))
    fast=((0,0,1),(1,0,1),(1,0,-1),(2,0,1));occ=sum(B.A.no)
    wt=np.array([1. if p else .25 for p in B.nP])
    def pre(y,it):
        p=sum(w*(2*l+1)*B.fnr[l][0][j]**2 for w,(l,j) in zip(wt,B.sh))/4;return B.pre(y,p=p,it=it)
    B.setC(x,unpack(z,nv))
    if 'y' in d and len(d['y'])==2*K: y=np.array(d['y'])
    else: y,lam=pre(np.r_[np.log(np.clip(.12*rk,.01,2.)),np.log(np.clip(.6/rk,.03,3.))],400)
    o=B.ev(y,parts=True);best=sc(o);print('start',best,o,'om',np.exp(y[K:]).round(3),round(time.time()-t0,1),flush=True);rng=np.random.default_rng(seed);sx=np.r_[np.full(6,.06),.03,.03,0. if name=='F' else .1,np.full(5,.12)];w=1.;last=0;n=0
    while time.time()-t0<lim:
        n+=1;t=rng.random();xn,yn,zn=x,y,z
        if t<.35: xn=x+w*sx*rng.normal(size=14)*(rng.random(14)<.4)
        elif t<.6: zn=z+.15*w*rng.normal(size=len(z))*(rng.random(len(z))<.4)
        else: yn=y+.4*w*rng.normal(size=2*K)*(rng.random(2*K)<.3)
        if xn[7]<.008 or xn[8]<0: continue
        try:
            if t<.6:
                B.setC(xn,unpack(zn,nv));o=B.ev(yn,fast);q=sc(o)
                if q<best and q>best-1: y2,lam=pre(yn,10);o1=B.ev(y2,fast);q1=sc(o1);yn,o,q=(y2,o1,q1) if q1>q else (yn,o,q)
            else: o=B.ev(yn,fast);q=sc(o)
        except np.linalg.LinAlgError: B.setC(x,unpack(z,nv));continue
        if q>best:
            best,x,y,z=q,xn,yn,zn;w=min(1.5,w*1.25);json.dump(dict(x=x.tolist(),y=y.tolist(),z=z.tolist(),out=str(o),nv=nv,lm=lm,nb=nb,zr=zr,kn=kn),open(fn,'w'))
            if time.time()-last>30: last=time.time();print(round(time.time()-t0),n,'%.4f'%best,o.get('sec'),o.get('viol'),o['cost'],o.get('allowed'),flush=True)
        else:
            w=max(.04,w*.98)
            if t<.6: B.setC(x,unpack(z,nv))
    B.setC(x,unpack(z,nv));o=B.ev(y,parts=True);print('END',n,round(best,4),o,'x',x.round(3).tolist(),'exps',np.exp(z).round(2).tolist(),'a',np.exp(-np.logaddexp(0,-y[:K])).round(3),'om',np.exp(y[K:]).round(3),flush=True)
if __name__=='__main__': a=sys.argv;main(a[1],a[2],float(a[3]),int(a[4]),int(a[5]),eval(a[6]),a[7],int(a[8]),eval(a[9]) if len(a)>9 else None)
