"""phase 1: per-y fields maximising the radial margin for the given tau (Q basis)"""
from rs import *
def margin_fields(s,tau,it=60):
    C=s.g.S.Cm;Q=s.Q;r=Q.r;no=s.no;c=s.c;za,zb=start_fields(s);out=[]
    for iy in range(s.ny):
        o=slice(s.off[iy],s.off[iy+1]);tv=(tau@s.Hy[:,iy])@s.H;n=s.nk[iy];D=[C[l][no[l]:,no[l]:]+(Q.U[l][no[l]:]*(tv*Q.w))@Q.U[l][no[l]:].T for l in range(s.lm+1)]
        def f(z,be):
            A=1/(1+np.exp(-z[:n]));B=1/(1+np.exp(-z[n:]));a,al,da,dist,pot=s.fields(iy,A,B);E=[];V=[]
            for l in range(s.lm+1):
                U,G=Q.U[l][no[l]:],Q.G[l][no[l]:];K=.5*(G*(a*Q.w))@G.T+(U*(Q.w*(l*(l+1)*a/(2*r*r)+pot)))@U.T;e,u=np.linalg.eigh(D[l]-K);E.append(e);V.append(u)
            em=min(e[0] for e in E);Z=0;ga=np.zeros(n);gb=np.zeros(n)
            for l in range(s.lm+1):
                w=np.exp(-be*(E[l]-em));k=w>1e-8;Z+=w.sum();fu=V[l][:,k].T@Q.U[l][no[l]:];gu=V[l][:,k].T@Q.G[l][no[l]:];d0=(w[k]@fu**2)*Q.w;d1=(w[k]@gu**2)*Q.w;ga-=s.Ha[iy]@(.5*d1+d0*(l*(l+1)/(2*r*r)-al**2*c*c/(2*a*a)));t=d0*.5*c*np.sign(da)*s.ins[iy]/np.diff(s.ak[iy])[s.idx[iy]];gb-=s.Ha[iy]@(d0*(al*c*c/a-c/dist))+np.bincount(s.idx[iy]+1,t,n)-np.bincount(s.idx[iy],t,n)
            return -(em-np.log(Z)/be),-np.r_[ga/Z*A*(1-A),gb/Z*B*(1-B)],em
        best=(-9,)
        for wd in (.8,1.6):
            lg=lambda p:np.log(np.clip(p,1e-3,.995)/(1-np.clip(p,1e-3,.995)));k=s.ak[iy];b=np.exp(-(np.log(k/s.y[iy])/wd)**2);a=np.clip(.4*k,.01,.9)*np.clip(b+.02,0,1);z=np.r_[lg(a),lg(b)]
            for be in (30,150,600): z=minimize(lambda q:f(q,be)[:2],z,jac=True,method='L-BFGS-B',bounds=[(-7.,7.)]*(2*n),options=dict(maxiter=it)).x
            em=f(z,600)[2];best=max(best,(em,z),key=lambda q:q[0])
        out.append(best[0]);za[o]=best[1][:n];zb[o]=best[1][n:]
    return np.array(out),za,zb
def margin_joint(s,tau,za,zb,bes=(30,100,400),it=150,floor=None):
    C=s.g.S.Cm;Q=s.Q;r=Q.r;no=s.no;c=s.c;n=s.n;I=np.array([i for i in range(n) for j in range(i)]);J=np.array([j for i in range(n) for j in range(i)]);nt=len(I);na=len(za)
    def f(z,be):
        X=np.zeros((n,n));X[I,J]=z[:nt];X[J,I]=-z[:nt];AA=1/(1+np.exp(-z[nt:nt+na]));BB=1/(1+np.exp(-z[nt+na:]));E=[];V=[];F=[]
        for iy in range(s.ny):
            o=slice(s.off[iy],s.off[iy+1]);a,al,da,dist,pot=s.fields(iy,AA[o],BB[o]);tv=(X@s.Hy[:,iy])@s.H;F.append((a,al,da,dist))
            for l in range(s.lm+1):
                U,G=Q.U[l][no[l]:],Q.G[l][no[l]:];e,u=np.linalg.eigh(C[l][no[l]:,no[l]:]+(U*((tv-pot-l*(l+1)*a/(2*r*r))*Q.w))@U.T-.5*(G*(a*Q.w))@G.T);E.append(e);V.append(u)
        em=min(e[0] for e in E);Z=0;gt=np.zeros((n,n));gA=np.zeros(na);gB=np.zeros(na);k=0
        for iy in range(s.ny):
            o=slice(s.off[iy],s.off[iy+1]);a,al,da,dist=F[iy];m=s.nk[iy];A=AA[o];B=BB[o]
            for l in range(s.lm+1):
                e,u=E[k],V[k];k+=1;w=np.exp(-be*(e-em));q=w>1e-8;Z+=w.sum()
                if not q.any(): continue
                fu=u[:,q].T@Q.U[l][no[l]:];gu=u[:,q].T@Q.G[l][no[l]:];d0=(w[q]@fu**2)*Q.w;d1=(w[q]@gu**2)*Q.w;gt+=np.outer(s.H@d0,s.Hy[:,iy]);gA[o]-=s.Ha[iy]@(.5*d1+d0*(l*(l+1)/(2*r*r)-al**2*c*c/(2*a*a)))*A*(1-A);t=d0*.5*c*np.sign(da)*s.ins[iy]/np.diff(s.ak[iy])[s.idx[iy]];gB[o]-=(s.Ha[iy]@(d0*(al*c*c/a-c/dist))+np.bincount(s.idx[iy]+1,t,m)-np.bincount(s.idx[iy],t,m))*B*(1-B)
        return -(em-np.log(Z)/be)*10,-np.r_[gt[I,J]-gt[J,I],gA,gB]/Z*10,em
    z=np.r_[tau[I,J],za,zb];best=(-9,z)
    for be in bes:
        z=minimize(lambda q:f(q,be)[:2],best[1],jac=True,method='L-BFGS-B',bounds=[(None,None)]*nt+[(-7.,7.)]*(2*na),options=dict(maxiter=it,maxcor=30)).x;em=f(z,be)[2]
        if em>best[0]: best=(em,z)
    z=best[1];X=np.zeros((n,n));X[I,J]=z[:nt];X[J,I]=-z[:nt];return best[0],X,z[nt:nt+na],z[nt+na:]
if __name__=='__main__':
    kq.LMX[0]=4;ns2.EXT=(.08,60,11);st=pickle.load(open('tl_6_keep.pkl','rb'));v,T=st['v'],st['T'].copy();k=build(v[:16],nb=(4,)*5);k.g.dl=gain(k.g.A);k.src=k.sources();s=RS(k);t=time.time()
    h=np.where(s.kn<2.5,1.,np.where(s.kn<3.5,.6,0.));T=T*np.outer(h,h)
    m,za,zb=margin_fields(s,T);print('radial margins',np.c_[s.y,m].round(3).tolist()[14:],round(time.time()-t),flush=True)
    mm,R,ra,rb=margin_joint(s,T,za,zb,(100,300,1000,1000),400);print('joint margin %.4f'%mm,round(time.time()-t),flush=True);X,xa,xb=R,ra,rb
    q,o,_=s.solve(X,xa,xb,0.,.002,False);print('value at max margin',q,o,flush=True);best=[q]
    for rd in range(4):
        (X,xa,xb),best=fopt(s,X,xa,xb,.002,.002,60);print('opt',round(time.time()-t),best[0],best[2] if len(best)>2 else '',flush=True);pickle.dump(dict(v=v,T=X,za=xa,zb=xb,R=(R,ra,rb),f=best[0]),open('rsm.pkl','wb'))
