"""phase 1 by cutting planes in the raw (concave) variables tau, a, al"""
from rs import *
def marg(s,X,A_,B_,nc=2,grad=True):
    C=s.g.S.Cm;Q=s.Q;r=Q.r;no=s.no;c=s.c;n=s.n;I,J=s.IJ;out=[];rows=[]
    for iy in range(s.ny):
        o=slice(s.off[iy],s.off[iy+1]);A=A_[o];B=B_[o];a,al,da,dist,pot=s.fields(iy,A,B);tv=(X@s.Hy[:,iy])@s.H;m=s.nk[iy]
        for l in range(s.lm+1):
            U,G=Q.U[l][no[l]:],Q.G[l][no[l]:];e,u=np.linalg.eigh(C[l][no[l]:,no[l]:]+(U*((tv-pot-l*(l+1)*a/(2*r*r))*Q.w))@U.T-.5*(G*(a*Q.w))@G.T)
            for k in range(nc):
                fu=u[:,k]@U;gu=u[:,k]@G;d0=fu**2*Q.w;d1=gu**2*Q.w;gt=np.outer(s.H@d0,s.Hy[:,iy]);ga=-s.Ha[iy]@(.5*d1+d0*(l*(l+1)/(2*r*r)-al**2*c*c/(2*a*a)));t=d0*.5*c*np.sign(da)*s.ins[iy]/np.diff(s.ak[iy])[s.idx[iy]];gb=-(s.Ha[iy]@(d0*(al*c*c/a-c/dist))+np.bincount(s.idx[iy]+1,t,m)-np.bincount(s.idx[iy],t,m));out.append((e[k],iy,(gt[I,J]-gt[J,I]),ga,gb))
    return out
def lpmargin(s,X,A,B,tmax=200,tr=.08,cap=None,verbose=True):
    import scipy.sparse as sp
    n=s.n;s.IJ=(np.array([i for i in range(n) for j in range(i)]),np.array([j for i in range(n) for j in range(i)]));I,J=s.IJ;nt=len(I);na=len(A);z=np.r_[X[I,J],A,B];best=(-9,z);rows=[];rhs=[];t0=time.time();q=0
    def unp(z): Y=np.zeros((n,n));Y[I,J]=z[:nt];Y[J,I]=-z[:nt];return Y,z[nt:nt+na],z[nt+na:]
    while time.time()-t0<tmax:
        ct=marg(s,*unp(z));low=min(c[0] for c in ct)
        if low>best[0]+1e-6: best=(low,z.copy());tr=min(tr*1.5,.4)
        else: tr=max(tr*.6,1e-3)
        for e,iy,gt,ga,gb in ct:
            if e>low+.25: continue
            g=np.zeros(nt+2*na);g[:nt]=gt;o=s.off[iy];g[nt+o:nt+o+s.nk[iy]]=ga;g[nt+na+o:nt+na+o+s.nk[iy]]=gb;rows.append(sp.csr_matrix(g));rhs.append(e-g@z)
        rows=rows[-2500:];rhs=rhs[-2500:];zb=best[1];lo=zb-tr;hi=zb+tr;lo[:nt]=zb[:nt]-3*tr;hi[:nt]=zb[:nt]+3*tr;lo[nt:nt+na]=np.maximum(lo[nt:nt+na],1e-3);hi[nt:]=np.minimum(hi[nt:],1.);lo[nt+na:]=np.maximum(lo[nt+na:],0.)
        G=sp.vstack(rows);c=np.zeros(len(z)+1);c[-1]=-1;Am=sp.hstack([-G,sp.csr_matrix(np.ones((G.shape[0],1)))]);ub=(None,None) if cap is None else (None,cap);o=linprog(c,A_ub=Am,b_ub=np.array(rhs),bounds=[*zip(lo,hi),ub],method='highs-ipm')
        if o.x is None: break
        z=o.x[:-1];q+=1
        if verbose and q%10==0: print('  it',q,'%.0fs'%(time.time()-t0),'best %.4f'%best[0],'lp %.4f'%o.x[-1],'tr %.3f'%tr,flush=True)
        if o.x[-1]-best[0]<5e-4 and tr>.05: break
        if cap is not None and best[0]>=cap-1e-4: break
    return best[0],unp(best[1])
def start_raw(s):
    a=[];b=[]
    for y,k in zip(s.y,s.ak): bb=np.exp(-(np.log(k/y)/.9)**2);b.append(bb);a.append(np.clip(.4*k,.01,.9)*np.clip(bb+.02,0,1))
    return np.concatenate(a),np.concatenate(b)
if __name__=='__main__':
    kq.LMX[0]=4;ns2.EXT=(.08,60,11);st=pickle.load(open('tl_6_keep.pkl','rb'));v,T=st['v'],st['T'].copy();k=build(v[:16],nb=(4,)*5);k.g.dl=gain(k.g.A);k.src=k.sources();s=RS(k);t=time.time();A,B=start_raw(s)
    h=np.where(s.kn<2.5,1.,np.where(s.kn<3.5,.6,0.));T=T*np.outer(h,h);m,(X,A,B)=lpmargin(s,T,A,B,240);print('LP margin %.4f'%m,round(time.time()-t),flush=True);R=(X,A,B)
    q,o,_=s.solve(X,A,B,0.,.002,False);print('value at max margin',q,o,flush=True)
    for rd in range(5):
        (X,A,B),best=fopt(s,X,A,B,.002,.002,60);print('opt',round(time.time()-t),best[0],best[2] if len(best)>2 else '',flush=True);pickle.dump(dict(v=v,T=X,za=A,zb=B,R=R,f=best[0]),open('rsl.pkl','wb'))
