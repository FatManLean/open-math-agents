import sys
SRC=sys.argv[1];sys.argv=['x',SRC,'[]','1']
src=open('lcls3.py').read().replace("kn=np.r_[0,.06","KN_=0;kn=np.r_[0,.06");exec(compile(src,'z','exec'),globals())
c_=.5*(1+eps)*(1-th)
def solve(y,tmax=40,nuf=None,rhf=None,Kw=3.):
    """variables: a_r,a_t,b (n each), G(r)>=1 (n)   ;  t"""
    NV=4*n;fy=lambda a:np.interp(y,kr,a);nuv=zz[:nr] if nuf is None else nuf;rhv=zz[nr:2*nr] if rhf is None else rhf
    DD=[D[l]+np.diag((np.arange(len(D[l]))<np_[l])*fy(nuv)+fy(rhv)) for l in range(lm+1)]
    # multipole kernels at y
    r=Q.r;lo_=np.minimum(r,y);hi_=np.maximum(r,y);pw=[lo_**k/hi_**(k+1) for k in range(2*lm+1)]
    def Vw(m,wt,sel):   # weighted V matrix, sel(l): index array
        ls=[l for l in range(m,lm+1) if len(sel(l))];blk=[[None]*len(ls) for _ in ls]
        for i,l in enumerate(ls):
            for j,lp in enumerate(ls):
                v=np.zeros(len(r))
                for k in range(abs(l-lp),l+lp+1,2):
                    q=ck(l,k,lp,m)
                    if q: v=v+q*pw[k]
                blk[i][j]=(Q.U[l][sel(l)]*(v*wt*Q.w))@Q.U[lp][sel(lp)].T
        return ls,np.block(blk)
    iP=lambda l:np.arange(np_[l]) if l<2 else np.arange(0);iw=lambda l:np.arange(np_[l],Q.U[l].shape[0])
    nn=n;Hs=[np.array([Vw(m,H[i],iw)[1] for i in range(nn)]) for m in ms];lsw=[Vw(m,H[0],iw)[0] for m in ms]
    def cuts(z,nc=2):
        ar,at,b,G=z[:n]@H,z[n:2*n]@H,z[2*n:3*n]@Hb,z[3*n:]@H;A_=[];R=[];low=[]
        K=[.5*(g*(ar*Q.w))@g.T+(U*(Q.w*(l*(l+1)*at/(2*r**2)+b)))@U.T for l,(U,g) in enumerate(zip(Q.U,Q.G))]
        for l in range(lm+1):
            i=iw(l);e,u=np.linalg.eigh((DD[l]-K[l])[np.ix_(i,i)]);low.append(e[0])
            for k in range(nc):
                fa=u[:,k]@Q.U[l][i];ga=u[:,k]@Q.G[l][i];g=np.zeros(NV);g[:n]=-H@(.5*ga**2*Q.w);g[n:2*n]=-H@(l*(l+1)/(2*r**2)*fa**2*Q.w);g[2*n:3*n]=-Hb@(fa**2*Q.w);A_.append(g);R.append(e[k]-g@z)
        for im,m in enumerate(ms):
            Kb=sl.block_diag(*[K[l][np.ix_(iw(l),iw(l))] for l in lsw[im]]);VG=np.tensordot(z[3*n:],Hs[im],1);e,u=np.linalg.eigh(Kb-c_*VG);low.append(Kw*e[0]);off=np.cumsum([0]+[len(iw(l)) for l in lsw[im]])
            for k in range(nc):
                g=np.zeros(NV);uu=u[:,k]
                for j,l in enumerate(lsw[im]): fa=uu[off[j]:off[j+1]]@Q.U[l][iw(l)];ga=uu[off[j]:off[j+1]]@Q.G[l][iw(l)];g[:n]+=H@(.5*ga**2*Q.w);g[n:2*n]+=H@(l*(l+1)/(2*r**2)*fa**2*Q.w);g[2*n:3*n]+=Hb@(fa**2*Q.w)
                g[3*n:]=-c_*np.einsum('a,iab,b->i',uu,Hs[im],uu);g*=Kw;A_.append(g);R.append(Kw*e[k]-g@z)
            # Pi block: D - c (1+1/(G-1)) V
            ls=[l for l in range(m,2)];w=1+1/np.maximum(G-1,1e-6);VP=Vw(m,w,iP)[1];DP=sl.block_diag(*[DD[l][np.ix_(iP(l),iP(l))] for l in ls]);e,u=np.linalg.eigh(DP-c_*VP);low.append(e[0])
            for k in range(nc):
                uu=u[:,k];o=0;fs=[]
                for l in ls: fs.append((l,uu[o:o+len(iP(l))]@Q.U[l][iP(l)]));o+=len(iP(l))
                dens=0
                for l,f1 in fs:
                    for lp,f2 in fs:
                        v=np.zeros(len(r))
                        for kk in range(abs(l-lp),l+lp+1,2):
                            q=ck(l,kk,lp,m)
                            if q: v=v+q*pw[kk]
                        dens=dens+v*f1*f2
                g=np.zeros(NV);g[3*n:]=H@(c_*dens/np.maximum(G-1,1e-6)**2*Q.w);A_.append(g);R.append(e[k]-g@z)
        return np.array(A_),np.array(R),np.array(low)
    a=np.clip(.4*kn,.01,.85);b=1/(8*np.maximum(a,.01))/(1+.05/np.maximum(kn,.02));z=np.r_[a,a,b,1+3*np.exp(-kn/1.5)+.1];best=(-99,z,None);AA=np.zeros((0,NV));RR=np.zeros(0);tr=.3;t0=time.time();it=0
    while time.time()-t0<tmax:
        it+=1;aa,rr,low=cuts(z);val=low.min()
        if val>best[0]+1e-5: best=(val,z.copy(),low);tr=min(tr*1.5,.8)
        else: tr=max(tr*.8,2e-3)
        AA=np.r_[AA,aa][-3000:];RR=np.r_[RR,rr][-3000:];zb=best[1];sc=np.maximum(np.abs(zb),.03);sc[3*n:]=np.maximum(zb[3*n:]-1,.05);lo=np.maximum(zb-tr*sc,0);hi=zb+tr*sc;lo[3*n:]=np.maximum(lo[3*n:],1.005);hi[:2*n]=np.minimum(hi[:2*n],1.2)
        c=np.zeros(NV+1);c[-1]=-1;so_=linprog(c,A_ub=np.c_[-AA,np.ones(len(AA))],b_ub=RR,bounds=[*zip(lo,hi),(None,None)],method='highs')
        if so_.x is None: break
        z=so_.x[:-1];up=so_.x[-1]
        if up-best[0]<2e-4 and tr>.05: break
    return best,up,it
if __name__=='__main__':
    for y in (.1,.3,.6,1.,1.5,2.2,3.2,5.,9.):
        b,up,it=solve(y);print('y',y,'t %.4f up %.4f it %d'%(b[0],up,it),'w per l',b[2][:lm+1].round(3).tolist(),'K-V,Pi (m0,m1)',b[2][lm+1:].round(3).tolist(),'G',b[1][3*n:].round(2).tolist(),flush=True)
