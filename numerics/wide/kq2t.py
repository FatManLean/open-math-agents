from kq2 import *
def maxmargin(s,tmax=20):
    k=s.k;n=s.n;z=.25*np.exp(-s.ys/3);z[-1]=0;best=(-9,z);AA=[];RR=[];tr=.1;t0=time.time()
    while time.time()-t0<tmax:
        low=[]
        for i in range(n):
            for m in (0,1):
                T,_=k.T(z,i,m);e,u=np.linalg.eigh(T);low.append(e[0]);ls=range(m,LMX[0]+1);sz=[len(s.g.S.Cm[l])-s.no[l] for l in ls];off=np.cumsum([0]+sz)
                for kk in range(2):
                    g=np.zeros(n);g[i]+=1
                    for j,l in enumerate(ls): uu=u[off[j]:off[j+1],kk];g-=np.einsum('a,iab,b->i',uu,k.HU[l],uu)
                    AA.append(g);RR.append(e[kk]-g@z)
        v=min(low)
        if v>best[0]+1e-5: best=(v,z.copy());tr=min(tr*1.4,.5)
        else: tr=max(tr*.8,2e-3)
        lo=best[1]-tr;hi=best[1]+tr;lo[-1]=hi[-1]=0;c=np.zeros(n+1);c[-1]=-1;o=linprog(c,A_ub=np.c_[-np.array(AA),np.ones(len(AA))],b_ub=np.array(RR),bounds=[*zip(lo,hi),(None,None)],method='highs');z=o.x[:-1]
        if o.x[-1]-best[0]<1e-4 and tr>.05: break
    return best
def cont(s,T,t0,R,it=60,tM=.002):
    s.t0=t0;s.src=s.sources()
    for la in (0,.05,.1,.2,.3,.45,.6,.8):
        X=(1-la)*T+la*R;v,o,G=s.full(X,tM)
        if G is not None:
            for q in range(6):
                X2,r=optimise(s,X,it,t0,tM)
                if X2 is None: break
                X=X2
                if r[0]>-.5: return X2,r
            return X,r
    return None,[-9]
if __name__=='__main__':
    for fn in sys.argv[1:]:
        s=KM2(fn);ys=s.ys;b=maxmargin(s);R=b[1][None,:]-b[1][:,None];rh=1.5*np.exp(-ys);T,r=cont(s,rh[None,:]-rh[:,None],.004,R);print(fn,'max margin %.4f'%b[0],'t0 .004 val %.4f'%r[0],flush=True)
        for t0 in (.01,.02,.03,.04):
            T2,r=cont(s,T,t0,R);print('   t0',t0,'val %.4f'%r[0],r[2] if len(r)>2 else '',flush=True);T=T2 if T2 is not None else T
