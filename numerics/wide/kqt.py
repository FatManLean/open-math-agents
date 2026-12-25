from kq import *
s=KQ(sys.argv[1]);print('exact',s.ev(None,exactQQ=True),flush=True)
# E1 on Q only: maximise the margin over rho
n=s.n
def lp(tmax=60):
    z=.25*np.exp(-s.ys/3);z[-1]=0;best=(-9,z);AA=[];RR=[];tr=.1;t0=time.time()
    while time.time()-t0<tmax:
        low=[]
        for i in range(n):
            for m in (0,1):
                T,_=s.T(z,i,m);e,u=np.linalg.eigh(T);low.append(e[0]);ls=range(m,5);sz=[len(s.g.S.Cm[l])-s.no[l] for l in ls];off=np.cumsum([0]+sz)
                for k in range(2):
                    g=np.zeros(n);g[i]+=1
                    for j,l in enumerate(ls): uu=u[off[j]:off[j+1],k];g-=np.einsum('a,iab,b->i',uu,s.HU[l],uu)
                    AA.append(g);RR.append(e[k]-g@z)
        v=min(low)
        if v>best[0]+1e-5: best=(v,z.copy());tr=min(tr*1.4,.5)
        else: tr=max(tr*.8,2e-3)
        lo=best[1]-tr;hi=best[1]+tr;lo[-1]=hi[-1]=0;c=np.zeros(n+1);c[-1]=-1;o=linprog(c,A_ub=np.c_[-np.array(AA),np.ones(len(AA))],b_ub=np.array(RR),bounds=[*zip(lo,hi),(None,None)],method='highs');z=o.x[:-1]
        if o.x[-1]-best[0]<1e-4 and tr>.05: break
    return best
b=lp();print('E1 on Q only: t %.4f'%b[0],'rho',b[1].round(3).tolist())
K0,K1=s.K(b[1]);print('K0 diag');print(np.c_[s.ys,K0[:,0,0],K0[:,1,1],K0[:,2,2],K1[:,0,0]].round(3))
print('effective',s.ev(b[1]),flush=True);pickle.dump(b,open('kq_rho.pkl','wb'))
