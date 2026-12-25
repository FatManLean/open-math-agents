import ns4,sys,kq
from ns4 import *
def margin_tail(d,T0,it=60):
    """maximise min eig of T_y (with tail) over antisymmetric T by subgradient LP"""
    n=d.n;I=np.array([i for i in range(n) for j in range(i)]);J=np.array([j for i in range(n) for j in range(i)]);z=T0[I,J];best=(-9,z);AA=[];RR=[];tr=.15
    def unp(z): X=np.zeros((n,n));X[I,J]=z;X[J,I]=-z;return X
    for q in range(it):
        X=unp(z);low=9
        for iy in range(d.ny):
            for m in (0,1):
                e,u=np.linalg.eigh(d.T(X,iy,m));low=min(low,e[0])
                for k in range(2):
                    G=np.zeros((n,n))
                    for l in range(m,LMX[0]+1): o=d.qo[m][l];f=(u[o:o+d.sz[l]-d.no[l],k]@d.Q.U[l][d.no[l]:])**2*d.Q.w;G+=np.outer(d.H@f,d.Hy[:,iy])
                    g=G[I,J]-G[J,I];AA.append(g);RR.append(e[k]-g@z)
        if low>best[0]+1e-5: best=(low,z.copy());tr=min(tr*1.4,.5)
        else: tr=max(tr*.7,3e-3)
        c=np.zeros(len(z)+1);c[-1]=-1;o=linprog(c,A_ub=np.c_[-np.array(AA[-3000:]),np.ones(len(AA[-3000:]))],b_ub=np.array(RR[-3000:]),bounds=[*zip(best[1]-tr,best[1]+tr),(None,None)],method='highs');z=o.x[:-1]
        if o.x[-1]-best[0]<2e-3 and tr>.1 and q>3: break
    return best[0],unp(best[1])
if __name__=='__main__':
    kq.LMX[0]=int(sys.argv[2]);st=pickle.load(open(sys.argv[1],'rb'));v,T=st['v'],st['T'];ns4.TAIL=True;t=time.time();s,d=mk(v,.005);print('dims',[len(q) for q in d.qi],round(time.time()-t,1));mm,R=margin_tail(d,T);print('max margin with tail %.4f'%mm,round(time.time()-t,1),flush=True)
    for t0 in (.004,.008):
        for la in (.0,.1,.2,.35,.5,.7,1.):
            X=(1-la)*T+la*R;q,o,_=d.solve(X,(v[16],v[17]),t0,.002,False)
            if q>-2: break
        T2,r=opt(d,X,(v[16],v[17]),40,t0,.002,3);print('lm',kq.LMX[0],'t0',t0,'f %.4f'%r[0],r[2].get('raw'),r[2].get('low'),{k:q for k,q in r[2].get('q',{}).items() if q>.001},round(time.time()-t,1),flush=True);pickle.dump(dict(v=v,T=T2,f=r[0],t0=t0,R=R),open('tl_%d.pkl'%kq.LMX[0],'wb'))
