"""exact M-state for tau; R per y; per-y optimal scalar fields; compare costs"""
from pery import *
T2,o1=pickle.load(open('sc2_4.5.pkl','rb'));T0=.002;tau=T2 if len(sys.argv)<2 else unp(pickle.load(open(sys.argv[1],'rb'))[0]);J=2
def exZ(iy):
    FM=exactZ(iy,tau,T0);out={}
    g={}
    for (si,wt,l,nz,Y),M in zip(YYc[iy],YYM[iy]): g.setdefault((si,M,wt),[]).append((l,nz,Y))
    for (si,M,wt),L in g.items():
        o,F=FM[M];nc=SEC[si]['nc'];B=np.zeros((o[-1],nc))
        for l,nz,Y in L: B[np.ix_(np.arange(o[l-M],o[l-M+1]),nz)]=Y
        out[si]=out.get(si,0)+wt*B.T@sl.cho_solve(F,B)
    return out
def mstate(Bs,mu2,s):
    fac=[];lows={};q={};zs=[]
    for si,sc in enumerate(SEC):
        n0=sc['np'];H=sc['H'].copy();H[n0:,n0:]-=sum(b[si] for b in Bs if si in b);H+=s*np.eye(len(H));e,u=np.linalg.eigh(H);lows[sc['k'],sc['sg']]=round(float(e[0]-s),4);zs.append((np.maximum(e,1e-3),u))
        for key,ty,yy in sc['src']: c=u.T@yy;q.setdefault(key,[ty,0.]);q[key][1]+=float((c*c/np.maximum(e,1e-3)).sum())
    ws=S.g.S.Ct.ws;cs=[.5*sum(xx if t_=='fix' else ww[key]*xx for key,(t_,xx) in q.items()) for ww in ws];iw=int(np.argmax(cs));ww=ws[iw];val=float(S.g.S.gap0-S.g.S.Dc-cs[iw])
    for si,sc in enumerate(SEC):
        e,u=zs[si];n0=sc['np'];cols=[np.sqrt(mu2/e)*u]
        for key,ty,yy in sc['src']: cols.append((np.sqrt(.5*(1. if ty=='fix' else ww[key]))*(u@((u.T@yy)/e)))[:,None])
        fac.append(np.hstack(cols)[n0:])
    return val,lows,fac
def job3(a):
    iy,R=a;q1=RJ(S.b[iy],0,1);q=RJ(S.b[iy],0,J);tv=(tau@S.Hy[:,iy])@HT[iy];z=up(q1,q,from1(q1,o1[iy][1]));z[:q.o[2]]=np.clip(z[:q.o[2]],2e-3,.999)
    t,z=solve_y(S.b[iy],0,tv,z=z,qq=q,mus=(1e-4,1e-5),eps=(.005,.001))[:2]
    if t<T0+2e-4: return iy,None,float(t)
    r=lmopt(iy,q,tv,z,R,T0,(1e-5,1e-6,1e-7),(.001,.0005,.0003));return iy,r,float(t)
if __name__=='__main__':
    t0=time.time();prep()
    with Pool(2) as P:
        Bs=P.map(exZ,range(S.ny),chunksize=1);val,lows,fac=mstate(Bs,1e-4,0.);print('exact value %.4f'%val,lows,'%.0fs'%(time.time()-t0),flush=True);Rs=P.map(rblock,[(iy,fac) for iy in range(S.ny)]);ex=[sum(np.sum(b[si]*(fac[si]@fac[si].T)) for si in b) for b in Bs]
        res=[None]*S.ny
        for iy,r,t in P.imap_unordered(job3,[(iy,Rs[iy]) for iy in range(S.ny)]): res[iy]=(r,t);print(iy,round(S.y[iy],3),'margin %.4f'%t,'exact cost %.5f scalar %s'%(ex[iy],None if r is None else '%.5f'%r[1]),'%.0fs'%(time.time()-t0),flush=True);pickle.dump((tau,Rs,res,ex),open('ex1.pkl','wb'))
