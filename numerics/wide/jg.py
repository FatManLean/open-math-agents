"""joint: tau, fields, source weights Omega ; t fixed ; minimise the cost of the linear term.  value = gap0 - D - cost"""
from src1 import *
from fs_step import step
T0=float(os.environ.get('T0','.002'));S.Cm=__import__('wx').rebuild(K_,G_.KP);K_.src=K_.sources();NW=N*N;HK=np.eye(N)
TY={k_:t_ for kk in K_.src for k_,t_,_ in K_.src[kk]};WS=S.Ct.ws
def wfac(ww,key): return 1. if TY[key]=='fix' else ww[key]
SRC=[]   # per y: list of (key,M,weight,c,J)
class JF:
    """compact form of the derivative with respect to Omega"""
    def __init__(s,Uq,Up,hy): s.Uq,s.Up,s.hy=Uq,Up,hy
    def __matmul__(s,om): O=om.reshape(N,N);return ((s.Uq@(O@s.hy))-(s.Up@(O.T@s.hy))).reshape(-1)
    def dense(s): nl,n,_=s.Uq.shape;return (np.einsum('qna,b->qnab',s.Uq,s.hy)-np.einsum('qnb,a->qnab',s.Up,s.hy)).reshape(nl*n,-1)
    def __add__(s,o): return JF(s.Uq+o.Uq,s.Up+o.Up,s.hy)
    def scale(s,a): return JF(a*s.Uq,a*s.Up,s.hy)
def srcy(i):
    s=PS[i];b=s.b;r,w=b.Q.r,b.Q.w;y=YS[i];wy=YL[i];Q=K_.Q;sz=[len(c) for c in S.Cm];no=K_.no;gx=[np.array([np.interp(r,np.r_[0,Q.r],np.r_[0,u]) for u in Q.U[l]]) for l in range(len(sz))];gy=[np.array([np.interp(y,np.r_[0,Q.r],np.r_[0,u]) for u in Q.U[l]]) for l in range(len(sz))];n=s.n;out=[];ht=s.ht;hy=s.hy
    for kk,P in S.Ct.P.items():
        for key,ty,yv in K_.src[kk]:
            if np.abs(yv).max()<1e-12: continue
            L=P.L
            for M in range(min(L,2)+1):
                ls=s.ls if M==0 else list(range(M,5));fp=np.zeros((len(ls),len(r)));fq=np.zeros((len(ls),len(r)));f0=np.zeros((len(ls),len(r)))
                for j,(a,c) in enumerate(P.ch):
                    A=cg(a,M,c,0,L,M)*np.sqrt((2*c+1)/(2*L+1)) if M<=a else 0.
                    if a not in ls or abs(A)<1e-12: continue
                    B=yv[P.off[j]:P.off[j+1]].reshape(sz[a],sz[c]);na=no[a] if a<2 else 0;nc=no[c] if c<2 else 0;p_=ls.index(a)
                    if na and nc: f0[p_]+=A*(B[:na,:nc]@gy[c][:nc]@gx[a][:na])
                    if na: fp[p_]+=A*(B[:na,nc:]@gy[c][nc:]@gx[a][:na])
                    if nc: fq[p_]+=A*(B[na:,:nc]@gy[c][:nc]@gx[a][na:])
                pr=lambda f:np.concatenate([b.FU@(q_*w) for q_ in f])
                c0=pr(f0+fp+fq);Uq=np.array([b.FU@((fq[q_]*w)[:,None]*ht.T) for q_ in range(len(ls))]);Up=np.array([b.FU@((fp[q_]*w)[:,None]*ht.T) for q_ in range(len(ls))])
                if np.abs(c0).max()+np.abs(Uq).max()+np.abs(Up).max()>0: out.append((key,M,.25*wy*(1 if M==0 else 2),c0,JF(Uq,Up,hy)))
    return out
def facs(a):
    i,x,z=a;s=PS[i];return {0:sl.cho_factor(mat(s,x,z,T0)[0]),1:sl.cho_factor(Tm(i,x,1,4)[0]),2:sl.cho_factor(Tm(i,x,2,4)[0])}
def quad(a):
    """per key: quadratic form in Omega : (const, lin, Hess)"""
    i,x,z=a;F=facs(a);out={}
    for key,M,wt,c,J in SRC[i]:
        J=J.dense();X=sl.cho_solve(F[M],np.c_[c,J]);q=out.setdefault(key,[0.,np.zeros(NW),np.zeros((NW,NW))]);q[0]+=wt*c@X[:,0];q[1]+=wt*(J.T@X[:,0]);q[2]+=wt*(J.T@X[:,1:])
    return out
def solveOm(P,x,Z,om,it=6,reg=1e-6):
    Qs=P.map(quad,[(i,x,Z[i]) for i in range(len(YS))],chunksize=1);keys=set(k_ for q in Qs for k_ in q);T={k_:[sum(q[k_][j] for q in Qs if k_ in q) for j in range(3)] for k_ in keys};val=lambda o:{k_:t_[0]+2*t_[1]@o+o@t_[2]@o for k_,t_ in T.items()};lamb=np.ones(len(WS))/len(WS)
    best=(9,om,None)
    for q in range(40):
        ev_=val(om);cs=np.array([sum(wfac(ww,k_)*e for k_,e in ev_.items()) for ww in WS])
        if cs.max()<best[0]: best=(cs.max(),om.copy(),lamb.copy(),cs,ev_)
        lamb=lamb*np.exp((cs-cs.max())*(300./(1+q/8)));lamb/=lamb.sum();W_={k_:sum(l_*wfac(ww,k_) for l_,ww in zip(lamb,WS)) for k_ in keys};A=sum(W_[k_]*T[k_][2] for k_ in keys)+reg*np.eye(NW);b=sum(W_[k_]*T[k_][1] for k_ in keys);om=-np.linalg.solve(A,b)
    return best
def makeR(om,lamb):
    W_={k_:sum(l_*wfac(ww,k_) for l_,ww in zip(lamb,WS)) for k_ in TY};R=[]
    for i in range(len(YS)):
        c=[np.sqrt(W_[key]*wt)*(c_+J@om) for key,M,wt,c_,J in SRC[i] if M==0 and W_[key]>0];R.append(np.array(c).T if c else None)
    return R
def work2(a): i,x,t,z,mu,der,R=a;return PS[i].ev(x,t,z,mu,der,R)
def newton(P,x,Z,R,mu,its,lam):
    tot=lambda x_,Z_,der:P.map(work2,[(i,x_,T0,Z_[i],mu,der,R[i]) for i in range(len(YS))],chunksize=1)
    for it in range(its):
        res=tot(x,Z,True);val=sum(r_[0] for r_ in res)-1e-7*(x*x).sum();g0=sum(r_[2] for r_ in res)[:-1]-2e-7*x;H0=sum(r_[3] for r_ in res)[:-1,:-1].copy();H0[np.arange(NT),np.arange(NT)]-=2e-7;res=[(r_[0],r_[1],0,0,r_[4],r_[5],r_[6][:,:-1]) for r_ in res]
        while True:
            d,dz,dec=step(res,g0,H0,lam);h=1.
            while h>2e-3:
                xn,Zn=x+h*d,[z+h*q for z,q in zip(Z,dz)];rn=tot(xn,Zn,False)
                if all(q is not None for q in rn) and sum(q[0] for q in rn)-1e-7*(xn*xn).sum()>=val+.05*h*dec: break
                h*=.35
            else:
                if lam>1e4: return x,Z,lam,dec/mu
                lam=max(lam*15,1e-7);continue
            break
        lam=min(lam*3,1e4) if h<.13 else max(lam/5,1e-9) if h>.9 else lam;x,Z=xn,Zn
        if dec<3*mu and lam<.05: break
    return x,Z,lam,dec/mu
SRC=[srcy(i) for i in range(len(YS))]
if __name__=='__main__':
    q=pickle.load(open(sys.argv[1],'rb'));x,Z=q['x'],q['Z'];out=sys.argv[2];maxt=float(sys.argv[3]);om=q.get('om',np.ones(NW));t0=time.time();B=S.gap0-S.Dc;print('budget %.4f'%B,'ws',WS[:4],len(WS),flush=True);lam=1e-3
    with Pool(NP) as P:
        for mu,rounds in ((1e-5,6),(3e-6,10),(1e-6,40)):
            for rd in range(rounds):
                b=solveOm(P,x,Z,om);om=b[1];print('mu %.0e round %d cost %.5f value %+.5f'%(mu,rd,b[0],B-b[0]),{k_:round(float(e),4) for k_,e in b[4].items()} if rd%5==0 else '','%.0fs'%(time.time()-t0),flush=True);pickle.dump(dict(v=v,x=x,Z=Z,om=om,lamb=b[2],ys=YS,kn=kn,t=T0,value=B-b[0]),open(out,'wb'))
                x,Z,lam,dm=newton(P,x,Z,makeR(om,b[2]),mu,5,lam);lam=min(lam,1e-2)
                if time.time()-t0>maxt: break
            if time.time()-t0>maxt: break
        b=solveOm(P,x,Z,om);print('END cost %.5f value %+.5f'%(b[0],B-b[0]));pickle.dump(dict(v=v,x=x,Z=Z,om=b[1],lamb=b[2],ys=YS,kn=kn,t=T0,value=B-b[0]),open(out,'wb'))
