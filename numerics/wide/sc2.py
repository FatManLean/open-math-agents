from sc import *
from multiprocessing import Pool
def setup(EXT=(.08,60,11),LL=8):
    st=pickle.load(open('tl_6_keep.pkl','rb'));v,T=st['v'],st['T'];s,f=mkfe(v);h=np.where(s.kn<11,1.,np.clip((22-s.kn)/11,0,1));return SC(s.k,f,LL=LL),T*np.outer(h,h)
S,T1=setup()
def fld(b,q,z,ep=4e-4):
    W,L=q.W(z,ep,False);return L[0],L[1],W
def job(a):
    iy,tau,z,mus,eps=a;b=S.b[iy];tv=np.interp(b.Q.r,S.kn,tau@S.Hy[:,iy]);t,z,q=solve_y(b,0,tv,(1,1,1),z=z,mus=mus,eps=eps);return t,z,fld(b,q,z)
def job2(a): return a[0],job(a)
if __name__=='__main__':
    import sys;c0=float(sys.argv[1]);h=np.where(S.kn<c0,1.,np.clip((2*c0-S.kn)/c0,0,1));T2=T1*np.outer(h,h);print('exact',S.cost(T2,None,0.,.002,exact=True)[:2])
    t0=time.time()
    o=[None]*S.ny
    with Pool(2) as P:
        for iy,q in P.imap_unordered(job2,[(iy,T2,None,(1e-3,1e-4,1e-5),(.02,.005,.001)) for iy in range(S.ny)],chunksize=1): o[iy]=q;print(iy,round(S.y[iy],3),round(float(q[0]),4),'%.0fs'%(time.time()-t0),flush=True)
    print('margins',[(round(y,2),round(float(q[0]),4)) for y,q in zip(S.y,o)],'%.0fs'%(time.time()-t0),flush=True);pickle.dump((T2,[(q[0],q[1]) for q in o]),open('sc2_%s.pkl'%sys.argv[1],'wb'))
    r=S.cost(T2,[q[2] for q in o],0.,.002);print('scalar cost',r,'%.0fs'%(time.time()-t0))
