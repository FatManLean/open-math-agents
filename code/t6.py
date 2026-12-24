import sys; LMX,NR=int(sys.argv[1]),int(sys.argv[2])
exec(open('t4.py').read().split("if __name__")[0].replace("sys.argv[1]","sys.argv[1]"))
rng=np.random.default_rng(3)
B10=np.concatenate([V,Cc],1)   # V: up(-1,0,1),dn(-1,0,1); C: up(1s,2s),dn(1s,2s) in shellP order
def hole(h):
    h=h/np.linalg.norm(h); Q=np.linalg.svd(np.eye(10)-np.outer(h,h.conj()))[0][:,:9]; return B10@Q, B10@h
eP=np.array([np.vdot(B10[:,k],FP@B10[:,k]).real for k in range(10)]); 
def info(h):
    S=setup(h); g,hv,F,E,Fd,Pg,Ph=S; ev,U=np.linalg.eigh(Fd+1e4*Ph)
    G=F@g-g@(g.conj().T@F@g); G-=np.outer(hv,hv.conj()@G); G-=g@(g.conj().T@G)
    ee,R=np.linalg.eigh(g.conj().T@F@g); qq=np.eye(2*nb)-C@C.T; w,Uq=np.linalg.eigh(qq@F@qq+1e4*C@C.T); X=(Uq.conj().T@(G@R))[:-10]
    return S,U,E,(abs(X)**2/(w[:-10,None]-ee[None])).sum(),w[0],ee
print('slack(h)=E(P-hh)+99.459367 ; need sigma/(1-lam) < slack, lam=.85')
def show(nm,h):
    S,U,E,sig,wq,ee=info(h); print(f'{nm:26s} slack={E+99.459367:.4f} sigma={sig:.5f} sigma/.15={sig/.15:.4f} minF_QQ={wq:.4f} maxF_gg={ee[-1]:.4f} OK={sig/.15<E+99.459367}',flush=True); return S,U
sts={}
for th in (0,.05,.1,.2,.4,.8,np.pi/2):
    h=np.zeros(10); h[4]=np.cos(th); h[9]=np.sin(th); sts['2p0+2s th=%.2f'%th]=show('2p0dn+2s dn th=%.2f'%th,h)
for th in (.02,.1): h=np.zeros(10); h[4]=np.cos(th); h[8]=np.sin(th); show('2p0dn+1s dn th=%.2f'%th,h)
for th in (.1,.3): h=np.zeros(10); h[4]=np.cos(th); h[7]=np.sin(th); show('2p0dn+2s up th=%.2f'%th,h)
worst=0
for k in range(60 if LMX<3 else 15):
    h=np.r_[rng.normal(size=6),np.zeros(4)]; h=h+(1j*np.r_[rng.normal(size=6),np.zeros(4)] if (k%3==0 and LMX<3) else 0); _,_,_,s,_,_=info(h); worst=max(worst,s)
print('max sigma over random 2p-shell holes',worst)
# far-electron ("polaron") estimate of the exchange-only threshold: move subset B of occupied to separate free polarons
import itertools
h=np.zeros(10);h[4]=1; S=setup(h); g,hv,F,E,Fd,Pg,Ph=S; ee,R=np.linalg.eigh(g.T@F@g); u=g@R; sel=range(2,9)
KK=np.zeros((9,9))
for j in range(9):
    _,Kj=a.JK(u[:,[j]]); KK[:,j]=np.einsum('ia,ij,ja->a',u,Kj,u)
print('occ eps',ee.round(4),'J_2p2p',KK[8,8].round(4))
th=(0,None)
for m in range(1,8):
    for sb in itertools.combinations(sel,m):
        sb=list(sb); c=-ee[sb].sum(); x=.5*KK[np.ix_(sb,sb)].sum(); lam=(x+np.sqrt(x*x+4*c*m*.05426))/(2*c)
        if lam>th[0]: th=(lam,sb)
print('separate-polaron threshold lambda* =',th)
if LMX<=2:
  for nm in ('2p0+2s th=0.20','2p0+2s th=1.57','2p0+2s th=0.00'):
    S,U=sts[nm]; t0=time.time(); best={}
    n=0
    while time.time()-t0<95:
        k=int(rng.integers(1,8)); c0=U[:,:9].copy()
        if n%2: oc=rng.choice(np.arange(9),k,replace=False); c0[:,oc]=U[:,9+rng.choice(40,k,replace=False)]
        else: c0=np.linalg.qr(np.concatenate([U[:,:9-k],U[:,9:49]@rng.normal(size=(40,k))],1))[0]
        n+=1
        for lam in (.85,.82,.8):
            r=run(lam,0,S,c0,40); best[lam]=min(best.get(lam,(9,)),r,key=lambda x:x[0])
    print(nm,'starts',n,{l:(round(float(b[0]),5),round(float(b[4]),3)) for l,b in best.items()},flush=True)
