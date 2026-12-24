import sys,pickle; sys.argv=['x','3','12']
src=open('t6.py').read().split("print('slack(h)")[0]
head=open('t3.py').read().split("V=C[:,isV]")[0]
exec(src)
A_,N_=pickle.load(open('cert.pkl','rb')); _,_,sb,pb,ccs,ccp=N_; sq=np.sqrt(a.w)
ms=np.array([a.r**(n+1)*np.exp(-float(z)*a.r)*sq for n,z in sb]).T; mp=np.array([a.r**(n+1)*np.exp(-float(z)*a.r)*sq for n,z in pb]).T
us=np.linalg.qr(ms@np.array([[float(x) for x in r] for r in ccs]).T)[0]; up=mp@np.array([float(x) for x in ccp]); up/=np.linalg.norm(up)
c1=a.rad[0].T@us; c2=a.rad[1].T@up; print('projection loss',1-np.linalg.norm(c1,axis=0),1-np.linalg.norm(c2))
C=shellP(np.linalg.qr(c1)[0],c2/np.linalg.norm(c2)); FP,EP=a.fock(C); V=C[:,isV]; Cc=C[:,~isV]; B10=np.concatenate([V,Cc],1); FPB=B10.T@FP@B10
print('E(P)-eps',EP-FPB[4,4]); worst=9; vals=[]
rng=np.random.default_rng(4)
hs=[('th=%.2f'%t,np.eye(10)[4]*np.cos(t)+np.eye(10)[9]*np.sin(t)) for t in (0,.05,.1,.15,.2,.25,.3,.4,.5,.6,.8,1.0,1.2,1.4,1.57)]
hs+=[('rand2p',np.r_[rng.normal(size=6),np.zeros(4)]) for _ in range(10)]+[('randmix',np.r_[rng.normal(size=6),0,rng.normal()*.6,0,rng.normal()*.6]) for _ in range(12)]
for nm,h in hs:
    h=h/np.linalg.norm(h); S,U,E,sig,wq,ee=info(h); w=(FPB[4,4]-h@FPB@h); m=0.05+w/2-sig/.15; vals.append((m,nm,sig,w)); 
    if nm[:2]=='th': print(nm,'w=%.4f sigma=%.5f margin 1/20+w/2-sigma/.15=%.4f  F_QQ min %.4f F_gg max %.4f'%(w,sig,m,wq,ee[-1]),flush=True)
print('smallest margin over',len(vals),'states:',min(vals)[:4])
