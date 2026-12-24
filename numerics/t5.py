import sys; LMX,NR,which,T=int(sys.argv[1]),int(sys.argv[2]),sys.argv[3],float(sys.argv[4])
exec(open('t4.py').read().split("if __name__")[0])
rng=np.random.default_rng(11)
H={'p0dn':np.array([0,0,0,0,1,0.]),'p+dn':np.array([0,0,0,1j,0,1])/2**.5,'ent':np.array([0,1,0,1j,0,1])/3**.5,'r1':rng.normal(size=6)+1j*rng.normal(size=6)}
t0=time.time(); S=setup(H[which]); g,hv,F,E,Fd,Pg,Ph=S; ev,U=np.linalg.eigh(Fd+1e4*Ph); nv=2*nb-10
G=F@g-g@(g.conj().T@F@g); G-=np.outer(hv,hv.conj()@G); 
ee,R=np.linalg.eigh(g.conj().T@F@g); X=U.conj().T@(G@R); sig=(abs(X[9:-1])**2/(ev[9:-1,None]-ee[None])).sum()
print(which,'sigma(h)=%.5f'%sig,'occ',ev[:9].round(3),'lowest Q',ev[9:13].round(4),flush=True)
best={}; n=0
while time.time()-t0<T:
    k=int(rng.integers(1,8)); c0=U[:,:9].astype(complex) if np.iscomplexobj(g) else U[:,:9].copy()
    mode=n%3
    if mode==0:  # excite k random occupied to random low virtuals
        oc=rng.choice(np.arange(9),k,replace=False); vi=9+rng.choice(40,k,replace=False); c0[:,oc]=U[:,vi]
    elif mode==1:
        c0=np.linalg.qr(U[:,:9]+U[:,9:69]@(rng.normal(size=(60,9))*rng.uniform(.05,.6)/2))[0]
    else:        # localized rotation of p-shell orbitals to a random packet
        c0=np.linalg.qr(np.concatenate([U[:,:9-k],U[:,9:49]@rng.normal(size=(40,k))],1))[0]
    n+=1
    for d,lams in ((0,(0.85,0.8,0.775,0.75)),(1,(0.7,0.6,0.55))):
        for lam in lams:
            r=run(lam,d,S,c0,40)
            key=(d,lam)
            if key not in best or r[0]<best[key][0]: best[key]=r
for (d,lam),b in sorted(best.items()): print('  ','D kept   ' if d else 'D dropped','lam=%.3f minPhi=%.5f cost=%.3f X=%.3f D=%.3f q=%.3f'%((lam,)+b[:5]))
print('   starts',n,'time',round(time.time()-t0),flush=True)
