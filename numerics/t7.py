import sys
src=open('t6.py').read().split("print('slack(h)")[0]; exec(src)
seed=int(sys.argv[3]); rng=np.random.default_rng(seed); T=float(sys.argv[4]); e2p=eP[4]
for th in map(float,sys.argv[5:]):
    h=np.zeros(10); h[4]=np.cos(th); h[9]=np.sin(th); S,U,E,sig,wq,ee=info(h); w=e2p-np.vdot(h,np.diag(eP)@h).real; w=e2p-np.vdot(B10@h,FP@(B10@h)).real
    t0=time.time(); best=(9,); n=0
    while time.time()-t0<T:
        k=int(rng.integers(1,8)); c0=U[:,:9].copy()
        if n%2: oc=rng.choice(np.arange(9),k,replace=False); c0[:,oc]=U[:,9+rng.choice(40,k,replace=False)]
        else: c0=np.linalg.qr(np.concatenate([U[:,:9-k],U[:,9:49]@rng.normal(size=(40,k))],1))[0]
        n+=1; r=run(.85,0,S,c0,40); best=min(best,r,key=lambda x:x[0])
    m=min(best[0],0); tot=E+99.459367-sig/.15+m
    print(f'th={th:.2f} w={w:.4f} starts={n} minPhi(.85)={best[0]:.5f} at q={best[4]:.2f}; -w/2={-w/2:.4f} star_ok={m>=-w/2}; bound: E(gamma)-E10 >= {tot:.4f}; with -w/2: {E+99.459367-sig/.15-w/2:.4f}',flush=True)
