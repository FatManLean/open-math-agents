from hy import *
S=SYS(sys.argv[1],nR=60,nq=18,ns=10);w=S.w;rt=lambda T,t0:(lambda r:T/(r*(1+r)**2)+t0)
for zs,zp in (([(0,.7),(0,1.6),(0,3.5),(0,8.),(1,1.5)],[(1,.7),(1,1.6),(1,3.5),(2,1.5)]),([(0,.6),(0,1.2),(0,2.4),(0,4.8),(0,9.),(1,1.),(1,2.2)],[(1,.6),(1,1.2),(1,2.4),(1,4.8),(2,1.2)]),([(0,.6),(0,1.),(0,1.7),(0,3.),(0,5.),(0,9.),(0,15.),(1,1.),(1,2.2)],[(1,.6),(1,1.),(1,1.7),(1,3.),(1,5.),(1,9.),(2,1.2)])):
    rad=S.P+[sto(*z) for z in zs]+[sto(*z) for z in zp];iS=[0,1]+list(range(3,3+len(zs)));iP=[2]+list(range(3+len(zs),len(rad)))
    for sgs in ((0,),(0,1)):
        T=[(i,j,x,0) for x in sgs for a,i in enumerate(iS) for j in iS[a:] if not (x==0 and i<2 and j<2)]+[(i,j,x,1) for x in sgs for a,i in enumerate(iP) for j in iP[a:] if not (x==0 and i==2 and j==2)]
        for eps,TT,t0 in ((0.,.1,.005),(0.,.2,.005),(.005,.1,.005)): Gd,HP,k=solve2(S,rad,T,eps=eps,tau=rt(TT,t0));print(len(zs),len(zp),sgs,k,'eps',eps,'T',TT,'t0',t0,'G diag',np.diag(Gd).round(4),'sec 0',np.linalg.eigvalsh(HP-Gd).round(4)[:2],flush=True)
