from hy import *
S=SYS(sys.argv[1],nR=60,nq=18,ns=10)
zs,zp=[(0,.6),(0,1.),(0,1.7),(0,3.),(0,5.),(0,9.),(0,15.),(1,1.),(1,2.2)],[(1,.6),(1,1.),(1,1.7),(1,3.),(1,5.),(1,9.),(2,1.2)]
rad=S.P+[sto(*z) for z in zs]+[sto(*z) for z in zp];iS=[0,1]+list(range(3,3+len(zs)));iP=[2]+list(range(3+len(zs),len(rad)))
T=[(i,j,x,0) for x in (0,1) for a,i in enumerate(iS) for j in iS[a:] if not (x==0 and i<2 and j<2)]+[(i,j,x,1) for x in (0,1) for a,i in enumerate(iP) for j in iP[a:] if not (x==0 and i==2 and j==2)]
for eps,t in ((.01,.008),(.1,.02),(1.,.1)): Gd,HP,k=solve2(S,rad,T,eps=eps,t=t,info=True);print(eps,t,'G diag',np.diag(Gd).round(4),flush=True)
