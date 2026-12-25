from hy import *
S=SYS(sys.argv[1],nR=60,nq=18,ns=12);w=S.w;tau=lambda r:.15/(r*(1+r)**2)+.005
zs,zp=[(0,.6),(0,1.2),(0,2.4),(0,4.8),(0,9.),(1,1.),(1,2.2)],[(1,.6),(1,1.2),(1,2.4),(1,4.8),(2,1.2)]
rad=S.P+[sto(*z) for z in zs]+[sto(*z) for z in zp]+[sto(2,z) for z in (.8,1.6,3.2,6.4)]+[sto(3,z) for z in (1.5,3.)];iS=[0,1]+list(range(3,3+len(zs)));iP=[2]+list(range(3+len(zs),3+len(zs)+len(zp)));iD=list(range(3+len(zs)+len(zp),len(rad)-2));iF=[len(rad)-2,len(rad)-1]
pr=lambda L,x,u:[(i,j,x,u) for a,i in enumerate(L) for j in L[a:]]
base=[q for q in pr(iS,0,0)+pr(iP,0,1)+pr(iS,1,0)+pr(iP,1,1) if q not in ((0,0,0,0),(0,1,0,0),(1,1,0,0),(2,2,0,1))]
ds=[(i,j,0,2) for a,i in enumerate(iD) for j in iD[a:]]
mix=[(i,j,x,1) for x in (0,1) for i in iP[:4] for j in iP[:4]]
extra={'base':[],'+u2':ds,'+u2,s u2':ds+[(i,j,1,2) for i,j,_,_ in ds],'+s2':pr(iS[:7],2,0),'+s3':pr(iS[:7],3,0),'+s2u':pr(iP,2,1),'+s2,s3,s2u,u2':pr(iS[:7],2,0)+pr(iS[:7],3,0)+pr(iP,2,1)+ds,'+s-1? none':[]}
for nm,ex in extra.items(): Gd,HP,k=solve2(S,rad,base+ex,eps=0.,tau=tau);print(nm,k,'G diag',np.diag(Gd).round(4),'sec 0',np.linalg.eigvalsh(HP-Gd).round(4)[:2],flush=True)
