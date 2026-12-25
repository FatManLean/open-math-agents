from sj2 import *
x,s,Z=pickle.load(open(sys.argv[1],'rb'));prep();tau=unp(x);B=[zblock((iy,x,Z[iy],.001,.002)) for iy in range(S.ny)]
wo=[]
for si,sc in enumerate(SEC):
    n0=sc['np'];H=sc['H'].copy();H[n0:,n0:]-=sum(b[si] for b in B if si in b);e,u=np.linalg.eigh(H);wo.append((e[0],si,u[n0:,0]))
wo.sort(key=lambda q:q[0]);e,si,z=wo[int(sys.argv[2]) if len(sys.argv)>2 else 0];print('sector',SEC[si]['k'],SEC[si]['sg'],e)
C=S.g.S.Cm;print(' y   total scalar | exact | by l (scalar) | exact by l')
for iy in range(0,S.ny,1):
    b=S.b[iy];hy=S.Hy[:,iy];tv=(tau@hy)@HT[iy];q=QS[iy];W,L=q.W(Z[iy],.001,False);r,w=b.Q.r,b.Q.w;y=S.y[iy];b.ur=S.f.U(np.maximum(b.rq,1e-6));b.ur[0]=0;sc_={};ex={}
    for M in range(3):
        srcs=[(wt,l,Y[:,:]@z[nz]) for si_,wt,l,nz,Y in YYc[iy] if si_==si]
    # group by M: YYc order is M then l; recover M groups via decreasing l
    grp=[];last=99
    for wt,l,v in srcs:
        if l<=last: grp.append([])
        grp[-1].append((wt,l,v));last=l
    for g in grp:
        ls=[l for _,l,_ in g];ns=[len(v) for *_,v in g];o=np.cumsum([0]+ns);H=np.zeros((o[-1],)*2);M=ls[0] if len(ls)==LMAX+1-ls[0] else ls[0];lo=np.minimum(r,y);hi=np.maximum(r,y)
        for i,l in enumerate(ls):
            H[o[i]:o[i+1],o[i]:o[i+1]]+=S.Tl(iy,l,tv,0*r,0*r,0*r)
            for j,l2 in enumerate(ls):
                v=sum(ck(l,kk,l2,M)*lo**kk/hi**(kk+1) for kk in range(abs(l-l2),l+l2+1,2));H[o[i]:o[i+1],o[j]:o[j+1]]-=.5*(S.UG(b,l)[0]*(v*w))@S.UG(b,l2)[0].T
        Y=np.concatenate([v for *_,v in g]);X=np.linalg.solve(H,Y)
        for i,(wt,l,v) in enumerate(g):
            T=S.Tl(iy,l,tv,L[0],L[1],W+.002);sc_[l]=sc_.get(l,0)+wt*v@np.linalg.solve(T,v);ex[l]=ex.get(l,0)+wt*v@X[o[i]:o[i+1]]
    print('%6.3f %8.4f | %8.4f |'%(y,sum(sc_.values()),sum(ex.values())),' '.join('%.4f'%sc_.get(l,0) for l in range(4)),'|',' '.join('%.4f'%ex.get(l,0) for l in range(4)))
