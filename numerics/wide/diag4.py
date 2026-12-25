from ns2 import *
v=pickle.load(open('ns2_a.pkl','rb'))['bv'];s=build(v);C=s.g.S.Cm;no=s.no;A=s.g.A;Q=s.Q
for l in (0,1):
    q=slice(no[l],None);e,u=np.linalg.eigh(C[l][q,q])
    for i in range(no[l]):
        c=C[l][q,i];w=(u.T@c)**2;print('c',(l,i),'norm2 %.4f'%(c@c),'c C^-1 c %.4f'%(w/e).sum(),'spectral weights (e,w):',[(round(float(a),2),round(float(b),4)) for a,b in zip(e,w) if b>.002],'r-dist',[round(float((((c@Q.U[l][q])**2*Q.w)[(Q.r>=a)&(Q.r<b)]).sum()),4) for a,b in ((0,.3),(.3,.6),(.6,1),(1,2),(2,4),(4,99))])
Z=np.zeros((s.n,s.n));s.t0=0.
for nm,T in (('tau=0',Z),):
    for tt in (0.,):
        K,_=s.Kc(T+.0);print(nm,'K:' if K is not None else 'T not positive');
        if K is not None: print(np.c_[s.ys,K].round(3))
# second order with C only and with V_y/2 at selected y, tau=0
for y_i in (6,9,10,11,12,14):
    ls=range(0,5);V=s.k.V[y_i][0];sz=[len(C[l]) for l in ls];off=np.cumsum([0]+sz);q=np.concatenate([np.arange(off[j]+no[l],off[j+1]) for j,l in enumerate(ls)]);T0=sl.block_diag(*[C[l][no[l]:,no[l]:] for l in ls]);ip=off[1];S1=V[q,ip];c=np.zeros(off[-1]);c[off[1]:off[2]]=C[1][:,0];c=c[q];Tv=T0-.5*V[np.ix_(q,q)]
    f=lambda M,a,b:float(a@np.linalg.solve(M,b));print('y %.2f'%s.ys[y_i],'C only: VV %.3f cc %.3f Vc %.3f tot %.3f'%(f(T0,S1,S1),f(T0,c,c),f(T0,S1,c),f(T0,S1-c,S1-c)),'| C-V/2 (min eig %.3f): VV %.3f cc %.3f tot %.3f'%(np.linalg.eigvalsh(Tv)[0],f(Tv,S1,S1),f(Tv,c,c),f(Tv,S1-c,S1-c)))
