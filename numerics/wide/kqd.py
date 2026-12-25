from kq import *
s=KQ(sys.argv[1]);b=pickle.load(open('kq_rho.pkl','rb'));rho=b[1]
g=s.g;S=g.S;A=g.A;C=S.Cm;P=S.Ct.P['0'];W=S.W0['0'];Hx=P.one(C)-W;pp,qq=P.pp,P.qq;M=np.where(~pp&~qq)[0];q=np.where(qq)[0]
Gq=Hx[np.ix_(M,q)]@np.linalg.solve(Hx[np.ix_(q,q)],Hx[np.ix_(q,M)]);HM=Hx[np.ix_(M,M)]
print('H_MM low',np.linalg.eigvalsh(HM)[:4].round(4),'exact effective low',np.linalg.eigvalsh(HM-Gq)[:4].round(4))
# rebuild KM through a hook
import types
src=inspect.getsource(KQ.ev) if False else None
s.ev(rho);KM=s.KM['0'][np.ix_(M,M)];print('sym',np.abs(KM-KM.T).max(),'K-Gq low eig (>=0 expected)',np.linalg.eigvalsh(KM-Gq)[:3].round(4),'top',np.linalg.eigvalsh(KM-Gq)[-3:].round(3))
e,u=np.linalg.eigh(HM-KM);z=u[:,0];print('lowest',e[:4].round(4),'H_MM',z@HM@z,'K',z@KM@z,'exact G',z@Gq@z,'one-body C',z@P.one(C)[np.ix_(M,M)]@z)
off=P.off
for i,(a,c) in enumerate(P.ch):
    full=np.zeros(P.off[-1]);full[M]=z;B=full[off[i]:off[i+1]].reshape(A.bas[a].shape[1],-1);print((a,c),'weight',(B**2).sum().round(3),'P rows',(B[:g.no[a]]**2).sum(1).round(3))
    if a<2:
        for p in range(g.no[a]):
            m=B[p]@s.Q.U[c];d=m*m*s.Q.w
            if d.sum()>.02: print('    m for P index',p,'weight in r<.3,.6,1,2,4:',[round(float(d[(s.Q.r>=x)&(s.Q.r<y)].sum()),3) for x,y in ((0,.3),(.3,.6),(.6,1),(1,2),(2,4),(4,99))])
