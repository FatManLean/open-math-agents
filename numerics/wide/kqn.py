from kq import *
ys=np.geomspace(.01,40,70);s=KQ(sys.argv[1],ys=ys);no=s.no;K0=[];K1=[]
for i in range(s.n):
    for m,L in ((0,K0),(1,K1)):
        ls=range(m,5);sz=[len(s.g.S.Cm[l]) for l in ls];off=np.cumsum([0]+sz);p=np.concatenate([np.arange(off[j],off[j]+no[l]) for j,l in enumerate(ls)]).astype(int);L.append(s.V[i][m][np.ix_(p,p)])
s.K=lambda rho,t=0.:(np.array(K0),np.array(K1));s.ev(np.zeros(s.n));A=s.g.A;Ct=s.g.S.Ct
for k,P in Ct.P.items():
    W=s.g.S.W0[k];KM=s.KM[k]
    for i,(a,c) in enumerate(P.ch):
        for j,(d,e) in enumerate(P.ch):
            if a>1 or d>1: continue
            na,nc,nd,ne=[A.bas[z].shape[1] for z in (a,c,d,e)];X=W[P.off[i]:P.off[i+1],P.off[j]:P.off[j+1]].reshape(na,nc,nd,ne)[:no[a],no[c]:,:no[d],no[e]:];Y=KM[P.off[i]:P.off[i+1],P.off[j]:P.off[j+1]].reshape(na,nc,nd,ne)[:no[a],no[c]:,:no[d],no[e]:]
            if np.abs(X).max()>1e-6 or np.abs(Y).max()>1e-6: print(k,(a,c),(d,e),'|W| %.4f |K| %.4f'%(np.linalg.norm(X),np.linalg.norm(Y)),'ratio %.4f resid %.1e'%((X*Y).sum()/max((Y*Y).sum(),1e-30),np.linalg.norm(X-Y*(X*Y).sum()/max((Y*Y).sum(),1e-30))/np.linalg.norm(X)))
