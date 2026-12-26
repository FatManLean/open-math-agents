"""shape of C_iQ (i=1s,2s) of gwo_a : best small set of functions r^n e^{-z r}"""
from ldq import *
q=loadq('gwo_a.pkl');s=jf.PS[10];cf_=jf.cf;U,w,r=s.U,s.w,s.r;P=np.array([U@(w*np.interp(r,cf_.rg,p)) for p in cf_.pf[0]]);N=np.linalg.inv(P@P.T);n=s.n;Q=np.eye(n)-P.T@N@P;C=s.b.Cl[0];g=[Q@C@(N@P)[a] for a in (0,1)]
K=.5*(s.G*w)@s.G.T+(U*w)@U.T;R=np.linalg.cholesky(np.linalg.inv(K)).T      # |R f|^2 = f K^-1 f
print('norms',[np.linalg.norm(R@h) for h in g]);fr=[(h@U) for h in g]
for R_ in (.02,.05,.1,.2,.4,.7,1,1.5,2,3,4,6,8): print(R_,[round(float(np.interp(R_,r,f)),3) for f in fr])
cand=[(m,z) for m in (1,2,3) for z in (.5,.75,1,1.25,1.5,2,2.25,2.75,3.5,4.5,6,8,9.5,11,13,16,20)]
F=np.array([R@(Q@(U@(w*r**m*np.exp(-z*r)))) for m,z in cand]).T;F/=np.linalg.norm(F,axis=0);T=np.array([R@h for h in g]).T
sel=[]
for k in range(12):
    best=(9,None)
    for j in range(len(cand)):
        if j in sel: continue
        A=F[:,sel+[j]];e=T-A@np.linalg.lstsq(A,T,rcond=1e-10)[0];v=np.linalg.norm(e)
        if v<best[0]: best=(v,j)
    sel.append(best[1]);A=F[:,sel];e=T-A@np.linalg.lstsq(A,T,rcond=1e-10)[0];print(k+1,cand[best[1]],'res',np.linalg.norm(e,axis=0).round(5))
pickle.dump((r,fr),open('ciq.pkl','wb'))
