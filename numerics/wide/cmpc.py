"""compare: FE cost for v=2p_z up (same weights) with the independent cost, and all pieces of the value"""
import sys;name=sys.argv[1];dat=sys.argv[2];sys.argv=['x',name];import os;os.environ['SM']='1'
import fyo;from fyo import *
q=pickle.load(open(name,'rb'));mkworld(q['v']);xi_=np.zeros(WW.ng);xi_[:len(q['xi'])]=q['xi'];absorbF(xi_,np.zeros(WW.ng));x=q['x'];om=np.array(q['om'])
def wv(h):
    sg=[np.eye(2),np.array([[0,1],[1,0]]),np.array([[0,-1j],[1j,0]]),np.diag([1,-1])];h=np.asarray(h,complex);h=h/np.linalg.norm(h);T=np.einsum('is,jt->ijst',h,h.conj());w={}
    for S in (0,1):
        a=np.zeros(3)
        for q_ in ([0] if S==0 else [1,2,3]): M=np.einsum('ijst,ts->ij',T,sg[q_])/np.sqrt(2);tr=np.trace(M)/3;X=(M-M.T)/2;Y_=(M+M.T)/2-tr*np.eye(3);a+=[3*abs(tr)**2,np.linalg.norm(X)**2,np.linalg.norm(Y_)**2]
        for L in range(3): w[L,S]=a[L]
    return w
vz=np.zeros((3,2));vz[2,0]=1;W=wv(vz);print('weights z-up',{k:round(float(v),3) for k,v in W.items()});print('worst of the 60:',max(({k:round(float(v),3) for k,v in w.items()} for w in jg.WS),key=lambda w:w[2,1]))
per=[];keys={}
for i in range(len(YS)):
    F=facsF(i,x,T0);t={}
    for key,M,wt,c,J in jg.SRC[i]: S_=solveT(jf.PS[i],None,M,c+J@om);t[key]=t.get(key,0)+wt*S_@sl.cho_solve(F[M],S_)
    per.append(t)
YLw=np.array(src1.YL) if hasattr(src1,'YL') else np.array(jg.YL)
cz=np.array([sum(jg.wfac(W,k)*v for k,v in t.items()) for t in per]);cw=np.array([sum(jg.wfac(w,k)*v for t in per for k,v in t.items()) for w in jg.WS]);print('FE cost z-up',cz.sum(),'max over 60 v',cw.max(),'gap0',WW.gap0,'D/2',.5*WW.et0@WW.DD@WW.et0)
pickle.dump(dict(cz=cz/YLw,YL=YLw),open('cmpc.pkl','wb'))
