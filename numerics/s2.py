import re
exec(open('shor.py').read().split("if __name__")[0])
import time,pickle
P0=Pair(R,0);z=None;best={}
for t,mu in ((.1,.128),(.15,.128),(.2,.128),(.2,.15),(.2,.18),(.25,.15),(.25,.18)):
    tt=time.time();m,z,ev,C=optimize(R,[P0],1.,t,mu,z0=z,betas=(100,400,1500));best[t,mu]=(m,z)
    e,U=np.linalg.eigh(P0.H(C));v=U[:,0];desc=[]
    for i,(a,b) in enumerate(P0.ch):
        w=(v[P0.off[i]:P0.off[i+1]].reshape(C[a].shape[0],C[b].shape[0]))**2;n=(2,1,0,0,0)[a];desc.append((a,round(w[:n,:n].sum(),3),round(2*w[:n,n:].sum(),3),round(w[n:,n:].sum(),3)))
    print(f't={t} mu={mu} cost={.43*t*t:.4f} min={m:.4f} {ev[0].round(4)} vec(l,gg,gQ,QQ)={desc} {time.time()-tt:.0f}s',flush=True)
pickle.dump(best,open('s2.pkl','wb'))
