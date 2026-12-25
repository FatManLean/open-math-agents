from tb2 import *
def rebuild(k,Wb):
    """replace the local exchange bound by matrices Wb[l] on Q"""
    g=k.g;S=g.S;C=[c.copy() for c in S.Cm]
    for l in range(len(C)): q=slice(g.no[l],None);C[l][q,q]+=g.Wb[l][q,q]-Wb[l][q,q]
    return C
def fitl(g,l,lam=.25):
    """l-dependent local W >= K_P on Q_l"""
    Q=g.F.Q;q=slice(g.no[l],None);kn=KW_;H=np.array([np.interp(np.log(Q.r),np.log(kn),np.eye(len(kn))[i]) for i in range(len(kn))]);C=g.S.Cm[l];e,u=np.linalg.eigh(C[q,q]);w=np.exp(-(e-.15)/lam);c=(H*Q.w)@(w@(u.T@Q.U[l][q])**2);U=Q.U[l][q];AA=[];bb=[];z=np.full(len(kn),2.)
    for it in range(400):
        e,u=np.linalg.eigh((U*((z@H)*Q.w))@U.T-g.KP[l][q,q]);new=0
        for j in range(min(3,len(e))):
            if e[j]<-1e-5 or it==0: AA.append((H*Q.w)@(u[:,j]@U)**2);bb.append(u[:,j]@g.KP[l][q,q]@u[:,j]);new+=e[j]<-1e-4
        if it and not new: break
        z=linprog(c,A_ub=-np.array(AA),b_ub=-np.array(bb),bounds=[(-60,60)]*len(kn),method='highs').x
    return z,(Q.U[l]*((z@H)*Q.w))@Q.U[l].T
if __name__=='__main__':
    for tag in ('b','a'):
        v=pickle.load(open('ofb_%s.pkl'%tag,'rb'))['bv'];kq.LMX[0]=3;ns2.EXT=(.08,60,8);k=build(v[:16],nb=(4,)*4);g=k.g;out={}
        t,x,low,_=run(v,lm=3,EXT=(.08,60,8),nb=(4,)*4,show=False);out['W common']=round(t,4)
        t,x2,low,_=run(v,lm=3,EXT=(.08,60,8),nb=(4,)*4,show=False,C=rebuild(k,g.KP),X0=x);out['K_P exact']=(round(t,4),low[:3])
        zs=[fitl(g,l) for l in range(4)];t,x3,low,_=run(v,lm=3,EXT=(.08,60,8),nb=(4,)*4,show=False,C=rebuild(k,[z[1] for z in zs]),X0=x);out['W_l local']=(round(t,4),low[:3])
        g.S.Cm=rebuild(k,g.KP);out['two-body exact K_P']=two(k);print(tag,out,flush=True)
