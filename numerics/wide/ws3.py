from fy import *
d=pickle.load(open('ws1.pkl','rb'));mkworld(d['v']);W=WW
def fitw(ex=None):
    A=[];b=[];tag=[]
    for i,Co in d['C'].items():
        s=jf.PS[i];Y=W.ys[i];U,w,r=s.U,s.w,s.r
        for l in (0,1,2):
            new=s.b.Cl[l];K=.5*(s.G*w)@s.G.T+(U*((1/(r*r)*.5*l*(l+1)+1.)*w))@U.T;R=sl.sqrtm(np.linalg.inv(K)).real;f=lambda X:(R@X@R).ravel()
            A.append(np.array([f(Y.dT[g][l] if Y.dT[g][l] is not None else 0*new) if l<2 else f((U*(Y.dT[g][2]*w))@U.T if Y.dT[g][2] is not None else 0*new) for g in range(W.ng)]).T);b.append(f(Co[l]-new));tag.append((YS[i],l,len(b[-1])))
    M=np.vstack(A);c=np.concatenate(b);sc=np.linalg.norm(M,axis=0)+1e-12;xi=np.linalg.lstsq(M/sc,c,rcond=1e-7)[0]/sc
    for (y,l,_),a_,b_ in zip(tag,A,b):
        e=(a_@xi-b_).reshape(int(len(b_)**.5),-1);s_=np.linalg.svd(e);P=None
        print(y,l,'res %.4f of %.4f'%(np.linalg.norm(e),np.linalg.norm(b_)),'sv',s_[1][:4].round(4))
    return xi
fitw()
