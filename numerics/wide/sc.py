"""SCALAR SCHEME: T_y >= C + tau - K_y (K_y radial: ar, as, W; field with angular parts), sources V_y p_i untouched (all l), FE basis for every y"""
from richfe import *
from unif import ck
class SC(RS):
    def __init__(s,k,f,LL=8,split=1,n=5):
        super().__init__(k,lm=3);s.f=f;s.LL=LL;s.b=[YB(f,y,lm=1,n=n,split=split) for y in s.y];Q=s.Q
        for iy,b in enumerate(s.b):
            # add higher l
            y=s.y[iy];r=b.Q.r;w=b.Q.w;I=None
            # full FE functions (no projection) for l>=2 : rebuild from l=1 pieces via YB with lm=2
            b2=YB(f,y,lm=2,n=n,split=split);b.Q.U.append(b2.Q.U[2]);b.Q.G.append(b2.Q.G[2]);b.g.S.Cm.append(b2.g.S.Cm[2]);b.kin=[.5*(g*w)@g.T for g in b.Q.G];b.no=[0]*(LL+1);b.lm=2
            b.gl=[np.array([np.interp(r,np.r_[0,Q.r],np.r_[0,u]) for u in Q.U[l]]) if l<=s.g.lm else None for l in range(LL+1)]
            pr=[[np.where(r<f.rm,g(np.minimum(r,f.rm)),0) for g in ([f.S,f.S2] if a==0 else [f.p])] for a in (0,1)];lo=np.minimum(r,y);hi=np.maximum(r,y);b.VF={}
            for M in (0,1):
                for a in (0,1):
                    if M>a: continue
                    for l in range(M,LL+1):
                        v=0.
                        for kk in range(abs(l-a),l+a+1,2):
                            q=ck(l,kk,a,M)
                            if q: v=v+q*lo**kk/hi**(kk+1)
                        if np.ndim(v): b.VF[M,a,l]=[v*g for g in pr[a]]
    def UG(s,b,l): return (b.Q.U[min(l,2)],b.Q.G[min(l,2)],b.kin[min(l,2)])
    def Tl(s,iy,l,tv,ar,as_,W):
        b=s.b[iy];U,G,kin=s.UG(b,l);r,w=b.Q.r,b.Q.w;ur=b.ur
        return .5*(G*((1-ar)*w))@G.T+(U*((ur+tv-W+l*(l+1)/(2*r*r)*(1-as_))*w))@U.T
    def cost(s,tau,flds,t0=0.,tM=0.,exact=False,show=False):
        """flds[iy]=(ar,as,W) on the quadrature points of b; exact=True: coupled channels instead of the scalar bound"""
        S=s.g.S;C=S.Cm;no=s.no;KY=[];low=[]
        for iy in range(s.ny):
            b=s.b[iy];r,w=b.Q.r,b.Q.w;b.ur=s.f.U(np.maximum(b.rq,1e-6));b.ur[0]=0.;tv=np.interp(r,s.kn,tau@s.Hy[:,iy]);y=s.y[iy];K=[]
            for M in range(0,3):
                if exact:
                    ls=list(range(M,s.LL+1));ns=[s.UG(b,l)[0].shape[0] for l in ls];o=np.cumsum([0]+ns);H=np.zeros((o[-1],)*2);lo=np.minimum(r,y);hi=np.maximum(r,y)
                    for i,l in enumerate(ls):
                        H[o[i]:o[i+1],o[i]:o[i+1]]+=s.Tl(iy,l,tv,0*r,0*r,0*r)-t0*np.eye(ns[i])
                        for j,l2 in enumerate(ls):
                            v=sum(ck(l,kk,l2,M)*lo**kk/hi**(kk+1) for kk in range(abs(l-l2),l+l2+1,2));H[o[i]:o[i+1],o[j]:o[j+1]]-=.5*(s.UG(b,l)[0]*(v*w))@s.UG(b,l2)[0].T
                    e=np.linalg.eigvalsh(H)[0];low.append((e,iy,M));K.append((ls,o,sl.cho_factor(H) if e>0 else None))
                else:
                    ar,as_,W=flds[iy];ls=list(range(M,s.LL+1));Fs=[]
                    for l in ls:
                        T=s.Tl(iy,l,tv,ar,as_,W);T-=t0*np.eye(len(T))
                        if M==0: low.append((np.linalg.eigvalsh(T)[0],iy,l))
                        try: Fs.append(sl.cho_factor(T))
                        except Exception: Fs.append(None)
                    K.append((ls,None,Fs))
            KY.append(K)
        s.low=low
        if min(low)[0]<=0: return -9.,{'T':min(low)}
        res={};lows={}
        for k,(L,cols,E1,E2) in s.sec.items():
            P=S.Ct.P[k];Hx=s.modH(k,P,P.one(C)-S.W0[k]);nc=len(cols);qa=np.array([q for *_,q in cols]);ca=np.array([c_ for _,_,c_,_,_ in cols]);aa=np.array([a for _,a,_,_,_ in cols]);ia=np.array([i for *_,i,_ in cols]);uy=np.array([s.Uy[c_][no[c_]+q] if c_<=s.lm else np.interp(s.y,s.Q.r,s.Q.U[c_][no[c_]+q]) for c_,q in zip(ca,qa)])
            for sg in (1,-1):
                Z=np.zeros((nc,nc))
                for iy in range(s.ny):
                    b=s.b[iy];w=b.Q.w
                    for M in range(L+1):
                        fa,ga=s.amp[k][M];f=fa*uy[:,iy];g=-sg*ga*np.array([s.cy[a][i,iy] for a,i in zip(aa,ia)]);wt=s.wy[iy]*(1 if M==0 else 2);ls,o,Fs=KY[iy][M];Ys=[]
                        for l in ls:
                            U=s.UG(b,l)[0];Y=np.zeros((U.shape[0],nc))
                            for a in (0,1):
                                if (M,a,l) in b.VF:
                                    for i in range(no[a]):
                                        m1=(aa==a)&(ia==i)&(f!=0)
                                        if m1.any(): Y[:,m1]+=np.outer(U@(w*b.VF[M,a,l][i]),f[m1])
                            m2=(ca==l)&(g!=0)
                            if m2.any(): Y[:,m2]+=(U@(b.gl[l][[no[l]+q for q in qa[m2]]]*w).T)*g[m2]
                            Ys.append(Y)
                        if exact: Y=np.vstack(Ys);Z+=wt*(Y.T@sl.cho_solve(Fs,Y))
                        else:
                            for F,Y in zip(Fs,Ys):
                                if np.abs(Y).max()>0: Z+=wt*(Y.T@sl.cho_solve(F,Y))
                Bm=(E1+sg*E2)/np.sqrt(2);HM=Bm.T@Hx@Bm-Z-tM*np.eye(nc);inv={(a,c_):j for j,(a,c_) in enumerate(P.ch)};PPv=[]
                for j,(a,c_) in enumerate(P.ch):
                    if a<2 and c_<2:
                        for i in range(no[a]):
                            for i2 in range(no[c_]):
                                v=np.zeros(P.off[-1]);v[P.off[j]+i*s.sz[c_]+i2]+=1;v[P.off[inv[(c_,a)]]+i2*s.sz[a]+i]+=sg*(-1)**(a+c_-L);nn=np.linalg.norm(v)
                                if nn>1e-9: PPv.append(v/nn)
                if PPv: u,sv,_=np.linalg.svd(np.array(PPv).T,full_matrices=False);PPv=u[:,sv>1e-6]
                else: PPv=np.zeros((P.off[-1],0))
                HA=PPv.T@Hx@PPv;LA=Bm.T@Hx@PPv;H=np.block([[HA,LA.T],[LA,HM]]);e=np.linalg.eigvalsh(H)[0];lows[k,sg]=float(e);res[k,sg]=(H,PPv,Bm)
        bad=min(lows.values())
        if bad<=0: return -1+bad,{'low':{k:round(v,4) for k,v in lows.items()}}
        q={}
        for k in s.sec:
            for key,ty,yv in s.k.src[k]:
                tot=0
                for sg in (1,-1):
                    H,PPv,Bm=res[k,sg];yy=np.r_[PPv.T@yv,Bm.T@yv]
                    if np.abs(yy).max()<1e-12: continue
                    tot+=yy@np.linalg.solve(H,yy)
                q[key]=(ty,float(tot))
        cs=[.5*sum(x if t_=='fix' else ww[key]*x for key,(t_,x) in q.items()) for ww in S.Ct.ws];return float(S.gap0-S.Dc-max(cs)),{'low':{k:round(v,3) for k,v in lows.items()},'q':{k:round(x[1],4) for k,x in q.items() if x[1]>1e-3},'Tmin':min(low)}
if __name__=='__main__':
    st=pickle.load(open('tl_6_keep.pkl','rb'));v,T=st['v'],st['T'];t0=time.time();s,f=mkfe(v);S=SC(s.k,f);print('setup %.0fs'%(time.time()-t0),flush=True)
    r=S.cost(T,None,0.,.002,exact=True);print('EXACT with old tau',r,'%.0fs'%(time.time()-t0));print('min T per y',[(round(S.y[iy],2),round(e,4)) for e,iy,M in S.low if M==0])
