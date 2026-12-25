"""frb with the missing condition: D_new = D + kappa_B >= 0 on everything, H''_new = (K-kappa)+(K-kappa) - V, Schur complement onto B^2 with positive zz block."""
from frb import *
class FRK(FRB):
    def ev(s,v,full=False,dl=0.):
        S=s.S;A=s.A;no=A.no;lm=A.lmax;b=A.bas;x=getx(s.name,v);S.prep(x);C=S.Cm;th=x[8];K=s.simpleK(v[14:17]);Ch=[];Kn=[];dw=[];cb=[]
        for l in range(lm+1):
            D=C[l]-K[l];m=no[l]+s.nB[l];Dw=D[m:,m:];n=len(D);h=np.zeros((n,n))
            if len(Dw):
                e=float(np.linalg.eigvalsh(Dw)[0]);dw.append(e)
                if e<=.001: continue
                hb=D[:m,:m]-D[:m,m:]@np.linalg.solve(Dw,D[m:,:m]) if m else np.zeros((0,0))
            else: hb=D
            k_=np.zeros((n,n))
            if m:
                ee,u=np.linalg.eigh(hb);cb.append(float(ee[0]));neg=np.maximum(dl-ee,0);k_[:m,:m]=(u*neg)@u.T;hb=(u*np.maximum(ee,dl))@u.T
            h[:m,:m]=hb;Ch.append(h);Kn.append(K[l]-k_)
        if min(dw+[1])<=.001: return -5+min(dw),dict(dw=np.round(dw,3))
        out={};costs={};Ct=S.Ct;iv=S.jp;Fb=S.Fb;Vb=S.Vb;m0=S.m0;zmin=[]
        for k,P in Ct.P.items():
            W=S.W0[k];bb=s.sec[k];pp=P.pp;qq=P.qq;H2=P.one(Kn)-W;z=~bb;Hz=H2[np.ix_(z,z)]
            try: cz=sl.cho_factor(Hz-1e-4*np.eye(len(Hz)),lower=True,check_finite=False)
            except np.linalg.LinAlgError:
                e=float(sl.eigh(Hz,eigvals_only=True,subset_by_index=[0,0])[0]);return -3+max(e,-1),dict(sector=k,zz=e,cb=np.round(cb,3),dw=np.round(dw,3))
            Hb=H2[np.ix_(bb,bb)];X=H2[np.ix_(z,bb)];Y=sl.solve_triangular(cz[0],X,lower=True,check_finite=False);SS=Hb-Y.T@Y
            F=P.one(Ch)[np.ix_(bb,bb)]+SS;Ex=(P.one(C)-W)[np.ix_(bb,bb)];p=pp[bb];q=qq[bb];m=~p&~q;F[p]=0;F[:,p]=0
            F[np.ix_(p,p)]=Ex[np.ix_(p,p)];F[np.ix_(p,m)]=Ex[np.ix_(p,m)];F[np.ix_(m,p)]=Ex[np.ix_(m,p)]
            eq=np.linalg.eigvalsh(F[np.ix_(q,q)])[0]
            if eq<=.002: out[k]=eq-1;out['q'+k]=eq;continue
            ii=~q;Hi=F[np.ix_(ii,ii)]-F[np.ix_(ii,q)]@np.linalg.solve(F[np.ix_(q,q)],F[np.ix_(q,ii)]);out[k]=float(np.linalg.eigvalsh(Hi)[0])
            if full:
                zmin.append(float(sl.eigh(Hz,eigvals_only=True,subset_by_index=[0,0])[0]));out['q'+k]=float(eq);ex=Ex.copy();ex[np.ix_(p,q)]=0;ex[np.ix_(q,p)]=0;out['ex'+k]=float(np.linalg.eigvalsh(ex[np.ix_(ii,ii)]-ex[np.ix_(ii,q)]@np.linalg.solve(ex[np.ix_(q,q)],ex[np.ix_(q,ii)]))[0])
            if k=='1n' or min(out[j] for j in Ct.P if j in out)<=.002: continue
            L=P.L;v_=np.zeros(P.off[-1]);i=P.ch.index((1,1));n1=len(C[1]);v_[P.off[i]:P.off[i+1]]=np.outer(np.eye(n1)[iv],np.eye(n1)[iv]).ravel();Wv=W@v_;phi=aL(1,1,L)*4*np.pi/(2*L+1)*A.Y(L,A.p**2);Jv=np.zeros(P.off[-1])
            for j,(a_,c) in enumerate(P.ch): Jv[P.off[j]:P.off[j+1]]=aL(a_,c,L)*((b[a_]*phi[:,None]).T@b[c]).ravel()
            aa=np.zeros(P.off[-1]);av=np.r_[np.zeros(no[1]),-m0];MM=np.zeros((n1,)*2);MM[:,iv]+=av;MM[iv,:]+=av;aa[P.off[i]:P.off[i+1]]=MM.ravel();pm=P.m;sol=lambda y:float(y[bb][ii]@np.linalg.solve(Hi,y[bb][ii]));x0=(1+th)*pm*(Wv-2*Jv);x1=(1+th)*pm*Wv
            if L==0:
                base=np.zeros(P.off[-1])
                for j,(a_,c) in enumerate(P.ch): base[P.off[j]:P.off[j+1]]=(-1)**a_*np.sqrt(2*a_+1)*(Fb[a_]-Vb[a_]).ravel()
                costs[0,0]=('fix',sol(np.sqrt(2)*pm*base-(x0+aa)/np.sqrt(6)))
            else: costs[L,0]=('w',sol(x0+aa))
            costs[L,1]=('w',sol(x1+aa))
        em=min(out[k] for k in Ct.P);alw=S.gap0-A.eps*th;o=dict(sec={k:round(float(q),3) for k,q in out.items()},dw=np.round(dw,3).tolist(),cb=np.round(cb,3).tolist(),zz=np.round(zmin,4).tolist(),cp=round(float(S.cp),3),Dc=round(float(S.Dc),4),allowed=round(float(alw),4),cost=None)
        if em<=.002: return -1+max(em,-3)-3*max(0,S.Dc-.05),o
        c=max(.5*sum(q if t=='fix' else ww[k]*q for k,(t,q) in costs.items()) for ww in Ct.ws)+S.Dc;o['cost']=round(float(c),4);return min(em,alw-c),o
if __name__=='__main__':
    from frmin import cfg2
    for f in ('frmin_F_4_4_3_2.pkl','frmin_F_5_5_4_3_2.pkl','frmin_F_6_6_5_4_3.pkl'):
        d=pickle.load(open(f,'rb'));nb=d['nb'];k=len(nb);s=FRK('F',4,8,cfg2(4,nb,np.exp(d['pl'][:k]),np.exp(d['pl'][k:]),(.12,60,8)),d['v'][:14]);print(nb,s.ev(d['v'],True),flush=True)
    from frt import cfg
    for name,bb in (('F',(8,8,7,6,5)),('Cl',(8,8,7,6,5))):
        v=pickle.load(open(f'frs_{name}_s1.pkl','rb'))['bv'];rg=(.25,40) if name=='F' else (.2,50);ext=(.12,60,9) if name=='F' else (.1,80,9);s=FRK(name,4,8,cfg(name,4,bb,rg,ext),v[:14]);print(name,bb,s.ev(v,True),flush=True)
