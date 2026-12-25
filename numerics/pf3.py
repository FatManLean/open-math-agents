"""Full PF scheme (exact Coulomb), re-optimised.  x=[eta(6),mu,kx,theta | w(5) | log ratio]"""
import sys,json,time,os,numpy as np
from pf1 import *
class PF:
    def __init__(s,lm,nb,n=9,name='Cl'):
        s.A=A=make(name,n,lm,nb);s.Ct=Ct=Cert(A,None);no=A.no;s.js,s.jp=no[0]-1,no[1]-1;s.rm=[np.ones(b.shape[1],bool) for b in A.bas];s.rm[0][s.js]=0;s.rm[1][s.jp]=0
        nz=lambda f:f/f.sum();r=A.r;p2=A.p**2;s2=A.S[:,-1]**2;s.D=[p2,s2,nz(p2*r*r),nz(p2/r),nz(p2*r**4)];s.Y=[A.Y(0,f) for f in s.D];s.DDw=np.array([[f@y for y in s.Y] for f in s.D]);s.gap0=dict(Cl=.0948,F=.05)[name]
        b=A.bas;s.Fb=[b[l].T@A.FP[l]@b[l] for l in range(lm+1)];s.Ub=[(b[l]*A.U[:,None]).T@b[l] for l in range(lm+1)];s.Vbj=[[(b[l]*y[:,None]).T@b[l] for y in Ct.YB] for l in range(lm+1)];s.Ybj=[[(b[l]*y[:,None]).T@b[l] for y in s.Y] for l in range(lm+1)]
        s.ix={}
        for k,P in Ct.P.items():
            n=len(P.W);vv=np.zeros(n,bool);rr=np.zeros(n,bool);cq=np.zeros(n,bool)
            for i,(a,c) in enumerate(P.ch):
                ra,rc=s.rm[a],s.rm[c];o=slice(P.off[i],P.off[i+1]);vv[o]=((~ra)[:,None]&(~rc)[None]).ravel();rr[o]=(ra[:,None]&rc[None]).ravel()
            s.ix[k]=(vv,~(vv|rr),rr)
    def C(s,x):
        A=s.A;et,mu,kx,th,w=x[:6],x[6],x[7],x[8],x[9:14];no=A.no;p=A.p;iv=no[1]-1;Cs=[];s.m0=None
        Vb=[sum(e*v for e,v in zip(et,s.Vbj[l])) for l in range(A.lmax+1)];Fb,Ub=s.Fb,s.Ub;s.Vb=Vb;Dc=.5*et@s.Ct.DD@et
        Vpp=Vb[1][iv,iv];cp=(1+th)*(A.F0-.2*A.F2)-A.eps+Vpp-mu;kap=cp-(A.eps-Vpp+mu)+kx;ph=[sum(e*v for e,v in zip(w,s.Ybj[l])) for l in range(A.lmax+1)]
        for l in range(A.lmax+1):
            n=len(Fb[l]);c=np.zeros((n,n));q=slice(no[l],n);c[q,q]=(Fb[l]-(1+th)*Ub[l]-Vb[l])[q,q]+mu*np.eye(n-no[l])
            if l==0:
                S=A.S;o=slice(0,no[0]);Fsp=(S*A.Y0[:,None]).T@S;Gsp=(S*p[:,None]).T@A.G[1]@(S*p[:,None])/3;c[o,o]=-Fb[0][o,o]+(1+th)*(Fsp-Gsp)+Vb[0][o,o]-(mu+kap)*np.eye(no[0])
            if l==1: o=slice(0,iv);c[o,o]=-Fb[1][o,o]+Vb[1][o,o]-(mu+kap)*np.eye(iv);c[iv,iv]=cp
            if l<2:
                o=slice(0,no[l]);c[o,q]=ph[l][o,q];c[q,o]=c[o,q].T;j=no[l]-1
                for i in range(j): c[i,j]=c[j,i]=ph[l][i,j]
            if l==1: m0=(Fb[1]-Vb[1])[no[1]:,iv];m=m0-c[iv,no[1]:];c[q,q]-=np.outer(m,m)/kx;s.m0=m0
            Cs.append(c)
        return Cs,Dc,cp,kap
    def ev(s,x,full=False):
        A=s.A;Ct=s.Ct;lm=A.lmax;C,Dc,cp,kap=s.C(x);rat=np.exp(x[14]);w=x[9:14];P0=Ct.P['0'];Q=[np.zeros_like(c) for c in C];Q[0][s.js,s.js]=rat;Q[1][s.jp,s.jp]=1.
        G,e=solveT(A,P0,C,Kop(A,Q),s.rm)
        if e<=.01 or min(np.linalg.eigvalsh(g)[0] for g in G)<-1e-7: return dict(eig=min(e,0)-.5,rr=e,cost=None),None
        Kc=Kop(A,G);d=w@s.DDw@w;ph=[sum(a*v for a,v in zip(w,s.Ybj[l])) for l in range(lm+1)];K2=[Kc[l]-ph[l]@G[l]-G[l]@ph[l]+d*G[l] for l in range(lm+1)]
        out={};th=x[8];no=A.no;b=A.bas;costs={}
        for k,P in Ct.P.items():
            vv,m,rr=s.ix[k];add=np.zeros_like(P.W)
            for i,(a,c) in enumerate(P.ch):
                o=slice(P.off[i],P.off[i+1]);qa=np.where(s.rm[a],0,1/(rat if a==0 else 1.));qc=np.where(s.rm[c],0,1/(rat if c==0 else 1.));add[o,o]=2*(np.kron(np.diag(qa),K2[c])+np.kron(K2[a],np.diag(qc)))
            H=P.one(C)-P.W;ii=vv|m;mm=np.zeros_like(vv);H2=H.copy();H2[np.ix_(m,m)]-=add[np.ix_(m,m)];ee,uu=np.linalg.eigh(H2[np.ix_(ii,ii)]);out[k]=float(ee[0]);out['M'+k]=float(np.linalg.eigvalsh(H2[np.ix_(m,m)])[0])
            if k=='1n' or min(out[j] for j in out)<=.004: continue
            H3=H.copy();H3[np.ix_(m,m)]-=add[np.ix_(m,m)];H3[np.ix_(ii,rr)]=0;H3[np.ix_(rr,ii)]=0;L=P.L;v=np.zeros(P.off[-1]);i=P.ch.index((1,1));iv=s.jp;v[P.off[i]:P.off[i+1]]=np.outer(np.eye(len(C[1]))[iv],np.eye(len(C[1]))[iv]).ravel()
            Wv=P.W@v;phi=aL(1,1,L)*4*np.pi/(2*L+1)*A.Y(L,A.p**2);Jv=np.zeros(P.off[-1])
            for j,(a,c) in enumerate(P.ch): Jv[P.off[j]:P.off[j+1]]=aL(a,c,L)*((b[a]*phi[:,None]).T@b[c]).ravel()
            aa=np.zeros(P.off[-1]);av=np.r_[np.zeros(no[1]),-s.m0];MM=np.zeros((len(C[1]),)*2);MM[:,iv]+=av;MM[iv,:]+=av;aa[P.off[i]:P.off[i+1]]=MM.ravel();pm=P.m
            sol=lambda y:float(y@np.linalg.solve(H3,y));x0=(1+th)*pm*(Wv-2*Jv);x1=(1+th)*pm*Wv
            if L==0:
                base=np.zeros(P.off[-1])
                for j,(a,c) in enumerate(P.ch): base[P.off[j]:P.off[j+1]]=(-1)**a*np.sqrt(2*a+1)*(s.Fb[a]-s.Vb[a]).ravel()
                costs[0,0]=('fix',sol(np.sqrt(2)*pm*base-(x0+aa)/np.sqrt(6)))
            else: costs[L,0]=('w',sol(x0+aa))
            costs[L,1]=('w',sol(x1+aa))
        em=min(out[k] for k in Ct.P);o=dict(eig=em,rr=e,sec={k:round(v,3) for k,v in out.items()},cp=round(float(cp),3),Dc=round(float(Dc),4),th=round(float(th),3),allowed=round(float(s.gap0-A.eps*th),4),cost=None)
        if em>.004: o['cost']=round(float(max(.5*sum(q if t=='fix' else ww[k]*q for k,(t,q) in costs.items()) for ww in Ct.ws)+Dc),4)
        return o,(C,G)
def score(o):
    if o['cost'] is None: return o['eig']-max(0,o.get('Dc',0)-.04)*3
    g=o['allowed']-o['cost'];return .2*g if g<=0 else min(o['eig'],2*g)
if __name__=='__main__':
    nm,seed,lim,lm,nb=sys.argv[1],int(sys.argv[2]),float(sys.argv[3]),int(sys.argv[4]),int(sys.argv[5]);S=PF(lm,nb);fn=f'pf3_{nm}.json';rng=np.random.default_rng(seed);t0=time.time()
    if os.path.exists(fn): best=np.array(json.load(open(fn))['x'])
    else: best=np.r_[json.load(open('as4_free.json'))['x'],[1.05,-.35,.22,-.02,.05],np.log(.8)]
    o,_=S.ev(best);bs=score(o);print('start',round(bs,4),o,round(time.time()-t0,2),flush=True);sig=np.r_[np.full(6,.05),.03,.04,.15,np.full(5,.12),.2];w=1.
    while time.time()-t0<lim:
        y=best+w*sig*rng.normal(size=15)*(rng.random(15)<.4)
        if y[7]<.008 or y[8]<0: continue
        try: o,_=S.ev(y)
        except np.linalg.LinAlgError: continue
        q=score(o)
        if q>bs: bs,best=q,y;w=min(2,w*1.3);json.dump(dict(x=y.tolist(),out=str(o),s=q),open(fn,'w'));print(round(time.time()-t0),'%.4f'%bs,o,y.round(3).tolist(),flush=True)
        else: w=max(.08,w*.98)
