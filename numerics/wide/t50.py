import sys,os;sys.argv=['x'];from fy import *;import rx,cz
q=pickle.load(open('fyo_l.pkl','rb'));mkworld(q['v']);xi_=np.zeros(WW.ng);xi_[:len(q['xi'])]=q['xi'];absorbF(xi_,np.zeros(WW.ng));x=q['x']
D=pickle.load(open('datl.pkl','rb'));T=rx.CT(D);rx.CRU=2;rx.SPH=1
import ex
for i in (14,19):
    s=jf.PS[i];y=s.y;L=s.L;tv=x@s.D4;M,g=s.T(0,tv,0.);r,w,U,G=s.r,s.w,s.U,s.G;rr=np.maximum(r,1e-9);par=FLD.get(y)
    Mz,A,K,B,(nc,ne,ns),Gz=cz.build(T,y,L,0,rr,par);n=len(U);N=np.zeros_like(M);po=ex.sto.orb(rr)
    print('y',y,'gap diff',np.abs(g-Gz)[r<40].max(),'tau diff',np.abs(tv-T.tau(rr,y))[r<40].max(),'pot diff',np.abs(s.UK+s.extra-T.pot(rr)/rr)[(r<40)&(r>1e-3)].max(),'at',r[(r<40)&(r>1e-3)][np.abs(s.UK+s.extra-T.pot(rr)/rr)[(r<40)&(r>1e-3)].argmax()])
    for a in range(nc):
        for b in range(nc):
            H=(U*(Mz[:,a,b]*w))@U.T
            if a==b: H+=(G*(w/K[:,a]))@G.T
            if a==b and a<2: H-=kacc(s,a,ex.sto.orb)
            N[a*n:(a+1)*n,b*n:(b+1)*n]=H
    for l,ix in ((0,(0,1)),(1,(2,))):
        P=np.array([U@(w*po[j]) for j in ix]);F=np.array([U@(w*T.gf[j](rr)) for j in ix]);o=slice(l*n,(l+1)*n);N[o,o]+=P.T@F+F.T@P+P.T@T.b[l]@P
        Cn=N[o,o];PP=P@(Cn)@P.T;print('PP target',D['PP%d'%l].round(5).tolist())
    e1=sl.eigvalsh(M,subset_by_index=[0,2]);e2=sl.eigvalsh(N,subset_by_index=[0,2]);print('eig FE',e1,'eig from plain numbers',e2)
    ev,v=sl.eigh(M,subset_by_index=[0,0]);v=v[:,0]
    for a in range(3): print('ch',a,[round(float(v[a*n:(a+1)*n]@(M-N)[a*n:(a+1)*n,b*n:(b+1)*n]@v[b*n:(b+1)*n]),6) for b in range(4)])
    print('rest',v@(M-N)@v)
