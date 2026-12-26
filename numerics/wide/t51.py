import sys,os;sys.argv=['x'];from fy import *;import rx,cz
q=pickle.load(open('fyo_l.pkl','rb'));mkworld(q['v']);xi_=np.zeros(WW.ng);xi_[:len(q['xi'])]=q['xi'];absorbF(xi_,np.zeros(WW.ng));x=q['x']
D=pickle.load(open('datl.pkl','rb'));T=rx.CT(D);rx.CRU=2;rx.SPH=1
for i in (14,19):
    s=jf.PS[i];y=s.y;L=s.L;tv=x@s.D4;M,g=s.T(0,tv,0.);r,w,U,G=s.r,s.w,s.U,s.G;par=FLD.get(y);n=len(U);ev,v=sl.eigh(M,subset_by_index=[0,0]);v=v[:,0]
    rf,wf,Uf,Cs=fineU(s);rr=r.copy();rr[0]=0;br=np.r_[0,np.where(np.diff(rr)<=1e-13*rr[1:])[0]+1,len(rr)];j=[(rr[a],rr[b-1]) for a,b in zip(br[:-1],br[1:]) if rr[a]<=y*1.3 and rr[b-1]>=y*.75];print('y',y,'ev',ev,'elements near y',np.round(j,4).tolist(),'orders',np.diff(br)[:3])
    k=rf<44;Mc=cz.build(T,y,L,0,np.maximum(r,1e-9),par)[0];Mf=cz.build(T,y,L,0,rf,par)[0]
    cc=np.array([v[a*n:(a+1)*n]@U for a in range(L+1)]);cf=np.array([v[a*n:(a+1)*n]@Uf for a in range(L+1)])
    lc=np.einsum('ar,br,rab,r->',cc,cc,Mc[:,:L+1,:L+1],w);lf=np.einsum('ar,br,rab,r->',cf,cf,Mf[:,:L+1,:L+1],wf);print('local energy coarse %.6f fine %.6f'%(lc,lf),'norm',(cc**2*w).sum(),(cf**2*wf).sum())
    for l in range(0,14,3): print(l,'%.6f %.6f'%((cc[l]**2*Mc[:,l,l]*w).sum(),(cf[l]**2*Mf[:,l,l]*wf).sum()))
