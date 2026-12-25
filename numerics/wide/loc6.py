"""local K with general cut-off al(r) (1 near r=y, 0 near the nucleus and far out), all l, for larger y"""
src=open('chan4.py').read().split("if __name__=='__main__':")[0];exec(compile(src,'c4','exec'),globals())
kk6=np.geomspace(.03,30,18)
def locK(y,ra,rb,Ra,Rb,z0=None,Dl=None,betas=(30,100,300),it=80):
    r=Q.r;al=np.clip((r-ra)/(rb-ra),0,1)*np.clip((Rb-r)/(Rb-Ra),0,1);ex=np.where(al<1,c_*(1-al)/np.maximum(np.abs(r-y),1e-9),0)+.5*c_*(((r>ra)&(r<rb))/(rb-ra)+((r>Ra)&(r<Rb))/(Rb-Ra));ls=range(LM+1);C2=[(Dy(l,y) if Dl is None else Dl[l])-(Q.U[l]*(ex*Q.w))@Q.U[l].T for l in ls];lr=np.log(r);lk=np.log(kk6);nn=len(kk6);idx=np.clip(np.searchsorted(lk,lr)-1,0,nn-2);t=np.clip((lr-lk[idx])/(lk[idx+1]-lk[idx]),0,1)
    def ev(z,beta):
        a=np.exp((1-t)*z[idx]+t*z[idx+1]);E=[];V=[]
        for j,l in enumerate(ls):
            G=Q.G[l];U=Q.U[l];K=.5*(G*(a*Q.w))@G.T+(U*(Q.w*(l*(l+1)*a/(2*r**2)+al**2*c_*c_/(2*a))))@U.T;ee,u=np.linalg.eigh(C2[j]-K);E.append(ee);V.append(u)
        em=min(x[0] for x in E);Z=0;gr=np.zeros(len(r))
        for j,l in enumerate(ls):
            ww=np.exp(-beta*(E[j]-em));k=ww>1e-10;Z+=ww.sum();uu=V[j][:,k].T@Q.U[l];gp=V[j][:,k].T@Q.G[l];gr+=ww[k]@(.5*gp**2+l*(l+1)/(2*r**2)*uu**2-al**2*c_*c_*uu**2/(2*a**2))
        gr=-gr*Q.w/Z*a;return -(em-np.log(Z)/beta),-(np.bincount(idx,gr*(1-t),nn)+np.bincount(idx,gr*t,nn)),em,[round(x[0],3) for x in E]
    z=np.log(np.where(kk6<ra,2e-4,np.clip(c_*kk6/(1.5),.02,.9))) if z0 is None else z0
    for bb in betas: z=minimize(lambda q:ev(q,bb)[:2],z,jac=True,method='L-BFGS-B',bounds=[(-12.,.0)]*nn,options=dict(maxiter=it)).x
    o=ev(z,betas[-1]);return o[2],o[3],z
if __name__=='__main__':
    for y in (1.15,1.6,2.2,3.,4.2,6.,8.5,12.,18.):
        best=(-9,)
        for fa,fb in ((.1,.35),(.2,.6),(.35,.8)):
            for Fa,Fb in ((1.3,2.2),(2.,4.),(3.,8.)):
                o=locK(y,fa*y,fb*y,Fa*y,Fb*y);best=max(best,(o[0],(fa,fb,Fa,Fb),o[1],np.exp(o[2]).round(3).tolist()),key=lambda q:q[0])
        print('y',y,'local t %.4f'%best[0],best[1],best[2],best[3],flush=True)
