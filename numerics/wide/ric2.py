"""Riccati certificate with L exact channels, crude tail, no field; coefficient functions evaluated directly"""
import sys
_ar=sys.argv[1:];sys.argv=['x',_ar[0],'0'];from ric import *
class RC:
    def __init__(s,i):
        s.i=i;S_=jf.PS[i];s.S=S_;s.y=S_.y;U=S_.U;s.j=np.argmax(np.abs(U),0);s.qv=U[s.j,np.arange(len(S_.r))];s.fn=Fn(S_.r,int(os.environ.get('NN','6')))
    def run(s,L,nst=2500,r0=2e-3,EXL=1,theta=None,tail=True,shift=0.,M_=0):
        S_=s.S;b=S_.b;U=S_.U;n=S_.n;w=S_.w;y=s.y;Rm=min(S_.r[-1],45.);WZ=np.interp(np.log(S_.r),np.log(KW_),jf.cf.f.wz);tg=np.linspace(np.log(Rm),np.log(r0),nst+1);rf=np.exp(np.r_[tg,(tg[1:]+tg[:-1])/2]);fn=s.fn.setup(np.minimum(rf,S_.r[-1]));val=lambda c:fn((c[s.j]*s.qv)[None])[0];UR=fn((S_.UR*S_.r)[None])[0]/rf;WF=np.interp(np.log(rf),np.log(KW_),jf.cf.f.wz);tau=np.interp(rf,kn,unp(x)@S_.hy)
        ls=list(range(M_,L+1));nc=len(ls);fin={}
        for l in (0,1):
            if l not in ls: continue
            Hl=.5*(S_.G*w)@S_.G.T+(U*((S_.UR+l*(l+1)/(2*S_.r**2))*w))@U.T
            Hl=Hl+(U*(WZ*w))@U.T-jf.kpfe(b,l)
            D=b.Cl[l]-Hl;P=np.array([U@(w*np.interp(S_.r,jf.cf.rg,p_)) for p_ in jf.cf.pf[l]]);P=np.linalg.qr(P.T)[0];G=D@P-.5*P@(P.T@D@P);fin[l]=(P.T,G.T)
        st=[]
        for l in fin:
            for c in fin[l][0]: st.append((ls.index(l),val(c)))
            for c in fin[l][1]: st.append((ls.index(l),val(c)))
        from sympy.physics.wigner import wigner_3j as w3
        ex=[]
        for l in ls:
            if l>EXL: continue
            for a in (0,1):
                for c in jf.cf.pf[a]:
                    pf_=np.interp(rf,jf.cf.rg,c)
                    for kq_ in range(abs(l-a),l+a+1,2): ex.append((ls.index(l),kq_,float(w3(l,kq_,a,0,0,0)**2)*(2*a+1),pf_))
        ns,ne=len(st),len(ex);Nn=nc+ns+ne;B=np.zeros((Nn,Nn));o=nc
        for l in fin:
            m=len(fin[l][0])
            for c in range(m): B[o+c,o+m+c]=B[o+m+c,o+c]=1.
            o+=2*m
        lo=np.minimum(rf,y);hi=np.maximum(rf,y);qq=lo/hi;Kx=2*L+2;wk=[lo**k/hi**(k+1) for k in range(Kx)];ML=np.zeros((len(rf),nc,nc));gapm=9.;Es=0
        if tail:
            A=(L+1)*(L+2)/(2*rf**2);a2=np.minimum(1/np.sqrt(8*A),.97);gap=(1-a2)*A+UR+tau-1/(8*a2)-shift;gapm=gap.min()
            full=.5*np.log((1+qq)/np.maximum(1-qq,1e-14))/np.maximum(qq,1e-12)      # sum q^{2k}/(2k+1)
            th=np.array([1.,1.,.7,.5,.35,.25,.18,.13,.1,.08,.06,.05,.04])[:nc] if theta is None else theta;th=th/th.sum()
        for q_,l in enumerate(ls):
            ML[:,q_,q_]=UR+tau+l*(l+1)/(2*rf**2)+(WF if l<=EXL else 0)-shift
            for q2,l2 in enumerate(ls): ML[:,q_,q2]-=.5*sum(ckc(l,k,l2,M_)*wk[k] for k in range(abs(l-l2),l+l2+1,2))
            if tail:
                part=full-sum(qq**(2*k)/(2*k+1) for k in range(0,L-l+1));e2=.25*(2*l+1)*np.maximum(part,0)/hi**2;ML[:,q_,q_]-=e2/th[q_]/np.maximum(gap,1e-4)
        keys=[(key,wt,c+J@om) for key,M,wt,c,J in jg.SRC[s.i] if M==M_] if M_==0 else [];nc0=S_.nc;Sg=np.array([[val(c[l*n:(l+1)*n]) if l<nc0 else 0*rf for l in ls] for _,_,c in keys]) if keys else np.zeros((0,nc,len(rf)));nS=len(keys)
        qx=np.array([q_ for _,q_ in st]) if ns else np.zeros((0,len(rf)));ch=np.array([l for l,_ in st],int);qe=np.array([p_ for *_,p_ in ex]) if ne else np.zeros((0,len(rf)));che=np.array([l for l,*_ in ex],int);ke=np.array([k_ for _,k_,_,_ in ex],float);ce=np.array([c for _,_,c,_ in ex],float);AI=np.arange(nc);es=np.arange(ns);ee=np.arange(ne)
        def rhs(Sig,sg,g):
            r=rf[g];M=np.zeros((Nn,Nn));M[:nc,:nc]=ML[g];A=np.zeros((Nn,Nn));A[AI,AI]=1/r
            if ne: v_=ce*qe[:,g]/r;M[che,nc+ns+ee]-=v_;M[nc+ns+ee,che]-=v_;A[nc+ns+ee,che]=qe[:,g];A[nc+ns+ee,nc+ns+ee]=-ke/r
            if ns: A[nc+es,ch]=qx[:,g]
            SA=Sig@A;Sw=Sig[:,:nc];dS=-(M+SA+SA.T-2*Sw@Sw.T);sw=sg[:,:nc];src=np.zeros((nS,Nn));src[:,:nc]=Sg[:,:,g];return dS,-(src+sg@A-2*sw@Sw.T),2*(sw**2).sum(1)
        Sig=B.copy();sg=np.zeros((nS,Nn));e=np.zeros(nS);h=(tg[1]-tg[0]);ok=True
        for t in range(nst):
            g0,gm,g1=t,nst+1+t,t+1;r1,rm_,r2=rf[g0],rf[gm],rf[g1];k1=[r1*u for u in rhs(Sig,sg,g0)];k2=[rm_*u for u in rhs(Sig+h/2*k1[0],sg+h/2*k1[1],gm)];k3=[rm_*u for u in rhs(Sig+h/2*k2[0],sg+h/2*k2[1],gm)];k4=[r2*u for u in rhs(Sig+h*k3[0],sg+h*k3[1],g1)]
            Sig=Sig+h/6*(k1[0]+2*k2[0]+2*k3[0]+k4[0]);sg=sg+h/6*(k1[1]+2*k2[1]+2*k3[1]+k4[1]);e=e+h/6*(k1[2]+2*k2[2]+2*k3[2]+k4[2])
            if not np.isfinite(Sig).all() or np.abs(Sig[:nc,:nc]).max()*r2>1e4: ok=False;break
        return ok,rf[t+1],Nn,{k_:wt*(-e_) for (k_,wt,_),e_ in zip(keys,e)},gapm
    def tmax(s,L,**k):
        lo,hi=-.05,.08
        if not s.run(L,shift=lo,**k)[0]: return -9
        for _ in range(9):
            m=(lo+hi)/2
            if s.run(L,shift=m,**k)[0]: lo=m
            else: hi=m
        return lo
if __name__=='__main__':
    for i in [int(a) for a in _ar[1].split(',')]:
        C=RC(i);t0=time.time();print('y %.3f'%C.y,'t_max: ',{(L,EX,tl):(round(C.tmax(L,EXL=EX,tail=tl,nst=700),4)) for L,EX,tl in ((8,1,False),(8,1,True),(6,1,True),(8,2,True))},'gap %.3f'%C.run(8,nst=300)[4],'%.0fs'%(time.time()-t0),flush=True)
