"""INDEPENDENT value of the certificate: sources from their 3D definition, cost by the Riccati integrator.
S_y(x,sigma;tau) = 1/2 sum_a [ (1-Om(y,r)) p_a(x) conj h_a(y) + (1+Om(r,y)) h_a(x) conj p_a(y) ],  h_a = Q (F - V_eta - J_v + K_v) p_a , a in an orthonormal basis of P minus v"""
import rx;from rx import *;from fyl import *
from scipy.special import sph_harm_y
from multiprocessing import Pool
def sphq(nz=12,nf=24):
    z,w=leggauss(nz);f=2*np.pi*np.arange(nf)/nf;Z,F=np.meshgrid(z,f,indexing='ij');s=np.sqrt(1-Z**2);return np.array([s*np.cos(F),s*np.sin(F),Z]).reshape(3,-1),(np.repeat(w,nf)*2*np.pi/nf)
OM,OW=sphq()
def rY(l,n):
    """real orthonormal harmonics Y_lm(n), m=-l..l, n: 3 x N"""
    th=np.arccos(np.clip(n[2],-1,1));ph=np.arctan2(n[1],n[0]);o=[]
    for m in range(-l,l+1):
        if m==0: o.append(sph_harm_y(l,0,th,ph).real)
        elif m>0: o.append(np.sqrt(2)*(-1)**m*sph_harm_y(l,m,th,ph).real)
        else: o.append(np.sqrt(2)*(-1)**m*sph_harm_y(l,-m,th,ph).imag)
    return np.array(o)
YY=[rY(l,OM) for l in range(5)]           # harmonics on the angular grid
class SRC:
    """functions f(x,sigma) stored as reduced radial coefficients c[l][m] on RG : f = sum c_lm(r)/r Y_lm"""
    def __init__(s,T,v):
        s.T=T;P=T.P;D=T.D;v=np.asarray(v,complex);v=v/np.linalg.norm(v);s.v=v      # v[i,sigma], i=x,y,z
        q=lambda a,b:(a*b*WG).sum();ax=np.array([1,2,0]);                          # real l=1 harmonics order m=-1(y),0(z),1(x)
        s.nl=4;Nf=len(RG);zero=lambda:[np.zeros((2*l+1,2,Nf),complex) for l in range(4)]
        idx={0:2,1:0,2:1}                                                          # x->m=1 (index 2), y->m=-1 (index 0), z->0 (index 1)
        # orbitals (i,spin): i=0:1s 1:2s 2,3,4: x,y,z
        orbs=[(i,sp) for i in range(5) for sp in (0,1)];s.orbs=orbs
        def orb(i,sp):
            f=zero()
            if i<2: f[0][0,sp]=P[i]
            else: f[1][idx[i-2],sp]=P[2]
            return f
        s.p={o:orb(*o) for o in orbs}
        vf=zero()
        for i in range(3):
            for sp in (0,1): vf[1][idx[i],sp]=v[i,sp]*P[2]
        ang=lambda f:sum(np.einsum('mso,mg->sog',f[l],YY[l]) for l in range(4))      # values on sphere grid (times r)
        def pro(g):                                                                 # back to coefficients
            return [np.einsum('sog,mg,g->mso',g,YY[l],OW) for l in range(4)]
        def pot(gg):                                                                # potential of a scalar density g(r,omega) (reduced: r^2 rho) ; l<=2 ; gg [o,g]
            V=0
            for l in range(3):
                c=np.einsum('og,mg,g->mo',gg,YY[l],OW);V=V+np.einsum('mo,mg->og',np.array([4*np.pi/(2*l+1)*(Y(l,x.real)+1j*Y(l,x.imag)) for x in c]),YY[l])
            return V
        va=ang(vf);Jv=pot((np.abs(va)**2).sum(0))
        loc=-9./RG+T.J-T.Ve;dd=[]
        c1,c2,cp=sto.coeffs();S=[[(a,n,z) for a,(n,z) in zip(c,B)] for c,B in ((c1,sto.SB),(c2,sto.SB),(cp,sto.PB))];F=[sto_(t) for t in S];al=q(F[0][0](RG),F[1][0](RG))/q(F[0][0](RG),F[0][0](RG));n1=np.sqrt(q(F[0][0](RG),F[0][0](RG)));n2=np.sqrt(q(F[1][0](RG)-al*F[0][0](RG),F[1][0](RG)-al*F[0][0](RG)));n3=np.sqrt(q(F[2][0](RG),F[2][0](RG)));dd=[F[0][2](RG)/n1,(F[1][2](RG)-al*F[0][2](RG))/n2,F[2][2](RG)/n3]
        def Kf(l,f): return sum((2*a+1)*C3f(l,k,a)*pa*Y(k,pa*f) for a,pa in ((0,P[0]),(0,P[1]),(1,P[2])) for k in range(abs(l-a),l+a+1,2))
        FP=[-.5*dd[i]+(loc+(1/RG**2 if i==2 else 0))*P[i]-Kf(1 if i==2 else 0,P[i]) for i in range(3)]
        def Qp(f):
            f=[x.copy() for x in f]
            for sp in (0,1):
                for a in (0,1): f[0][0,sp]-=P[a]*q(P[a],f[0][0,sp])
                for m in range(3): f[1][m,sp]-=P[2]*q(P[2],f[1][m,sp])
            return f
        s.h={}
        for o in orbs:
            i,sp=o;g=-Jv[None]*ang(s.p[o])
            g=g+va*pot((np.conj(va[sp])*ang(s.p[o])[sp]))[None]                      # K_v p
            f=pro(g)
            if i<2: f[0][0,sp]+=FP[i]
            else: f[1][idx[i-2],sp]+=FP[2]
            s.h[o]=Qp(f)
        # basis of P minus v
        V=np.zeros((10,),complex)
        for n,(i,sp) in enumerate(orbs):
            if i>=2: V[n]=v[i-2,sp]
        s.G=np.eye(10)-np.outer(V,V.conj())                                          # projector: sum_a p_a (x) conj h_a = sum G_nm p_n conj h_m ... (linear in both)
        s.Pc=[np.array([s.p[o][l] for o in orbs]) for l in range(4)];s.Hc=[np.array([s.h[o][l] for o in orbs]) for l in range(4)]
    def sources(s,y,dirs):
        """callback for ric: list of (channel x r) source arrays for sector m, for all directions, tau, sigma, components; also weights"""
        D=s.T.D;z=D['z'];Om=D['Om'];ey=np.exp(-z*y)
        ip=lambda A:np.array([itp(a.real)(np.array([y]))[0]+1j*itp(a.imag)(np.array([y]))[0] for a in A.reshape(-1,A.shape[-1])]).reshape(A.shape[:-1])
        Py=[ip(c)/y for c in s.Pc];Hy=[ip(c)/y for c in s.Hc]                          # [l] [orb,m,spin]
        def f(m):
            def g(rf,ls):
                E=np.exp(-np.outer(rf,z));w1=1-(ey@Om@E.T);w2=1+(E@Om@ey);out=[];s.w=[]
                Pr=[np.array([itp(x.real)(np.minimum(rf,59.9))+1j*itp(x.imag)(np.minimum(rf,59.9)) for x in c.reshape(-1,c.shape[-1])]).reshape(c.shape[:-1]+(len(rf),)) for c in s.Pc];Hr=[np.array([itp(x.real)(np.minimum(rf,59.9))+1j*itp(x.imag)(np.minimum(rf,59.9)) for x in c.reshape(-1,c.shape[-1])]).reshape(c.shape[:-1]+(len(rf),)) for c in s.Hc]
                for d,wd in dirs:
                    d=np.asarray(d);a=np.array([1.,0,0]) if abs(d[0])<.8 else np.array([0,1.,0]);e1=np.cross(a,d);e1/=np.linalg.norm(e1);e2=np.cross(d,e1);R=np.array([e1,e2,d])          # rows: new axes
                    yl=[rY(l,d[:,None])[:,0] for l in range(4)];py=sum(np.einsum('nms,m->ns',Py[l],yl[l]) for l in range(4));hy=sum(np.einsum('nms,m->ns',Hy[l],yl[l]) for l in range(4))
                    Rot=[np.einsum('ag,bg,g->ab',rY(l,R@OM),YY[l],OW) for l in range(4)]  # coefficient in the frame of y
                    for tau in (0,1):
                        # sum_a p_a(x) conj h_a(y) = sum_{nm} G_nm p_n(x) conj(h_m(y)) , h_a(x) conj p_a(y) = sum G_nm h_n(x) conj p_m(y)
                        c1=s.G@np.conj(hy[:,tau]);c2=s.G@np.conj(py[:,tau])
                        for sg in (0,1):
                            S=[Rot[l]@(.5*(np.einsum('n,nmo->mo',c1,Pr[l][:,:,sg])*w1+np.einsum('n,nmo->mo',c2,Hr[l][:,:,sg])*w2)) for l in range(4)]
                            for mm in ((0,) if m==0 else (m,-m)):
                                arr=np.array([S[l][l+mm] if (l<4 and l>=abs(mm)) else np.zeros(len(rf),complex) for l in ls])
                                for part in (arr.real,arr.imag):
                                    if np.abs(part).max()>1e-13: out.append(part);s.w.append(wd)
                return out
            return g
        return f
def ecost(a):
    dat,v,i,dirs,shift=a;D=pickle.load(open(dat,'rb'));T=CT(D);S=SRC(T,v);y=YS[i];src=S.sources(y,dirs);tot=0;ok=True;pm=[]
    for m in (0,1,2):
        r_=ric(T,y,LYF(y),m,shift,D["FLD"].get(y),src=src(m),nst=2400,R=45. if y>14 else None)
        if not r_[0]: ok=False;pm.append(None);continue
        c=float(np.array(S.w)@r_[1]) if len(S.w) else 0.;pm.append(c);tot+=c
    return y,ok,tot*y*y,pm
if __name__=='__main__':
    dat=sys.argv[1];sh=float(sys.argv[2]) if len(sys.argv)>2 else .002
    z,w=leggauss(8);dirs=[((np.sqrt(1-a*a),0.,a),2*np.pi*b) for a,b in zip(z,w)];v=np.zeros((3,2));v[2,0]=1
    for i in [int(q) for q in sys.argv[3].split(',')]: print(ecost((dat,v,i,dirs,sh)),flush=True)
