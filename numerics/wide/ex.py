"""EXPLICIT operator: C = h + J_P - K_P - U - V_eta + mu + sum_i(|p_i><g_i|+h.c.) + sum b_ij |p_i><p_j|   (l=0: 1s,2s ; l=1: 2p, g=U p) ; all functions of r
data: P (sto.py), eta (Slater densities W.ez), mu, g_1s,g_2s (combination of r^m e^{-zr}), b, tau, Omega (exponentials)"""
import os,sys;os.environ['SM']='1'
from fx0 import *
import sto
Z9=9.
class EX: pass
def local(et,ez):
    """returns functions on RG: s1,s2,p, J, U, Veta"""
    E=EX();E.s1,E.s2,E.p=sto.orb(RG);E.J=2*Y(0,E.s1**2)+2*Y(0,E.s2**2)+6*Y(0,E.p**2);E.U=Y(0,E.p**2)+.4*Y(2,E.p**2);d=[]
    for n,z in ez: f=RG**n*np.exp(-2*z*RG);d.append(f/(f*WG).sum())
    E.dens=np.array(d);E.Ve=Y(0,np.array(et)@E.dens);return E
def fromsol(name):
    """collect the explicit data from a solution file of fyo.py"""
    a_=sys.argv;sys.argv=['x'];import fy;from fy import WW,mkworld,absorbF,jf,NT;sys.argv=a_
    q=pickle.load(open(name,'rb'));mkworld(q['v']);W=WW;W.et=np.zeros(W.ne);absorbF(q['xi'].copy(),np.zeros(W.ng));ezl=[(2,z) for z in W.ez]+[(4,z) for z in (1.,2.,4.)];E=local(W.et0,ezl)
    s=jf.PS[17];r,w,U,G=s.r,s.w,s.U,s.G;ip_=lambda f:U@(w*itp(f)(np.minimum(r,59.9)));loc=lambda f:(U*(itp(f)(np.minimum(r,59.9))*w))@U.T
    # check of the local part: UK + 9/r etc in channel l=3 without exchange
    f=(-Z9/RG+E.J-E.U-E.Ve);k=(r>.02)&(r<50);dif=(s.UK+s.extra)-itp(f)(np.minimum(r,59.9));print('local part: mu =',dif[k].min(),dif[k].max());mu=float(np.median(dif[k]));E.mu=mu
    Kp={l:(U*(np.interp(np.log(r),np.log(fy.KW_),jf.cf.f.wz)*w))@U.T for l in (0,1)}
    P=[ip_(E.s1),ip_(E.s2)];pp=ip_(E.p);out={}
    for l,Pl in ((0,P),(1,[pp])):
        H=.5*(G*w)@G.T+(U*((l*(l+1)/(2*r*r))*w))@U.T+loc(f)+mu*np.eye(len(U))-jf.kpfe(s.b,l);D=s.b.Cl[l]-H;Pm=np.array(Pl).T;B=Pm.T@D@Pm;g=D@Pm-Pm@B;out[l]=(g,B,D,Pm,H);R=D-Pm@g.T-g@Pm.T-Pm@B@Pm.T;print('l',l,'finite rank rest',np.abs(R).max(),'b',B.round(5).tolist())
    E.g=out;E.r,E.w,E.UU,E.GG=r,w,U,G
    # g_2p against U p
    gp=ip_(E.U*E.p);gp=gp-pp*(pp@gp);print('g2p - U p on Q',np.linalg.norm(out[1][0][:,0]-gp),np.linalg.norm(gp),'b2p+<U>',out[1][1][0,0]+2*(E.U*E.p**2*WG).sum());E.q=q;return E
if __name__=='__main__':
    E=fromsol(sys.argv[1]);r,w,U,G=E.r,E.w,E.UU,E.GG;g,B,D,Pm,H=E.g[0];K=.5*(G*w)@G.T+(U*w)@U.T;R=np.linalg.cholesky(np.linalg.inv(K)).T
    cand=[(m,z) for m in (0,1,2,3) for z in (.5,.75,1,1.5,2.25,3.5,5,8,9.5,11.5,13.5,17.5)];Q=np.eye(len(U))-Pm@Pm.T;F=np.array([R@(Q@(U@(w*r**m*np.exp(-z*r)))) for m,z in cand]).T;nf=np.linalg.norm(F,axis=0);F/=nf;T=R@g;print('norm of g',np.linalg.norm(T,axis=0));sel=[]
    for k_ in range(18):
        best=(9,None)
        for j in range(len(cand)):
            if j in sel: continue
            A=F[:,sel+[j]];e=T-A@np.linalg.lstsq(A,T,rcond=1e-11)[0];v=np.linalg.norm(e)
            if v<best[0]: best=(v,j)
        sel.append(best[1]);A=F[:,sel];c=np.linalg.lstsq(A,T,rcond=1e-11)[0];print(k_+1,cand[best[1]],'res',np.linalg.norm(T-A@c,axis=0).round(5))
