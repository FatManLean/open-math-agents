"""C with exchange on Q replaced by the local Schur-test majorant  W_x = sum_p occ * |p| phi[|p| g_p]/g_p"""
from final1 import *
def Wx(A,ts,lam=.6):
    """Schur test: K_p <= |p| phi[|p| G]/G with G = |p|^th ; for 2p the angular factor |t| <= (lam+t^2/lam)/2 gives multipoles k=0,2"""
    r=A.r;w=A.sw**2;lo=np.minimum.outer(r,r);hi=np.maximum.outer(r,r);k0=1/hi;k2=lo**2/hi**3;out=np.zeros(len(r))
    for u,th,pp in ((A.S[:,0],ts[0],0),(A.S[:,1],ts[1],0),(A.Pp[:,0],ts[2],1)):
        R=np.maximum(np.abs(u/A.sw)/r,1e-12);G=R**th*1.;q=R*G*r**2*w
        # int |t| /s dw'/4pi <= (lam + (1/3)/lam)/2 * k0-part + (2/3)/(lam)/2 * P2 part:  <t^2>_k0 = 1/3, t^2 = 1/3 + 2/3 P2 ; int P2(t)/s dw/4pi = k2/5
        ph=(((lam+1/(3*lam))/2)*k0+(2/3/lam/2)*k2/5)@q if pp else k0@q
        out+=(3. if pp else 1.)*R/G*ph
    return out
class LOC(FIN):
    def __init__(s,*a,**k):
        super().__init__(*a,**k);A=s.A;s.KP=[]
        for l in range(s.lm+1):
            K=np.zeros((A.N,A.N))
            for j in range(s.no[0]): K+=np.outer(A.S[:,j],A.S[:,j])*A.G[l]/(2*l+1)
            for j in range(s.no[1]):
                for kk in range(abs(l-1),l+2,2): K+=3*np.outer(A.Pp[:,j],A.Pp[:,j])*A.G[kk]*c3(l,kk,1)
            s.KP.append(A.bas[l].T@K@A.bas[l])
    def setW(s,W): s.W=W;s.dC=[(s.A.bas[l]*W[:,None]).T@s.A.bas[l]-s.KP[l] for l in range(s.lm+1)]
if __name__=='__main__':
    f=LOC(4,(8,8,7,6,5),(.25,40));A=f.A;r=A.r
    # check Schur majorant for some weights
    S=f.S;S.prep(getx('F',pickle.load(open('e0_F_v0.pkl','rb'))['bv']));C=[c.copy() for c in S.Cm]
    for lam in (.45,.6):
        for ts in ((0,0,0),(.3,.3,.3),(.6,.3,.3),(.5,.1,.1),(.5,.1,.3),(1,.5,.5),(1,0,0),(1,-.2,-.2)):
            W=Wx(A,ts,lam);f.setW(W);mn=min(np.linalg.eigvalsh(d)[0] for d in f.dC);print(lam,ts,'W-K min %.4f'%mn,'C low',[round(float(np.linalg.eigvalsh((C[l]-f.dC[l])[f.no[l]:,f.no[l]:])[0]),4) for l in range(5)],'exact C',[round(float(np.linalg.eigvalsh(C[l][f.no[l]:,f.no[l]:])[0]),4) for l in range(3)],'W(.1,.5,1,2,3)',np.interp([.1,.5,1,2,3],r,W).round(3),flush=True)
