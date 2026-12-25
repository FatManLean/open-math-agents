import richfe,sys
from sc2 import *
from rich2 import RJ
T2,o=pickle.load(open('sc2_4.5.pkl','rb'));f=S.f
KG0,REL0=richfe.KG.copy(),richfe.REL2.copy()
def refine(a): a=np.asarray(a);return np.sort(np.r_[a,np.sqrt(a[1:]*a[:-1])])
for y in map(float,sys.argv[1].split(',')):
    tau_=T2@np.array([np.interp(y,S.kn,np.eye(S.n)[i]) for i in range(S.n)]);out=[]
    for nr in (0,1):
        richfe.KG=refine(KG0) if nr else KG0;richfe.REL2=refine(REL0) if nr else REL0
        b=YB(f,y,lm=3,n=4 if nr else 5);tv=np.interp(b.Q.r,S.kn,tau_);t0=time.time();q=RJ(b,0,2);t,z,q=solve_y(b,0,tv,qq=q,mus=(1e-3,1e-4,1e-5,1e-6),eps=(.02,.005,.001,.0003));out.append(round(float(t),4))
        W,L=q.W(z,.0003,False);kk=np.unique(q.k)
        if nr: i=[int(np.argmin(np.abs(b.Q.r-k))) for k in kk];print('  r',kk.round(2)[4:]);print('  ar',L[0][i].round(2)[4:]);print('  as',L[1][i].round(2)[4:]);print('  W ',W[i].round(3)[4:]);print('  al',L[2][i].round(2)[4:]);print('  U+tau-W',(f.U(b.Q.r)+tv-W)[i].round(3)[4:])
    f.build(y);print('y %.2f'%y,'coarse/fine',out,'exact %.4f'%f.low(y,np.interp(f.r,S.kn,tau_),8),'%.0fs'%(time.time()-t0),flush=True)
