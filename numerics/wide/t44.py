import os,sys,pickle,numpy as np
os.environ.setdefault('SM','1')
import rx
from rx import *
D=pickle.load(open('datl.pkl','rb'));T=CT(D)
from fyl import LYF,YS
def CR2(l,k,a):
    # crude: gap 2 for 2p (all l>=2), gap 6 for s ; written so that sum over k of CR*(2k+1)/(k(k+1)) gives the coefficient
    base=(1/6. if a==0 else (1.5 if MODE==2 else ((.75 if MODE==3 else .9) if l==2 else .5)))
    ks=[q for q in range(abs(l-a),l+a+1,2)]
    return base/len(ks)*k*(k+1)/(2*k+1)
MODE=int(sys.argv[2]) if len(sys.argv)>2 else 2
o=rx.CR
for i in [int(a) for a in sys.argv[1].split(',')]:
    y=YS[i];r=[]
    for f in (o,CR2):
        rx.CR=f;r.append(tmax(T,y,LYF(y),0,D['FLD'].get(y)))
    print('y %.3f  exact-l coefficients %.4f  crude %.4f'%(y,*r),flush=True)
