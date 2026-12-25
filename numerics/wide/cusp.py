"""does the dual loss converge when the residual is measured with more angular momenta than the trial functions have?"""
from final1 import *
v=pickle.load(open('frs_F_s1.pkl','rb'))['bv'][:14]
for lm,nb in ((3,(6,6,5,4)),(4,(6,6,5,4)),(5,(6,6,5,4)),(6,(6,6,5,4))):
    t=time.time();f=FIN(lm,nb,(.3,20),(.2,30,6));o=f.ev(v,.02,.015,.03,True,False);print('R lmax',lm,'B',f.F.nB,'R',[b.shape[1] for b in f.A.bas],'score %.4f'%o[0],o[1]['sec'],'cost',o[1]['cost'],round(time.time()-t),flush=True)
