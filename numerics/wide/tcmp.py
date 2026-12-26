import sys;name=sys.argv[1];dat=sys.argv[2];idx=[int(a) for a in sys.argv[3].split(',')];sys.argv=['x',name];from tm import *
import rx;D=pickle.load(open(dat,'rb'));T_=rx.CT(D)
for i in idx:
    y=YS[i];print('y %.3f'%y,'FE m0 %.5f m1 %.5f'%(tmax(i,x)[0],tmax(i,x,1)[0]),'Riccati',[round(rx.tmax(T_,y,jf.PS[i].L,m,D['FLD'].get(y),lo=-.02,hi=.06,it=10),5) for m in (0,1,2)],flush=True)
