import pickle,numpy as np,rx,cz,inspect
from rx import *
rx.CRU=2;rx.SPH=1;D=pickle.load(open('datl.pkl','rb'));T=CT(D);y=5.3;par=D['FLD'].get(y)
s=inspect.getsource(rx.ric);i=s.index("    st=[];Bp=[]");s=s[:i]+"    return rf,ML,gap,el,bl,res,aa,al,dal\n";s=s.replace('def ric','def ml');exec(s,rx.__dict__)
rf,ML,gap,el,bl,res,aa,al,dal=rx.ml(T,y,13,0,0.,par,nst=300)
M,A,K,B,dims,G=cz.build(T,y,13,0,rf,par)
d=np.abs(M[:,:14,:14]-ML).max((1,2));o=np.argsort(rf);print([(round(float(rf[i]),3),float('%.1e'%d[i]),float('%.1e'%(G[i]-gap[i]))) for i in o[::40]]);i=d.argmax();print(rf[i],np.unravel_index(np.abs(M[i,:14,:14]-ML[i]).argmax(),(14,14)),M[i,:3,:3],ML[i][:3,:3],aa[i],al[i],dal[i])
