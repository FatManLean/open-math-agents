"""t_max per distance for a saved phase-1 / solution file"""
import sys;src=sys.argv[1];from fy import *
q=pickle.load(open(src,'rb'));mkworld(q['v']);xi_=np.zeros(WW.ng);xi_[:len(q['xi'])]=q['xi'];absorbF(xi_,np.zeros(WW.ng));x=q['x']
def tmax(i,x,m=0):
    s=jf.PS[i];tv=x@s.D4;lo,hi=-.3,.2
    for _ in range(12):
        t=(lo+hi)/2;M,g=s.T(m,tv,t);ok=M is not None
        if ok:
            try: np.linalg.cholesky(M)
            except np.linalg.LinAlgError: ok=False
        lo,hi=(t,hi) if ok else (lo,t)
    g=s.g0+s.extra+tv;j=np.argmin(g);return lo,g[j],s.r[j]
if __name__=='__main__':
    for i in ([int(a) for a in os.environ["IL"].split(",")] if "IL" in os.environ else range(int(os.environ.get("I0","0")),len(YS))): a=tmax(i,x);print('y %.3f L %d t_max %+.4f  gap min %+.4f at r %.2f'%(YS[i],jf.PS[i].L,*a),'m1 %+.4f'%tmax(i,x,1)[0],flush=True)
