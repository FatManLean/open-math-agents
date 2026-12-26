from gwo import *
def loadq(name):
    q=pickle.load(open(name,'rb'));setup(q['v']);xo=q['xi'];xi=np.zeros(WW.ng);xi[:WW.nx]=np.linalg.lstsq(WW.E,q['et']-WW.et0,rcond=None)[0];xi[WW.nx]=xo[-2*NPHI-2];xi[WW.nx+1]=xo[-2*NPHI-1];xi[WW.nx+2:]=xo[-2*NPHI:];absorb(xi,np.zeros(WW.ng));return q
if __name__=='__main__':
    q=loadq('gwo_a.pkl')
    for i in (6,10,14,18,22,25): print(YS[i],sl.eigh(jf.mat(jf.PS[i],q['x'],q['Z'][i],0.)[0] if hasattr(jf,'mat') else mat(jf.PS[i],q['x'],q['Z'][i],0.)[0],eigvals_only=True,subset_by_index=[0,0])[0],flush=True)
