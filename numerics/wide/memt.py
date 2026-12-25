import resource,fy;from fy import *
q=pickle.load(open('gwo_a.pkl','rb'));R=lambda:resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6
print('import',R());mkworld(q['v']);print('world',R(),[ (s.n,len(s.r)) for s in jf.PS][::5]);xg=np.r_[q['x'],np.zeros(WW.ng)];lamb=np.ones(len(jg.WS))/len(jg.WS)
for i in (3,18,20,26):
    t0=time.time();o=ev((i,xg,q['om'],lamb,1e-5,-.4,True));print(YS[i],o is None,R(),'%.1fs'%(time.time()-t0))
