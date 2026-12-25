from sc import *
st=pickle.load(open('tl_6_keep.pkl','rb'));v,T=st['v'],st['T'];t0=time.time();s,f=mkfe(v);S=SC(s.k,f);R=pickle.load(open('rnt.pkl','rb'));X=IP(s).unp(R['x'])
print('knots',s.kn.round(2))
h=np.where(s.kn<11,1.,np.clip((22-s.kn)/11,0,1));T1=T*np.outer(h,h)
for th in (0.,.3,.6,1.):
    tau=(1-th)*T1+th*X;r=S.cost(tau,None,0.,.002,exact=True);print('blend',th,r[0],r[1].get('T',''),r[1].get('q',''),r[1].get('low',''),'%.0fs'%(time.time()-t0),flush=True)
