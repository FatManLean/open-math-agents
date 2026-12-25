from feloc import *
st=pickle.load(open('tl_6_keep.pkl','rb'));v,T=st['v'],st['T'];kq.LMX[0]=6;s,d=mk(v,.0);f=FE(s);kn=s.ys
for y in (.1,.2,.35,.55,.8,1.15,1.6,2.2,2.8,3.4):
    f.build(y);tv=T@np.array([np.interp(y,kn,np.eye(len(kn))[i]) for i in range(len(kn))]);L=LOC(f,y);L.tau=np.interp(f.r,kn,tv);o=L.run(80);print('y %.2f'%y,'radial bound with tau: %.4f'%o[0],o[1],'exact %.4f'%f.low(y,L.tau,8),flush=True)
