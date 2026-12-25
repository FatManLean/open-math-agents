from kq2 import *
s=KM2(sys.argv[1]);s.t0=float(sys.argv[2]);ys=s.ys;rh=1.5*np.exp(-ys);T=rh[None,:]-rh[:,None];t=time.time()
T1,b=optimise(s,T,int(sys.argv[3]),s.t0,.002);np.set_printoptions(linewidth=200,suppress=True);print('general tau: val %.4f'%b[0],b[2],round(time.time()-t));print(T1.round(2));pickle.dump(dict(T=T1,ys=ys,val=b[0]),open('kq2_T.pkl','wb'))
