from locLP import *
name=sys.argv[1];lm=int(sys.argv[2]);an=bool(int(sys.argv[3]));src=sys.argv[4]
v=pickle.load(open(src,'rb'))['bv'];F,C=setup(name,lm,(.12,60,9) if name=='F' else (.1,80,9),v)
kn=np.r_[0,.03,.08,.15,.25,.4,.6,.85,1.2,1.7,2.4,3.5,5.,8.,40.]
for y in (.05,.2,.4,.6,.9,1.3,1.8,2.5,3.5,5.,8.):
    P=LP(F,C,np.array([y]),kn,an);best=(-9,)
    for c,m in ((.4,.85),(.2,.7),(.8,1.)):
        a=np.clip(c*kn,.004,m);b=1/(8*np.maximum(a,.01))/(1+.05/np.maximum(kn,.02));r,up,i=P.solve(np.r_[a,a,b],it=400)
        if r[0]>best[0]: best=r
    print(name,'y',y,'t* %.4f'%best[0],best[2].round(3).tolist(),flush=True)
