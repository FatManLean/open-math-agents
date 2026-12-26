import cost;from cost import *
D=pickle.load(open('dath.pkl','rb'));T=CT(D);z,w=leggauss(4);dirs=[((np.sqrt(1-a*a),0.,a),2*np.pi*b) for a,b in zip(z,w)];v=np.zeros((3,2));v[2,0]=1;S=SRC(T,v)
for i in (2,3,9):
    y=YS[i];src=S.sources(y,dirs)
    for nst,r0 in ((2400,2e-5),(4800,2e-5),(9600,2e-5),(4800,1e-3)):
        o=[]
        for m in (0,1): r_=ric(T,y,LYF(y),m,.002,None,src=src(m),nst=nst,r0=r0);o.append(float(np.array(S.w)@r_[1])*y*y if r_[0] else None)
        print(y,nst,r0,o,flush=True)
