from sc import *
st=pickle.load(open('tl_6_keep.pkl','rb'));v0,T=st['v'],st['T'];np.set_printoptions(precision=4,suppress=True);print('v',v0)
for dm in (0.,.004,.008,.012,.02):
    v=v0.copy();v[6]+=dm;s,f=mkfe(v);h=np.where(s.kn<11,1.,np.clip((22-s.kn)/11,0,1));S=SC(s.k,f);T1=T*np.outer(h,h)
    g=np.where(s.kn<4.5,1.,np.clip((9-s.kn)/4.5,0,1));out=[]
    for tau in (T1,T1*np.outer(g,g)): r=S.cost(tau,None,.002,.002,exact=True);out.append((round(r[0],4),r[1].get('Tmin',r[1].get('T')),r[1].get('low',{}).get(('0',1))))
    print('mu+%.3f'%dm,out,'gap0 %.4f Dc %.4f'%(S.g.S.gap0,S.g.S.Dc),flush=True)
