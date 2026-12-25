from ff1 import *
for dm in (-.03,0.,):
    v=pickle.load(open('base.pkl','rb'))['v'].copy();v[6]+=dm;kq.LMX[0]=4;ns2.EXT=(.08,60,9);k=build(v[:16],nb=(4,)*5);S=k.g.S;C=S.Cm;out=[]
    for kk,P in S.Ct.P.items():
        H=P.one(C)-S.W0[kk];e=np.linalg.eigvalsh(H)[0]/2;out.append((kk,round(float(e),4)))
    print('mu',v[6],'two-body min/2 per sector',out,'C 2p',round(float(C[1][0,0]),4),'gap0 %.4f D %.4f'%(S.gap0,S.Dc),flush=True)
    t,x,low,_=run(v,lm=3,show=False);print('  full fibre t %.4f'%t)
