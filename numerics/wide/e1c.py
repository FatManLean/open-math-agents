"""E1 with Pi = P + nB geometric STO functions (exponent range rg)"""
import sys
from e1n import *
st=pickle.load(open('snap_b1.pkl','rb'));v=st['bv'];w=np.zeros(14);w[:6]=v[:6];w[6]=v[6];w[7]=np.log(2e-4);w[9:14]=v[7:12];th=.05+.25/(1+np.exp(-v[12]));eps=np.exp(v[13])
ys=np.r_[.03,.08,.14,.22,.32,.45,.62,.85,1.15,1.6,2.2,3.,4.2,6.,8.5,12.,18.,28.]
for nb,rg,nB in eval(sys.argv[1]):
    g=NF(4,nb,rg,ext=(.12,60,8));g.fitW();g.mix={(1,0):'m0',(0,0):'zero'};g.S.prep(getx('F',w));C=[c.copy() for c in g.S.Cm];no0=list(g.no);g.no=[no0[l]+nB[l] for l in range(5)];e=E1(g,ys=ys);b,up=e.solve(C,eps=eps,th=th,tmax=float(sys.argv[2]))
    print(nb,rg,'nB',nB,'th %.3f t %.4f up %.4f'%(th,b[0],up),'nu',b[1][:len(ys)].round(2).tolist(),'rho',b[1][len(ys):].round(2).tolist(),'low m0',b[2].reshape(-1,2)[:,0].round(3).tolist(),flush=True)
    pickle.dump(dict(nB=nB,nb=nb,rg=rg,z=b[1],t=b[0],th=th,eps=eps),open('e1c_%s_%s.pkl'%(''.join(map(str,nB)),rg[0]),'wb'))
