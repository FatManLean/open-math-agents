from pi5 import *
w,th0,eps0=pars();ys=np.r_[.03,.08,.14,.22,.32,.45,.62,.85,1.15,1.6,2.2,3.,4.2,6.,8.5,12.,18.,28.]
if sys.argv[1]=='e1':
    g=NF(4,(4,)*5,(.25,40),ext=(.12,60,8));g.fitW();g.mix={(1,0):'m0',(0,0):'zero'};g.S.prep(getx('F',w));C=[c.copy() for c in g.S.Cm];e=E1(g,ys=ys);z=None
    for th,eps in ((.17,.02),(.12,.02),(.08,.02),(.05,.02),(.05,.01),(.02,.01),(0.,.01),(0.,.0)):
        b,up=e.solve(C,eps=eps,th=th,tmax=45,init=z);z=b[1];print('th',th,'eps',eps,'E1 t %.4f up %.4f'%(b[0],up),flush=True)
else:
    for nb,rg in (((7,7,6,5,4),(.27,30)),((9,9,8,6,5),(.25,40)),((11,11,9,7,6),(.2,60))):
        h=NF3(4,bset({0:(1.,),1:(1.,)},nb,rg),None,ext=(.12,60,8));h.fitW();h.mix={(1,0):'m0',(0,0):'zero'};h.full=1
        for th,eps,t in ((.17,.02,.0),(.08,.02,.004),(.05,.01,.004),(.02,.01,.004),(.0,.01,.004),(0.,.02,.01)): o=h.ev3(w,eps,t,th,(0,)*5,(0,0));print(nb,'th',th,'eps',eps,'t',t,'slack %.4f'%o[0],{k:float(q) for k,q in o[1]['sec'].items()},o[1]['h0'][:1],flush=True)
