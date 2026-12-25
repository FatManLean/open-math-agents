from final1 import *
v=pickle.load(open('frs_F_s1.pkl','rb'))['bv'][:14]
for nb,rg in (((8,8,7,6,5),(.25,40)),((6,6,5,4),(.3,20))):
    f=FIN(4,nb,rg);print(nb,'exact %.4f'%f.ev(v,0,0,0,False)[0])
    for th,ak,eps,t in ((.05,(.8,.4),.02,.01),(.1,(.8,.4),.02,.01),(.15,(.8,.4),.02,.01),(.2,(.8,.4),.02,.01),(.1,(.8,.4),.02,.003),(.1,(.8,.4),.005,.01),(.1,(.8,.8),.02,.01),(.1,(.8,.2),.02,.01)):
        try: o=f.ev(v,eps,t,0.,True,True,th,ak)
        except Exception as e: print(th,ak,'fail');continue
        print('theta',th,'a',ak,'eps',eps,'t',t,'score %.4f'%o[0],o[1]['sec'],'h0',o[1]['h0'],'cost',o[1]['cost'],flush=True)
