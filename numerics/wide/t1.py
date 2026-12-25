import gaeta,gen_atom4,pickle,numpy as np
v0=pickle.load(open('optnf_c1.pkl','rb'))['bv']
A0=gen_atom4.make('F',9,1,4);print('avg conf',A0.EP-A0.eps,A0.eps,A0.r[:3],A0.N)
for f in (0,.5,1.):
    gen_atom4.ETA=f*v0[:6];A=gen_atom4.make('F',9,1,4);print(f,'EP-eps',A.EP-A.eps,'eps',A.eps,'overlap 2p',abs(A.p@A0.p),'2s',abs(A.S[:,1]@A0.S[:,1]),'<r>2p',A.p@(A.r*A.p),A0.p@(A0.r*A0.p),'eta',gen_atom4.ETA.round(3),'sum',gen_atom4.ETA.sum())
