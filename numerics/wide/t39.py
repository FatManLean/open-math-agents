from cell import *
D=pickle.load(open('dath.pkl','rb'));T=CT(D)
for i in (24,25,26):
    y=YS[i];rf=np.geomspace(.01,59.5,400);O=ops(T,y,12,0,rf,2,par=D['FLD'][y],shift=.002);g=O[-1];j=np.argmin(g);print(y,D['FLD'][y],'gap min',g[j],'at r',rf[j]);
    for R in (30.,45.,59.): print('   R',R,rx.ric(T,y,12,0,-.02,D['FLD'][y],R=R)[1] if not rx.ric(T,y,12,0,-.02,D['FLD'][y],R=R)[0] else 'ok')
