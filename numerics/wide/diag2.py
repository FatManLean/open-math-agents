from ns2 import *
from kqx import check
v=pickle.load(open(sys.argv[1],'rb'))['bv'];s=build(v);print('eta',v[:6].round(3),'mu %.3f'%v[6],'phi',v[7:12].round(2),'etaP',v[12:].round(3),'gap0 %.4f Dc %.4f'%(s.g.S.gap0,s.g.S.Dc),'c norms',[round(float((s.g.S.Cm[l][s.no[l]:,:s.no[l]]**2).sum()),4) for l in (0,1)])
b=maxmargin(s,10);R=b[1][None,:]-b[1][:,None];rh=1.5*np.exp(-s.ys);T,r=cont2(s,rh[None,:]-rh[:,None],.01,R,60,4);print('val',r[0],r[2] if len(r)>2 else '')
# exact elimination with the same data
g=s.g;S=g.S;C=S.Cm;src=s.src;q={}
for k,P in S.Ct.P.items():
    pp,qq=P.pp,P.qq;I=np.where(~qq)[0];J=np.where(qq)[0];Hx=P.one(C)-S.W0[k];G=np.zeros_like(Hx);M=np.where(~pp&~qq)[0];G[np.ix_(M,M)]=Hx[np.ix_(M,J)]@np.linalg.solve(Hx[np.ix_(J,J)],Hx[np.ix_(J,M)]);H=(Hx-G)[np.ix_(I,I)];e,u=np.linalg.eigh(H);print(k,'exact elimination: lowest %.4f'%e[0],end=' ')
    for key,ty,y in src[k]: q[key]=(ty,float(y[I]@np.linalg.solve(H,y[I])))
    if k=='0':
        s.t0=.01;Kc,_=s.Kc(T);K=s.KM('0',s.fr(Kc));H2=(Hx-K)[np.ix_(I,I)];e2,u2=np.linalg.eigh(H2);z=np.zeros(len(pp));z[I]=u2[:,0];print('\n critical vector: eig %.4f, PP weight %.3f, H %.4f, K %.4f, exact G %.4f'%(e2[0],(z[pp]**2).sum(),z@Hx@z,z@K@z,z@G@z));print('  PP part',z[pp].round(3))
        for i,(a,c) in enumerate(P.ch):
            if a<2:
                B=z[P.off[i]:P.off[i+1]].reshape(P.dim[i]//C[c].shape[0],-1)
                for p in range(s.no[a]):
                    m=B[p,s.no[c]:]@s.Q.U[c][s.no[c]:];d=m*m*s.Q.w;print('   m',(a,p),'norm2 %.4f'%d.sum(),[round(float(d[(s.Q.r>=x)&(s.Q.r<y)].sum()),4) for x,y in ((0,.3),(.3,.6),(.6,1),(1,2),(2,4),(4,99))])
print()
cs=max(.5*sum(x if t_=='fix' else ww[key]*x for key,(t_,x) in q.items()) for ww in S.Ct.ws);print('exact elimination: value %.4f'%(S.gap0-S.Dc-cs),{k:round(x[1],4) for k,x in q.items()})
