from cost import *
import sys
dat=sys.argv[1];z,w=leggauss(8);dirs=[((np.sqrt(1-a*a),0.,a),2*np.pi*b) for a,b in zip(z,w)];v=np.zeros((3,2));v[2,0]=1;r=pickle.load(open('cmpc.pkl','rb'));tot=0
for i in range(len(YS)):
    a=ecost((dat,v,i,dirs,.002));tot+=a[2]*r['YL'][i];print('y %.3f'%a[0],a[1],'independent %.6f'%a[2],'FE %.6f'%r['cz'][i],flush=True)
print('total independent',tot)
D=pickle.load(open(dat,'rb'));T=CT(D);q=lambda a,b:(a*b*WG).sum();s1,s2,p=T.P
def h1(i,l): return .5*q(T.dp[i],T.dp[i])+q(T.P[i]**2,-9./RG+l*(l+1)/(2*RG**2))
def Kf(l,f): return sum((2*a+1)*C3f(l,k,a)*pa*Y(k,pa*f) for a,pa in ((0,s1),(0,s2),(1,p)) for k in range(abs(l-a),l+a+1,2))
occ=[2,2,6];hh=[h1(0,0),h1(1,0),h1(2,1)];jk=[q(T.P[i]**2,T.J)-q(T.P[i],Kf(1 if i==2 else 0,T.P[i])) for i in range(3)];E10=sum(o*(a+.5*b) for o,a,b in zip(occ,hh,jk));eps=hh[2]+jk[2];print('E10 %.6f eps %.6f gap0 %.6f'%(E10,eps,E10-eps+99.4592))
rho=0
for c,(n,zz) in zip(D['et'],D['ez']): f=RG**n*np.exp(-2*zz*RG);rho=rho+c*f/(f*WG).sum()
print('D/2 %.6f'%(.5*q(rho,T.Ve)))
