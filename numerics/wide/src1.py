"""cost of the linear term in fibre form: 1/4 int dy <S_y, T_y^-1 S_y>, T_y = scheme (m=0) resp. exact coupled (m=1,2)"""
from jchk2 import *
from sc import cg
S=G_.S;K_.src=K_.sources()
def Tm(i,x,m,LL=6,y=None):
    s=PS[i];b=s.b;y=s.y;U=b.FU;r,w=b.Q.r,b.Q.w;n=len(U);lo=np.minimum(r,y);hi=np.maximum(r,y);tv=x@s.D4;X_=(U*(tv*w))@U.T;pw=[(U*(lo**q/hi**(q+1)*w))@U.T for q in range(2*LL+1)];ls=range(m,LL+1);H=np.zeros((n*len(ls),)*2)
    for i_,l in enumerate(ls):
        H[i_*n:(i_+1)*n,i_*n:(i_+1)*n]+=(b.Cl[l] if l<6 else b.Cl[5]+(U*((l*(l+1)-30)/(2*r*r)*w))@U.T)+X_
        for j,l2 in enumerate(ls):
            for k_ in range(abs(l-l2),l+l2+1,2): H[i_*n:(i_+1)*n,j*n:(j+1)*n]-=.5*ckc(l,k_,l2,m)*pw[k_]
    return H,list(ls)
def cost(q,lamw,exact0=False,detail=False):
    """lamw(r,y): weight of the part with x in Q, y in P (the other one gets 2-w swapped)"""
    x=q['x'];Q=K_.Q;sz=[len(c) for c in S.Cm];no=K_.no;tot={};per={}
    for i,y in enumerate(YS):
        s=PS[i];b=s.b;r,w=b.Q.r,b.Q.w;wy=YL[i]
        Ts={0:(mat(s,x,q['Z'][i])[0],s.ls) if not exact0 else Tm(i,x,0),1:Tm(i,x,1,4),2:Tm(i,x,2,4)};F={m:(sl.cho_factor(T[0]),T[1]) for m,T in Ts.items()};n=s.n
        gx=[np.array([np.interp(r,np.r_[0,Q.r],np.r_[0,u]) for u in Q.U[l]]) for l in range(len(sz))];gy=[np.array([np.interp(y,np.r_[0,Q.r],np.r_[0,u]) for u in Q.U[l]]) for l in range(len(sz))]
        for kk,P in S.Ct.P.items():
            for key,ty,yv in K_.src[kk]:
                if np.abs(yv).max()<1e-12: continue
                L=P.L
                for M in range(L+1):
                    if M>2: continue
                    ls=F[M][1];vec=np.zeros(n*len(ls))
                    for j,(a,c) in enumerate(P.ch):
                        A=cg(a,M,c,0,L,M)*np.sqrt((2*c+1)/(2*L+1)) if M<=a else 0.
                        if a not in ls or abs(A)<1e-12: continue
                        B=yv[P.off[j]:P.off[j+1]].reshape(sz[a],sz[c]);na=no[a] if a<2 else 0;ncc=no[c] if c<2 else 0;f=0
                        if na: f=f+(2-lamw(y,r))*(B[:na]@gy[c]@gx[a][:na])         # x in P, y in Q (and y in P part)
                        if na<sz[a]: f=f+lamw(r,y)*(B[na:]@gy[c]@gx[a][na:])
                        p_=ls.index(a);vec[p_*n:(p_+1)*n]+=A*(b.FU@(f*w))
                    if np.abs(vec).max()>0: e=.25*wy*(1 if M==0 else 2)*vec@sl.cho_solve(F[M][0],vec);tot[key]=tot.get(key,0)+e;per[key,M]=per.get((key,M),0)+e
    cs=[sum(e*(1 if dict((k_,t_) for kk in K_.src for k_,t_,_ in K_.src[kk])[key]=='fix' else ww[key]) for key,e in tot.items()) for ww in S.Ct.ws];return max(cs),{k_:round(float(e),5) for k_,e in tot.items()},{k_:round(float(e),5) for k_,e in per.items()}
ed=np.sqrt(YS[1:]*YS[:-1]);ed=np.r_[YS[0]**2/ed[0],ed,YS[-1]**2/ed[-1]];YL=np.diff(ed)
if __name__=='__main__':
    q=pickle.load(open(sys.argv[1],'rb'));from tb2 import srccost
    Sv=S.Cm;from wx import rebuild
    S.Cm=rebuild(K_,G_.KP);c,qq=srccost(K_);print('two-body src %.4f'%c,{k:round(v_[1]/2,4) for k,v_ in qq.items()},'gap0-D %.4f'%(S.gap0-S.Dc))
    for nm,f in (('sym',lambda a,b_:1.+0*(a+b_)),('x in Q',lambda a,b_:2.+0*(a+b_)),('x in P',lambda a,b_:0.*(a+b_)),('x<y',lambda a,b_:2*(1/(1+(a/b_)**2))),('x>y',lambda a,b_:2*(1/(1+(b_/a)**2)))): print(nm,cost(q,f),flush=True)
    print('exact m=0, sym',cost(q,lambda a,b_:1.+0*(a+b_),True))
