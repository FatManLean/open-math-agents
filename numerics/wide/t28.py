from ex import *
a_=sys.argv;E=fromsol('ws2s.pkl');r,w,U,G=E.r,E.w,E.UU,E.GG
import fy
s=fy.jf.PS[17];C=s.b.Cl[0];Pm=E.g[0][3];c1,c2,cp=sto.coeffs();n=[]

# analytic second derivatives
S1=[(a,n_,z) for a,(n_,z) in zip(c1,sto.SB)];S2=[(a,n_,z) for a,(n_,z) in zip(c2,sto.SB)]
q=lambda a,b:(a*b*WG).sum();f1,_,d1=sto_ if False else (lambda t:__import__('fx0').sto(t))(S1);f2,_,d2=(lambda t:__import__('fx0').sto(t))(S2);n1=np.sqrt(q(f1(RG),f1(RG)));al=q(f1(RG),f2(RG))/n1**2;n2=np.sqrt(q(f2(RG)-al*f1(RG),f2(RG)-al*f1(RG)));dd=[d1(RG)/n1,(d2(RG)-al*d1(RG))/n2];ps=[E.s1,E.s2]
loc=-Z9/RG+E.J-E.U-E.Ve+E.mu
def Kp(f): return E.s1*Y(0,E.s1*f)+E.s2*Y(0,E.s2*f)+E.p*Y(1,E.p*f)      # l=0: sum_a (2a+1) C3(0,k,a) p_a Y_k[p_a f] : a=1,k=1: 3*1/3
Hp=[-.5*dd[i]+loc*ps[i]-Kp(ps[i]) for i in (0,1)];ci=(C@Pm).T@U            # C p_i on the element grid (P part included)
gi=[]
for i in (0,1):
    h=itp(Hp[i])(np.minimum(r,59.9));gi.append(ci[i]-h)
gi=np.array(gi)
for R_ in (.003,.01,.03,.05,.07,.1,.13,.17,.2,.25,.3,.4,.5,.7,1,1.5,2,3,5): j=np.argmin(abs(r-R_));print(r[j].round(4),'C p',ci[:,j].round(3),'H p',[round(float(itp(Hp[i])(r)[j]),3) for i in (0,1)],'g',gi[:,j].round(3))
pickle.dump((r,w,gi),open('gi.pkl','wb'))
