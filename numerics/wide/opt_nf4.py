"""joint choice of C: exact final slack subject to E1 margin at theta=0, eps=.01"""
import sys
from e1n import *
from esch import cma
seed=int(sys.argv[1]);lim=float(sys.argv[2]);tag=sys.argv[3];T0=float(sys.argv[4])
ys=np.r_[.03,.12,.25,.42,.65,.95,1.4,2.1,3.2,5.,8.,13.,28.]
g=NF(4,(4,4,4,4,4),(.25,40),ext=(.12,60,8));wz=g.fitW();e=E1(g,ys=ys);base={(1,0):'m0',(0,0):'zero'};g.mix=base;st={'z':None}
def dec(v): w=np.zeros(14);w[:6]=v[:6];w[6]=v[6];w[7]=np.log(2e-4);w[9:14]=v[7:12];return w
def fit(v,full=False):
    w=dec(v);g.S.prep(getx('F',w));C=[c.copy() for c in g.S.Cm]
    try: b,up=e.solve(C,eps=.01,th=0.,tmax=60 if full else 6,init=st['z'],tr=.03 if st['z'] is not None else .1)
    except Exception as ex: return -9.,{}
    st['z']=b[1]
    if b[0]<=0: return -1+b[0],dict(E1=b[0])
    try: o=g.ev(w,0,0,0,False)
    except Exception as ex: return -.9,dict(E1=b[0])
    return o[0]-3*max(0,T0-b[0]),dict(E1=round(b[0],4),slack=round(float(o[0]),4),sec={k:round(float(q),3) for k,q in o[1]['sec'].items()},cost=o[1]['cost'],Dc=o[1]['Dc'])
v0=pickle.load(open('frs_F_s1.pkl' if seed%2 else 'snap_b1.pkl','rb'))['bv'];v=np.r_[v0[:7],v0[9:14]*1.2] if seed%2 else v0[:12]
print('start',fit(v,True),flush=True)
sc=np.r_[np.full(6,.06),.015,np.full(5,.12)]
s=cma(fit,v,sc,lim,f'optnf_{tag}.pkl',seed);print('END',s['best'],fit(s['bv'],True))
