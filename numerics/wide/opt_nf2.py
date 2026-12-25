import sys
from e1n import *
from esch import cma
seed=int(sys.argv[1]);lim=float(sys.argv[2]);tag=sys.argv[3]
ys=np.r_[.03,.12,.25,.42,.65,.95,1.4,2.1,3.2,5.,8.,13.,28.]
g=NF(4,(4,4,4,4,4),(.25,40),ext=(.12,60,8));wz=g.fitW();e=E1(g,ys=ys);h=NF(4,(9,9,7,6,5),(.25,40),ext=(.12,60,5));h.fitW();base={(1,0):'m0',(0,0):'zero'};g.mix=h.mix=base;st={'z':None}
def dec(v): w=np.zeros(14);w[:6]=v[:6];w[6]=v[6];w[7]=np.log(2e-4);w[9:14]=v[7:12];return w,.05+.25/(1+np.exp(-v[12])),np.exp(v[13])
def fit(v,full=False):
    w,th,eps=dec(v)
    if eps>.2: return -9.,{}
    g.S.prep(getx('F',w));C=[c.copy() for c in g.S.Cm]
    try: b,up=e.solve(C,eps=eps,th=th,tmax=60 if full else 6,init=st['z'],tr=.03 if st['z'] is not None else .1)
    except Exception as ex: return -9.,{}
    st['z']=b[1]
    if b[0]<=.002: return -1+b[0],dict(E1=b[0])
    try: o=h.ev(w,eps,.85*b[0],0.,True,False,th,(.8,.5))
    except Exception as ex: return -.9,dict(E1=b[0])
    return o[0],dict(E1=round(b[0],4),th=round(th,3),eps=round(eps,4),sec={k:round(float(q),3) for k,q in o[1]['sec'].items()},cost=o[1]['cost'],Dc=o[1]['Dc'])
v0=pickle.load(open('frs_F_s1.pkl' if seed%2 else 'e0_F_v0.pkl','rb'))['bv'][:14];v=np.r_[v0[:7],v0[9:14]*1.2,np.log(.08/.17),np.log(.02)] if seed<3 else pickle.load(open('optnf_a1.pkl','rb'))['bv']
print('start',fit(v,True),flush=True)
sc=np.r_[np.full(6,.06),.015,np.full(5,.12),.3,.3]
s=cma(fit,v,sc,lim,f'optnf_{tag}.pkl',seed);print('END',s['best'],fit(s['bv'],True))
