from frt import *
if __name__=='__main__':
    name=sys.argv[1];lm=int(sys.argv[2]);nbB=eval(sys.argv[3]);rg=eval(sys.argv[4]);ext=eval(sys.argv[5]);lim=float(sys.argv[6]);tag=sys.argv[7]
    v0=pickle.load(open('e0_%s_v0.pkl'%name,'rb'))['bv'][:14];s=FRB(name,lm,8,cfg(name,lm,nbB,rg,ext),v0);print(name,'B',s.nB,'R',[b.shape[1]-n for b,n in zip(s.A.bas,s.A.no)],flush=True);best=None
    fp=f'frs_{name}_{tag}.pkl'
    if len(sys.argv)>8: v=pickle.load(open(sys.argv[8],'rb'))['bv'];print('start',s.ev(v,True),flush=True)
    else:
        for A_ in (.7,.85,1.):
            for k in (.25,.45,.8,1.4):
                for ep in (.01,.04):
                    v=np.r_[v0,np.log([A_,k,ep])];t=time.time();e=s.ev(v)
                    if best is None or e[0]>best[0]: best=(e[0],v);print((A_,k,ep),e,round(time.time()-t,1),flush=True)
        v=best[1]
    if lim>0:
        st=cma(s.ev,v,np.r_[np.full(6,.06),.03,.2,.06,np.full(5,.1),.05,.2,.3],lim,fp,2);print('END',st['best'],s.ev(st['bv'],True),np.exp(st['bv'][14:]).round(3))
