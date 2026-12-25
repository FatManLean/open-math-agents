import sys
from frb import *
ge=lambda a,b,n:list(np.geomspace(a,b,n))
def cfg(name,lm,nbB,rg,ext):
    """B: nbB[l] exponents in rg ; W: extra exponents interleaved and beyond"""
    B={};W={}
    for l in range(lm+1):
        n=nbB[l] if l<len(nbB) else 0;B[l]=ge(rg[0]*(1+.15*l),rg[1],n) if n else [];W[l]=[z for z in ge(ext[0],ext[1],ext[2]) if all(abs(np.log(z/y))>.08 for y in B[l])]
    return dict(B=B,W=W)
if __name__=='__main__':
    name=sys.argv[1];lm=int(sys.argv[2]);nbB=eval(sys.argv[3]);rg=eval(sys.argv[4]);ext=eval(sys.argv[5])
    v0=pickle.load(open('e0_%s_v0.pkl'%name,'rb'))['bv'][:14];s=FRB(name,lm,8,cfg(name,lm,nbB,rg,ext),v0);print(name,'B',s.nB,'R',[b.shape[1]-n for b,n in zip(s.A.bas,s.A.no)]);y,e=start(s,v0)
    for om in (.001,.02):
        t=time.time();print('om',om,s.ev(np.r_[v0,y,np.full(len(s.kn),np.log(min(om,e/2)))],True),round(time.time()-t,1),flush=True)
