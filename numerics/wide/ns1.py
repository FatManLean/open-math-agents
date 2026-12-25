import gaeta,gen_atom4
from kq2t import *
def build(v,nb=(4,)*5,ys=None,fit=None):
    """v: eta(6), mu, phi(5)"""
    gen_atom4.ETA=np.array(v[:6]);w=np.zeros(14);w[:6]=v[:6];w[6]=v[6];w[7]=np.log(1e-3);w[9:14]=v[7:12];s=KM2(None,v=w,nb=nb,ys=ys);A=s.g.A;s.g.S.gap0=A.EP-A.eps+99.4592;return s
if __name__=='__main__':
    for fn in ('optnf_c1.pkl','frs_F_s1.pkl'):
        v0=pickle.load(open(fn,'rb'))['bv'];v=v0[:12].copy() if len(v0)<14 or 'optnf' in fn else np.r_[v0[:7],v0[9:14]]
        for ph in (1.,0.):
            t=time.time();x=v.copy();x[7:12]*=ph;s=build(x);A=s.g.A;print(fn,'phi*',ph,'build %.1fs'%(time.time()-t),'E_ref %.5f allowed %.4f Dc %.4f'%(A.EP-A.eps,s.g.S.gap0,s.g.S.Dc),'c norms',[round(float((s.g.S.Cm[l][s.no[l]:,:s.no[l]]**2).sum()),5) for l in (0,1)])
            b=maxmargin(s,10);R=b[1][None,:]-b[1][:,None];rh=1.5*np.exp(-s.ys);T,r=cont(s,rh[None,:]-rh[:,None],.01,R);print('   margin %.4f val %.4f'%(b[0],r[0]),r[2] if len(r)>2 else '',round(time.time()-t,1),flush=True)
