from kq2t import *
s=KM2(sys.argv[1]);ys=s.ys;b=maxmargin(s);R=b[1][None,:]-b[1][:,None];rh=1.5*np.exp(-ys)
print('c norms',[float((s.g.S.Cm[l][s.no[l]:,:s.no[l]]**2).sum()) for l in (0,1)])
for lab in ('as is','c_2s=0','c_2p=0','both 0'):
    C=[c.copy() for c in s.g.S.Cm]
    if lab in ('c_2s=0','both 0'): C[0][2:,:2]=0;C[0][:2,2:]=0
    if lab in ('c_2p=0','both 0'): C[1][1:,:1]=0;C[1][:1,1:]=0
    old=s.g.S.Cm;s.g.S.Cm=C;T,r=cont(s,rh[None,:]-rh[:,None],.01,R);print(lab,'val %.4f'%r[0],r[2] if len(r)>2 else '',flush=True);s.g.S.Cm=old
