import sys
sys.argv=['x','jf_c.pkl']
exec(open('jchk.py').read().split("for i,y in enumerate(YS):")[0])
for y in (.3,.9,2.15,6.4):
    s=PS[int(np.argmin(abs(YS-y)))];out=[]
    for n,sp in ((4,1),(5,1),(6,1),(7,1),(5,2),(8,1)):
        b=withKP(cf.basis(y,n=n,split=sp));tv=np.interp(b.Q.r,kn,X@s.hy);out.append(((n,sp),round(lowm(b,y,tv,4,0),4)))
    print(y,out,flush=True)
