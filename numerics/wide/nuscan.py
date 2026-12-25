import sys;sys.argv=['x','e1f_4421.pkl' if len(sys.argv)<2 else sys.argv[1],'[]','1']
from lcls3 import *
src=open('lcls3.py').read().replace("nu=np.interp(Q.r,kr,zz[:nr]);rh=","zz=zz.copy();zz[:nr]=NUF(kr);zz[nr:2*nr]=RHF(kr);nu=np.interp(Q.r,kr,zz[:nr]);rh=")
def test(nuf,rhf,yl=(.1,.3,.6,1.,1.5,2.2,3.2),tm=20):
    ns={'__name__':'y','NUF':nuf,'RHF':rhf};exec(compile(src,'z','exec'),ns);out=[]
    for y in yl: r=ns['run']([y],(0,)*5,tm);out.append((round(r[0],3),round(r[1],3)))
    return out
if __name__=='__main__':
    z=lambda k:0*k
    for a,r1,p in ((2.,1.2,2),(4.,1.2,2),(4.,.8,2),(8.,.8,2),(3.,1.6,2),(3.,1.2,4)):
        nuf=lambda k:a*np.exp(-(k/r1)**p)*(k<13);print('nu %g exp(-(r/%g)^%g): (ref,t) per y'%(a,r1,p),test(nuf,z),flush=True)
