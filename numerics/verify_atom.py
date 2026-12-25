import sys,json,time,numpy as np
from gen_atom import *
atom,fn,EX,lmax,nb,n=sys.argv[1],sys.argv[2],eval(sys.argv[3]),int(sys.argv[4]),int(sys.argv[5]),int(sys.argv[6]);t=time.time()
A=make(atom,n,lmax,nb);Ct=Cert(A,EX);o,z=Ct.ev(np.array(json.load(open(fn))['x']),None,betas=(100,400,1500),it=120);print(atom,'EX',EX,'lmax',lmax,'nb',nb,'n',n,json.dumps(o),round(time.time()-t),flush=True)
