import pickle,numpy as np,sys
d=pickle.load(open(sys.argv[1],'rb'));z=d['z'];kn=d['kn'];ys=d['ys'];n=len(kn);cuts=np.array(eval(sys.argv[2]));K2=np.array(eval(sys.argv[4]));nG=len(cuts)+1;NP=36+0
n0=len(z)-3*n*len(ys);nP=n0-2*n;I=lambda f:np.interp(K2,kn,f);out=[I(z[:n]),I(z[n:2*n]),z[2*n:n0]];g=np.searchsorted(cuts,ys)
for k in range(nG):
    i=np.where(g==k)[0];i=i if len(i) else [int(np.argmin(abs(ys-cuts[min(k,len(cuts)-1)])))];bl=np.array([z[n0+3*n*j:n0+3*n*(j+1)] for j in i]);m=bl.mean(0);m[2*n:]=bl[:,2*n:].max(0);out+= [I(m[:n]),I(m[n:2*n]),I(m[2*n:])]
pickle.dump(dict(z=np.concatenate(out)),open(sys.argv[3],'wb'))
