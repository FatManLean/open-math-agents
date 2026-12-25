import pickle,numpy as np,sys
d=pickle.load(open('e1g_44.pkl','rb'));z=d['z'];kn=d['kn'];ys=d['ys'];n=len(kn);cuts=np.array(eval(sys.argv[1]));nG=len(cuts)+1;n0=len(z)-3*n*len(ys);out=[z[:n0]];g=np.searchsorted(cuts,ys)
for k in range(nG):
    i=np.where(g==k)[0];i=i if len(i) else [int(np.argmin(abs(ys-(cuts[min(k,len(cuts)-1)]))))];bl=np.array([z[n0+3*n*j:n0+3*n*(j+1)] for j in i]);m=bl.mean(0);m[2*n:]=bl[:,2*n:].max(0);out.append(m)
pickle.dump(dict(z=np.concatenate(out)),open(sys.argv[2],'wb'))
