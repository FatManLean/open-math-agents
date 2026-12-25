"""CMA-ES on all parameters of S3 (C, primitives, a, omega); resumable"""
import sys,pickle
from s3d import *
def run(name,tag,lim,lm,nb,nv,src,seed,zr,obj=None):
    kn=[.03,.12,.3,.6,1.1,1.8,2.8,4.5,8.,16.] if name=='F' else [.03,.12,.35,.8,1.6,2.6,4.,6.5,11.,22.]
    B=D3(name,lm,nb,nv,zr=zr,kn=kn);K=len(kn);rk=np.exp(B.kn);t0=time.time();fast=((0,0,1),(1,0,1),(1,0,-1),(2,0,1));fj=f'cma_{tag}.json';fp=f'cma_{tag}.pkl'
    def sc(o):
        if o['cost'] is None: return -1+o['eig']
        return min(o['eig'],o['allowed']-o['cost'])
    nz=sum(nv);n=14+nz+2*K;scale=np.r_[np.full(6,.15),.06,.4,.12,np.full(5,.3),np.full(nz,.2),np.full(2*K,.4)]
    def dec(v): x=v[:14].copy();x[7]=np.exp(x[7]);x[8]=abs(x[8]) if name!='F' else 0.;return x,v[14:14+nz],v[14+nz:]
    wt=np.array([1. if p else .25 for p in B.nP])
    def f(v):
        x,z,y=dec(v)
        try: B.setC(x,unpack(z,nv));return sc(B.ev(y,fast))
        except Exception: return -1e6
    if os.path.exists(fp): st=pickle.load(open(fp,'rb'))
    else:
        d=json.load(open(src));x=np.array(d['x'])[:14];z=np.array(d['z']) if 'z' in d and len(d['z'])==nz else pack(dflt(name,nv));B.setC(x,unpack(z,nv))
        if 'y' in d and len(d['y'])==2*K: y=np.array(d['y'])
        else:
            p=sum(w*(2*l+1)*B.fnr[l][0][j]**2 for w,(l,j) in zip(wt,B.sh))/4;p=p+B.ww*.02*np.exp(-B.rr/5.);y,lam=B.pre(np.r_[np.log(np.clip(.12*rk,.01,2.)),np.log(np.clip(.6/rk,.05,3.))],p=p,it=500);y[K:]=np.log(np.maximum(np.exp(y[K:])*.9,.02))
        x[7]=np.log(x[7]);v=np.r_[x,z,y];st=dict(m=v,s=.35,C=np.eye(n),pc=np.zeros(n),ps=np.zeros(n),best=f(v),bv=v,g=0)
    print('start',st['best'],flush=True);rng=np.random.default_rng(seed+st['g']);lam=4+int(3*np.log(n))+6;mu=lam//2;w=np.log(mu+.5)-np.log(np.arange(1,mu+1));w/=w.sum();me=1/np.sum(w**2)
    cc=(4+me/n)/(n+4+2*me/n);cs=(me+2)/(n+me+5);c1=2/((n+1.3)**2+me);cmu=min(1-c1,2*(me-2+1/me)/((n+2)**2+me));ds=1+2*max(0,np.sqrt((me-1)/(n+1))-1)+cs;chi=np.sqrt(n)*(1-1/(4*n)+1/(21*n*n));last=time.time()
    while time.time()-t0<lim:
        D,Q=np.linalg.eigh(st['C']);D=np.sqrt(np.maximum(D,1e-14));Z=rng.normal(size=(lam,n));Y=(Z*D)@Q.T;fs=np.array([f(st['m']+st['s']*scale*y_) for y_ in Y]);o=np.argsort(-fs);Y=Y[o];fs=fs[o]
        if fs[0]>st['best']: st['best']=fs[0];st['bv']=st['m']+st['s']*scale*Y[0]
        dy=w@Y[:mu];st['m']=st['m']+st['s']*scale*dy;st['ps']=(1-cs)*st['ps']+np.sqrt(cs*(2-cs)*me)*(Q@((Q.T@dy)/D));hs=np.linalg.norm(st['ps'])/np.sqrt(1-(1-cs)**(2*(st['g']+1)))<(1.4+2/(n+1))*chi
        st['pc']=(1-cc)*st['pc']+hs*np.sqrt(cc*(2-cc)*me)*dy;st['C']=(1-c1-cmu)*st['C']+c1*(np.outer(st['pc'],st['pc'])+(1-hs)*cc*(2-cc)*st['C'])+cmu*(Y[:mu].T*w)@Y[:mu];st['s']*=np.exp(cs/ds*(np.linalg.norm(st['ps'])/chi-1));st['g']+=1
        if time.time()-last>60:
            last=time.time();x,z,y=dec(st['bv']);B.setC(x,unpack(z,nv));O=B.ev(y,parts=True);json.dump(dict(x=x.tolist(),y=y.tolist(),z=z.tolist(),out=str(O),nv=nv,lm=lm,nb=nb,zr=zr,kn=kn,s=st['best']),open(fj,'w'));pickle.dump(st,open(fp+'.t','wb'));os.replace(fp+'.t',fp)
            print(round(time.time()-t0),'gen',st['g'],'sig %.3f'%st['s'],'best %.4f'%st['best'],{k:v for k,v in O.get('sec',{}).items() if k[0]!='M'},O.get('viol'),O['cost'],O.get('allowed'),flush=True)
if __name__=='__main__': a=sys.argv;run(a[1],a[2],float(a[3]),int(a[4]),int(a[5]),eval(a[6]),a[7],int(a[8]),eval(a[9]))
