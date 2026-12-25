from ff1 import *
import sys
def two(k):
    S=k.g.S;return {kk:round(float(np.linalg.eigvalsh(P.one(S.Cm)-S.W0[kk])[0]/2),4) for kk,P in S.Ct.P.items()}
def srccost(k,tM=0.):
    S=k.g.S;src=k.sources();q={}
    for kk,P in S.Ct.P.items():
        H=P.one(S.Cm)-S.W0[kk]-tM*np.eye(P.off[-1])
        for key,ty,y in src[kk]: q[key]=(ty,float(y@np.linalg.solve(H,y)))
    cs=[.5*sum(x if t_=='fix' else ww[key]*x for key,(t_,x) in q.items()) for ww in S.Ct.ws];return max(cs),q
if __name__=='__main__':
    for f in ('snap_c1','snap_c2','optnf_c1','optnf_c2','ns2_c','ns3_a'):
        v=pickle.load(open(f+'.pkl','rb'))['bv'];v=np.array(v)
        if len(v)<16: v=np.r_[v[:12],v[12:14] if len(v)>=14 else [1.07,0.],1.,np.log(2e-4)]
        try:
            kq.LMX[0]=4;ns2.EXT=(.08,60,9);k=build(v[:16],nb=(4,)*5);tw=two(k);c,q=srccost(k);S=k.g.S;t,x,low,_=run(v,lm=3,show=False);print(f,'mu %.3f'%v[6],'two-body',tw,'C2p %.3f'%S.Cm[1][0,0],'gap0 %.4f D %.4f src %.4f slack %.4f'%(S.gap0,S.Dc,c,S.gap0-S.Dc-c),'FULL FIBRE t %.4f'%t,low[:3],flush=True)
        except Exception as ex: print(f,'err',ex,flush=True)
