import ns4,sys,kq,nf,ns2
from ns4 import *
st=pickle.load(open('tl_6_keep.pkl','rb'));v,T,t0=st['v'],st['T'],st['t0'];kq.LMX[0]=6;ns4.TAIL=True
s,d=mk(v,t0);nf.NF.WZ=s.g.wz.copy()
for ext in ((.12,60,8),(.12,60,11),(.08,120,14)):
    ns2.EXT=ext;s,d=mk(v,t0,28);C=s.g.S.Cm;print('ext',ext,'C_Q low',[np.linalg.eigvalsh(C[l][s.no[l]:,s.no[l]:])[:3].round(4).tolist() for l in range(4)],'orth',[float(np.abs(s.Q.U[l]*s.Q.w@s.Q.U[l].T-np.eye(len(C[l]))).max().round(6)) for l in range(4)])
    for iy in range(0,d.ny,2):
        M=d.T(T,iy,0);e,u=np.linalg.eigh(M);w=[]
        for l in range(7): o=d.qo[0][l];w.append(round(float((u[o:o+d.sz[l]-d.no[l],0]**2).sum()),2))
        f=u[d.qo[0][0]:d.qo[0][0]+d.sz[0]-2,0]@s.Q.U[0][2:];print('  y %.3f'%d.y[iy],'e %.4f %.4f'%(e[0],e[1]),'l weights',w,end=';')
    print(flush=True)
