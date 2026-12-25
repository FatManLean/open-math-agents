import sys
from s3d import *
d=json.load(open(sys.argv[1]));name=sys.argv[2];nv=tuple(d['nv']);B=D3(name,d['lm'],d['nb'],nv,zr=d['zr'],kn=d['kn']);x=np.array(d['x']);y=np.array(d['y']);B.setC(x,unpack(np.array(d['z']),nv));o=B.ev(y,parts=True);print(o)
r=B.A.r;sh=B.sh;ns=len(sh)
# pointwise matrix at x=r zhat, by m: C_ij + om - D_ij(m) - 2N_ij(m) - exchange (Schur bound |v_i|*pot(|v_j|)) ignored first
lmx=max(l for l,_ in sh)
def Dm(m):
    D=np.zeros((B.A.N,ns,ns))
    for i,(l,_) in enumerate(sh):
        for j,(l2,_) in enumerate(sh):
            if l<m or l2<m: continue
            for k in range(abs(l-l2),l+l2+1,2):
                a=Aang(l,m,k,l2)
                if a: D[:,i,j]+=a*B.dirp[i,j,k]
    return D
Cs=np.zeros((ns,ns))
for i,(l,a) in enumerate(sh):
    for j,(l2,b) in enumerate(sh):
        if l==l2: Cs[i,j]=B.Cr[l][a,b]
sel=range(0,B.A.N,5)
print('r      '+' '.join('%6.2f'%r[t] for t in sel));print('omega  '+' '.join('%6.2f'%B.om[t] for t in sel))
for m in range(lmx+1):
    act=[i for i,(l,_) in enumerate(sh) if l>=m];D=Dm(m);I=np.ix_(range(B.A.N),act,act);M1=Cs[np.ix_(act,act)][None]+B.om[:,None,None]*np.eye(len(act))-D[I];M2=M1-2*B.N[m][I]
    e1=np.linalg.eigvalsh(M1)[:,0];e2=np.linalg.eigvalsh(M2)[:,0];print('m',m,'C+om-D min '+' '.join('%6.2f'%e1[t] for t in sel));print('    -2N       '+' '.join('%6.2f'%e2[t] for t in sel))
