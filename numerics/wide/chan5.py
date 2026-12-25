"""coupling to the tail paid by the l'-weighted angular energy: T' = sum_{l'>L} V_il' V_l'j r^2 2/(del l'(l'+1))"""
src=open('chan4.py').read().split("if __name__=='__main__':")[0];exec(compile(src,'c4','exec'),globals())
def Tw(y,m,L,de,LX=60):
    r=Q.r;rl=np.minimum(r,y);rg=np.maximum(r,y);Y=ylm(LX,m,tt);nl=L-m+1;V=np.zeros((nl,LX-L,len(r)))
    for k in range(0,LX+L+1):
        Pk=legval(tt,np.eye(LX+L+1)[k]);A3=(Y[:nl]*Pk*wt)@Y[nl:].T
        if np.abs(A3).max()<1e-12: continue
        V+=A3[:,:,None]*(rl**k/rg**(k+1))[None,None]
    lp=np.arange(L+1,LX+1);V*=np.sqrt(2/(de*lp*(lp+1)))[None,:,None];return np.einsum('ikr,jkr->ijr',V,V)*r**2
def lowTw(y,L,de):
    S=F.A.lmax;F.A.lmax=L;out=[]
    for mq in range(min(L,1)+1):
        V=Vy(F,y,mq);ls=list(range(mq,L+1));H=sl.block_diag(*[Dy(l,y) for l in ls])-c_*V;T=Tw(y,mq,L,de);off=np.cumsum([0]+[len(D[l]) for l in ls])
        for i,l in enumerate(ls):
            for j,l2 in enumerate(ls): H[off[i]:off[i+1],off[j]:off[j+1]]-=(Q.U[l]*(c_**2*T[i,j]*Q.w))@Q.U[l2].T
        out.append(np.linalg.eigvalsh(H)[0])
    F.A.lmax=S;return min(out)
def highD(y,L,de):
    global D
    D0=D;D=[M-(Q.U[l]*(de*l*(l+1)/2/Q.r**2*Q.w))@Q.U[l].T if l>L else M for l,M in enumerate(D0)]
    try: return high(y,1e6,L)
    finally: D=D0
for L in (2,3,4):
    for y in (.03,.14,.32,.62,1.15,2.2,4.2,8.5):
        res=[(k,lowTw(y,L,k),highD(y,L,k)) for k in (.4,.7)];print('L',L,'y',y,'  '.join('del %.1f low %.4f high %.4f'%q for q in res),'| no coupling %.4f'%low(y,1e-9,L),flush=True)
