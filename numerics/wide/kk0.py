from sc2 import *
b=YB(S.f,3.,lm=3,n=5,split=2);r=b.Q.r;w=b.Q.w
for c in (0,.5,.6,.7,.8): print('C - %.1f/r on Q, l=0..3'%c,[round(float(np.linalg.eigvalsh(b.g.S.Cm[l]-(b.Q.U[l]*(c/r*w))@b.Q.U[l].T)[0]),4) for l in range(4)])
print('U(r) r=1..20',[(x,round(float(S.f.U(np.array([x]))[0]),3)) for x in (.5,1.,1.5,2.,3.,5.,8.,12.,20.)],'mu',S.f.mu)
