from sc2 import *
import faulthandler;faulthandler.dump_traceback_later(25,exit=True)
iy=31;b=S.b[iy];tv=np.interp(b.Q.r,S.kn,T1@S.Hy[:,iy]);print(tv[:5],np.abs(tv).max(),b.Q.r.max());print([np.linalg.eigvalsh(c)[0] for c in b.g.S.Cm]);solve_y(b,0,tv,(1,1,1),show=True,mus=(1e-3,1e-4,1e-5),eps=(.02,.005,.001))
