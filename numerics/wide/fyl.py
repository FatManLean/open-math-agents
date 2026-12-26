import numpy as np
YS=np.array([.012,.025,.045,.08,.13,.2,.3,.42,.56,.72,.9,1.12,1.4,1.75,2.15,2.6,3.1,3.7,4.4,5.3,6.4,7.8,9.5,12.,15.5,20.,28.,45.,80.,160.,320.])
SPHF=int(__import__("os").environ.get("SPHF","0"))
def LYF(y): return 6 if y<.1 else 8 if y<.6 else 13 if y<5.5 else (14 if SPHF else 12) if y<40 else (8 if SPHF else 6)
