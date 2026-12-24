"""re-evaluate a saved certificate on a finer grid, re-optimising only the free block"""
import sys,json
src=sys.argv[1];g=sys.argv[2];ex=int(sys.argv[3]);d=json.load(open(src));sys.argv=['x','tmpverify','0','0',str(ex),g]
import onesearch_core as O
import numpy as np,time
O.S.EX=eval(__import__('os').environ.get('EX','(8,8,7,6,5,4,4)'))+(3,)*10
t=time.time();o,z=O.evalx(np.array(d['x']),None,full=True);print(g,'exact V' if ex else 'kinetic bound',json.dumps(o),round(time.time()-t))
