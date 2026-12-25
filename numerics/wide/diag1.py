import sys;sys.argv=['x','e1f_4421.pkl','[]','1']
import lcls3 as M
from lcls3 import *
src=open('lcls3.py').read()
# return also the final row values
src=src.replace("return ref,best[0],up,it","return ref,best[0],best[2],best[1]")
ns={'__name__':'y'};exec(compile(src,'z','exec'),ns);run=ns['run']
for y in (.1,.3,.6,1.,1.5):
    r=run([y],(0,)*5,40);print(y,'t %.4f'%r[1],'D-K per l',r[2][:5].round(3).tolist(),'3*(K-V)',r[2][5:].round(3).tolist());n=len(kn);print('   a_r',r[3][:n].round(2).tolist());print('   b',r[3][2*n:3*n].round(2).tolist())
print(kn)
