import sys,os
a=sys.argv[1:];sys.argv=['x'];from wd import *
main_eval(a[0],int(a[1]),5e-7)
