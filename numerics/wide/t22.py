import sys;sys.argv=['x','14'];import qr;from qr import *
from ldq import loadq
q=loadq('gwo_a.pkl');qr.DBG[0]=1;qr.solve(14,q['x'],show=True)
