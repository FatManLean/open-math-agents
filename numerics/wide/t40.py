from fx0 import *
import sto,sto_old
print(sto.coeffs());print(sto_old.coeffs());a=sto.orb(RG);b=sto_old.orb(RG);print('change',[np.sqrt(((x-y)**2*WG).sum()) for x,y in zip(a,b)])
