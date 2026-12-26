from ldq import *
q=loadq('gwo_a.pkl');i=10;s=jf.PS[i];tv=q['x']@s.D4;P={l:np.array([s.U@(s.w*np.interp(s.r,jf.cf.rg,p)) for p in jf.cf.pf[l]]) for l in (0,1)};print('old C on P',(P[0]@s.b.Cl[0]@P[0].T).round(4),(P[1]@s.b.Cl[1]@P[1].T).round(4))
for l in range(4): print(l,np.linalg.eigvalsh(s.b.Cl[l]+(s.U*(tv*s.w))@s.U.T)[:4].round(4))
print(sl.eigh(mat(s,q['x'],q['Z'][i],0.)[0],eigvals_only=True,subset_by_index=[0,1]))
