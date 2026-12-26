from ldq import *
q=loadq('gwo_a.pkl');out={i:[c.copy() for c in jf.PS[i].b.Cl[:3]] for i in (6,10,14,18)};pickle.dump(dict(C=out,x=q['x'],om=q['om'],v=q['v'],t=[jf.PS[i].n for i in out]),open('ws1.pkl','wb'));print([jf.PS[i].n for i in out],q['v'][6])
