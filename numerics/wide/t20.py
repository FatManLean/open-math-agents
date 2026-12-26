from gwo import *
q=pickle.load(open('gwo_a.pkl','rb'));setup(q['v']);print(WW.nx,WW.ne,WW.ng,NPHI);e=np.linalg.eigvalsh(WW.DD);print(e/e.max())
et=q['et'];print(np.linalg.norm(WW.E@np.linalg.lstsq(WW.E,et-WW.et0,rcond=None)[0]-(et-WW.et0)))
