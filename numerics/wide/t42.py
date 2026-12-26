import sys;sys.argv=['x','fyo_i1.pkl'];from fy import *
q=pickle.load(open('fyo_i1.pkl','rb'));q3=pickle.load(open('fyo_i3.pkl','rb'))
def mat_(x):
    X=np.zeros((N,N))
    for p,(a,b) in enumerate(zip(I_,J_)): X[a,b]+=x[p];X[b,a]-=x[p]
    return X
R=np.array([.02,.1,.3,.6,1,1.5,2.5,4,6,9,14,20,30,60,150]);P=PSI(R);np.set_printoptions(linewidth=200,precision=2,suppress=True);print('rows r, columns y',R);print((P.T@mat_(q['x'])@P));print();print((P.T@mat_(q3['x'])@P))
