from lines import D
import numpy as np
for deg in(2,5,10,15,20,25,28,30,32,35,38,40,43,45):
    Ks=np.arange(.02,2.0,.01);d=[D(K,np.radians(deg),20000) for K in Ks];bad=[K for K,x in zip(Ks,d) if x>-1e-4]
    print('tilt',deg,'line argument closes K=kp from %.2f'%(max(bad)+.01),'-> p from %.3f (k=3)'%((max(bad)+.01)/3))
