# One tilted square P (side p, tilt t). K = k p.
# For the offset a let X(a) = sum of chords of P on the k lines, spacing 1/k. If total > k then for all a
#   M'(a) < k^2 + K - k X(a), M' integer (hits of the upright squares), mean M' > k^2 - K.
# Contradiction when  D = mean ceil(K - k X(a)) - (1 - K) <= 0.
import numpy as np
def D(K,t,N=40000):
    c,s=np.cos(t),np.sin(t);c,s=max(c,s),min(c,s);W=K*(c+s)          # in units 1/k
    a=(np.arange(N)+.5)/N;X=0*a
    for j in range(int(W)+2):
        z=a+j;X+=np.where(z<W,np.minimum(1/c,np.minimum(z,W-z)/max(c*s,1e-15))*1.0*np.where(True,1,1),0) if False else np.where(z<W,np.minimum(K/c,np.minimum(z,W-z)/max(c*s,1e-15)),0)
    return np.ceil(K-X-1e-9).mean()-(1-K)
if __name__=='__main__':
    T=np.radians([1,3,5,10,15,20,25,30,35,40,45])
    print('K=kp   '+' '.join('%6.0f'%np.degrees(t) for t in T))
    for K in(.2,.5,.8,.9,1,1.1,1.2,1.3,1.4,1.5,1.6,1.7,1.8,1.9,2,2.2,2.5):
        print('%.2f  '%K,' '.join('%6.3f'%D(K,t) for t in T))
