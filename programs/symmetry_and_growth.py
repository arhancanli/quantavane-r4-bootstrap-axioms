# Copyright (c) 2026 Arhan Canli (Quantavane). MIT License.
# NUMERICAL ILLUSTRATION: the first term Q~(s,t,u)/(stu) of the amplitude at complex momenta, from its definition as a Gaussian average over REAL
# arguments, with delta=1, n=1,2 and L/nu0^4 = 2e-4 (for instance L=2, nu0=10); s and t are measured in units of 1/nu0.   Shows: Q~ -> 1 at the pole, the bound |Q~| <= C_n on the cut domain, decay like s^-2 at
# fixed complex t, and that the value in the physical region is the average over scales used in the unitarity proof.   usage: python3 symmetry_and_growth.py
import numpy as np, cmath, math
from numpy.polynomial.legendre import leggauss
from scipy.special import wofz
X16,W16=leggauss(16); r6=math.sqrt(.6); NI=[(1-r6)/2,.5,(1+r6)/2]; WI=[5/18,4/9,5/18]; L=2e-4
def Th(z):
    z=np.asarray(z,complex); big=abs(z)>40; w=np.where(big,1,z); q=np.where(big,z,1)**-2.
    return np.where(big,2*q-12*q*q+120*q**3-1680*q**4,1-math.sqrt(math.pi)/2*w*wofz(1j*w/2))
z=np.linspace(0,40,81); d=np.diff(z)/2; m=(z[1:]+z[:-1])/2; zz=(m[:,None]+d[:,None]*X16).ravel(); nu=np.r_[NI,np.exp(zz)]; wn=np.r_[WI,(d[:,None]*W16).ravel()*np.exp(zz)]
ga=lambda h,step: np.exp(-h*h/2)*step/math.sqrt(2*math.pi)
def fields(s,t,u,n):                                       # ln E_n, ln X_n ; square roots with positive real part
    a,b,c=[cmath.sqrt(-q) for q in (s,t,u)]; e1=a+b+c; e3=a*b*c; J8=8*e3/e1**3; P=sum(J8**k/k for k in range(1,n+1))/2; v=1/(1/a+1/b+1/c)
    return 2*cmath.log(e1)-math.log(2)-P, 2*cmath.log(v)+2*P
def avg(y1,y2,rot,step=.2):                                        # average of Q=X int d(measure) e^{-nu X} Theta(L nu^-3 E c(E)); rot=0: real E; rot=1: E=-i|E| (after the contour shift)
    c1=round(y1.real/step)*step; c2=round(y2.real/step)*step; h=step*np.arange(-round(12/step),round(12/step)+1); e=np.exp(c1+h)*(-1j if rot else 1); X=np.exp(c2+h)
    g1=ga(c1+h-(y1+(.5j*math.pi if rot else 0)),step); g2=ga(c2+h-y2,step); z=L*e*(1-Th(e))**4
    A=(g1[:,None]*Th(z[:,None]*nu[None,:]**-3)).sum(0); B=(g2[:,None]*X[:,None]*np.exp(-X[:,None]*nu[None,:])).sum(0); return (wn*A*B).sum()
bad=0
print("1. physical region s=2, cos(theta)=.3 (n=1,2): definition | average over scales")
for n in (1,2):
    s=2.; t=-s*.35; u=-s-t; y=fields(complex(s,1e-13),t,u-1e-13j,n); a,b=avg(*y,0,.05),avg(*y,1,.05); bad+=abs(a-b)>1e-8*abs(b); print("   n=%d  %.9f%+.9fi | %.9f%+.9fi"%(n,a.real,a.imag,b.real,b.imag))
print("2. pole: |Q~-1| at (s,t)=eps*(-1+i, .3+.8i):",["%.1e"%abs(avg(*fields(e*(-1+1j),e*(.3+.8j),e*(.7-1.8j),1),0)-1) for e in (1e-1,1e-2,1e-3)])
print("3. fixed t=exp(i phi): |Q~| s^2 for s = i 10^20, i 10^22, i 10^24 and 10^24 exp(.1i)")
for ph in (math.pi,.6*math.pi,.3*math.pi,.1*math.pi):
    t=cmath.exp(1j*ph); q=[abs(avg(*fields(s,t,-s-t,1),0)*s*s) for s in (1e20j,1e22j,1e24j,1e24*cmath.exp(.1j))]; bad+=q[2]>1.1*q[1]; print("   arg t = %.1f pi:"%(ph/math.pi)," ".join("%.4g"%v for v in q))
rng=np.random.default_rng(1); big=0; lim=0
for i in range(400):
    s=10**rng.uniform(-3,4)*cmath.exp(1j*rng.uniform(-math.pi,math.pi)); t=10**rng.uniform(-3,4)*cmath.exp(1j*rng.uniform(-math.pi,math.pi)); u=-s-t; n=1+i%2
    if min(abs(cmath.phase(q)) for q in (s,t,u))<1e-3: continue
    y=fields(s,t,u,n); v=abs(avg(*y,0)); w=1.001*math.exp((y[0].imag**2+y[1].imag**2)/2); bad+=v>w; big=max(big,v); lim=max(lim,w)
print("4. 400 random points of the cut domain, |s|,|t| in [1e-3,1e4]: largest |Q~| = %.3g, always below the bound exp((Im y1)^2/2+(Im y2)^2/2)"%big)
print("RESULT: %s"%("ALL TESTS AS EXPECTED" if bad==0 else "%d TESTS FAILED"%bad))
