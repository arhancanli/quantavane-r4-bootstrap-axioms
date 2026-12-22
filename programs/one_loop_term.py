# Copyright (c) 2026 Arhan Canli (Quantavane). MIT License.
# NUMERICAL CHECK: the one-loop term M_1, computed from its double spectral density with a cut-off R, against the complete published amplitude f_1/(stu) of
# arXiv 2102.02847, formula (B11) (logarithms and rational part), at complex momenta.  The cut-off error falls like 1/R.     usage: python3 one_loop_term.py
import numpy as np, math, cmath
from numpy.polynomial.legendre import leggauss
x,w0=leggauss(16); c1=math.pi**2/960; bad=0
def pan(ed): ed=np.asarray(ed,float); d=np.diff(ed)/2; m=(ed[1:]+ed[:-1])/2; return (m[:,None]+d[:,None]*x).ravel(),(d[:,None]*w0).ravel()
def published(s,t,u):                                      # f_1/(stu c1)
    Lg=lambda z: cmath.log(-z); f=0; S2=s*s+t*t+u*u; e=s*t*u
    for a,b,c in ((s,t,u),(t,u,s),(u,s,t)): f+=-a**3*(b**5+c**5)*Lg(a)**2/(2*b*b*c*c)-a**4*(a*a+7*(b-c)**2)*Lg(a)/(8*b*c)+a**3*b**3*Lg(a)*Lg(b)/c**2
    return (-S2**2/8*(1+math.pi**2*(s**6+t**6+u**6-13*e*e)/(2*e*e))-f)/e
def from_density(s,t,R):                                   # s'=r(1-v), t'=r v, weight (1-r^2/R^2)^4, value at 0 subtracted
    u=-s-t; r,wr=pan(np.r_[0,np.geomspace(1e-5,1,34)*R]); q,wq=pan(np.linspace(0,1,33)); v=q**3*(10-15*q+6*q*q); wv=wq*30*q*q*(1-q)**2
    a=r[:,None]*(1-v); b=r[:,None]*v; W=wr[:,None]*wv*r[:,None]*(a*b)**2/r[:,None]**3*(1-(r[:,None]/R)**2)**4
    return sum((W*(1/((a-p)*(b-q))-1/(a*b))).sum() for p,q in ((s,t),(t,u),(u,s)))
for s,t in ((-1+.6j,.3+1j),(.5+1.3j,-1.2-.4j),(-.7,.35+.9j)):
    A,B=[from_density(s,t,R) for R in (3e4,3e5)]; E=published(s,t,-s-t); X=(10*B-A)/9; err=abs(X-E)/abs(E); bad+=err>1e-3
    print("s=%s t=%s: density %s (R=3e4), %s (R=3e5), extrapolated %s; published %s; relative difference %.1e"%(s,t,*[np.round(q,6) for q in (A,B,X,E)],err))
print("RESULT: %s"%("ALL AGREE" if not bad else "DISAGREE"))
