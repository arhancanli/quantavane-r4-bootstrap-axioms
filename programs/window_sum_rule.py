# Copyright (c) 2026 Arhan Canli (Quantavane). MIT License.
# TEST of the sum rule of Lemma 18 on a function with full crossing symmetry, and of condition (W) on it.  The function is a simplified member of the family of
# the first part (Theta = 1, no second term, n = 1, delta = 1): M = Q~/(stu), Q~ = Gaussian average of X int d(measure) e^{-nu X}.  It has the exact pole and is
# analytic in the cut domain; it is NOT unitary, and the sum rule does not need that.  Double precision.          usage: python3 window_sum_rule.py
import numpy as np, math
from numpy.polynomial.legendre import leggauss
x0,w0=leggauss(24); pi=math.pi; ok=[]; ctl=[]; r6=math.sqrt(.6); NI=np.array([(1-r6)/2,.5,(1+r6)/2]); WI=np.array([5,8,5])/18
def pan(ed): ed=np.asarray(ed,float); d=np.diff(ed)/2; m=(ed[1:]+ed[:-1])/2; return (m[:,None]+d[:,None]*x0).ravel(),(d[:,None]*w0).ravel()
eta=np.arange(-40,30,.05); XX=np.exp(eta); QX=XX*(WI*np.exp(-XX[:,None]*NI)).sum(1)+np.exp(-XX)               # Q at real X, nu_0 = 1
def F(sa,sc,T,n=1):                                                               # stu M = Q~; sa = sqrt(-s), sc = sqrt(-u), sb = sqrt(T)
    b=math.sqrt(T); e1=sa+b+sc; J8=8*sa*b*sc/e1**3; v=1/(1/sa+1/b+1/sc); y=2*np.log(v)+sum(J8**k/k for k in range(1,n+1))
    return np.array([(np.exp(-(eta-q)**2/2)*QX).sum()*.05/math.sqrt(2*pi) for q in y])
KA=lambda w:(24*w-13*w**3+3*w**5)/14; KB=lambda w:(2*w+w**3-w**5)/2; K5=lambda w:(7*w**5-5*w**7)/2; BAD=lambda w:w*w*(3-w*w)/2                       # the last one is even in w
g,wg=pan(np.unique(np.r_[0,np.geomspace(1e-3,.05,6),np.linspace(.05,.95,37),1-np.geomspace(.05,1e-3,6),1])); g=g*pi/2; wg=wg*pi/2
def parts(T,ks,n=1):
    a=T/2; x=a*np.sin(g); s,u=a+x,a*(1-np.sin(g))+0*x; u=np.maximum(2*a*np.sin((pi/2-g)/2)**2,1e-300); Fw=F(-1j*np.sqrt(s),1j*np.sqrt(u),T,n); Mw=Fw/(-T*s*u)
    c=np.cos(g); X=a/c; s2=X+a; d=2*a*np.sin(g/2)**2/c; Fp=F(-1j*np.sqrt(s2),np.sqrt(d)+0j,T,n); Mp=Fp/(T*s2*d); out=[]
    for k in ks:
        kp=k(np.exp(1j*g)); dx=X*np.tan(g)*wg
        out.append((T*T/pi*(Mw.imag*k(np.tan(g/2))*a*np.cos(g)*wg).sum(),T*T/pi*(Mp.real*kp.imag*dx).sum(),T*T/pi*(Mp.imag*kp.real*dx).sum()))
    m=s>u; return out,(Mw.imag*T**3/4)[m].max(),abs(Fw).max()
print("nu_0|t|    kernel      window      Re M part   Im M part   sum        largest Im M |t|^3/4 in the window"); mx=[]; win=[]
for T in (.3,3.,30.,300.,3000.):
    o,m,_=parts(T,(KA,KB,K5,BAD)); mx.append(m)
    for name,q in zip(("Theorem 10","Theorem 11","k_5"),o): ok.append(abs(sum(q)-1)<1e-7); print("%-8g %-12s %10.6f  %10.6f  %10.6f  %.8f  %.4g"%(T,name,*q,sum(q),m))
    if T<100: ctl.append(abs(sum(o[3])-1)>1e-2); print("%-8g %-12s sum %.6f (control)"%(T,"even kernel",sum(o[3])))
    if T>1: ctl.append(abs(o[0][1]+o[0][2]-1)>1e-3)
    win.append(o[0][0])
print("control, must fail: an even kernel, w^2(3-w^2)/2, and the sum without the window: %d of %d fail"%(sum(ctl),len(ctl)))
ok.append(all(x<y for x,y in zip(win,win[1:])) and win[-1]>.9)
print("share of the window in the sum rule of Theorem 10 grows with nu_0|t|: %s; Re M in the physical region at the last one: %.4f"%(", ".join("%.3f"%q for q in win),o[0][1]))
ok.append(min(mx)>1); print("condition (W) with kappa = 1 is violated at each of the five scales: Im M is %s times 4/|t|^3 or more"%", ".join("%.3g"%q for q in mx))
print("RESULT: %d of %d checks agree; %d of %d controls fail as they must"%(sum(ok),len(ok),sum(ctl),len(ctl)))
