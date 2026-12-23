# Copyright (c) 2026 Arhan Canli (Quantavane). MIT License.
# SECOND CHECK of the constants of Theorems 10, 11, 12, 15 and Corollary 14, by another method than lower_constants_exact.py: the kernels are evaluated at
# complex points from their definition, all integrals are numerical (numpy, double precision).     usage: python3 lower_constants_numeric.py
import numpy as np, math
from numpy.polynomial.legendre import leggauss
pi=math.pi; x0,w0=leggauss(40); ok=[]; ctl=[]
def pan(ed): ed=np.asarray(ed,float); d=np.diff(ed)/2; m=(ed[1:]+ed[:-1])/2; return (m[:,None]+d[:,None]*x0).ravel(),(d[:,None]*w0).ravel()
def check(name,a,b,tol): ok.append(abs(a-b)<=tol); print("%-88s %.9g   %.9g   %s"%(name,a,b,"ok" if ok[-1] else "FAIL"))
def atmost(name,a,b): ok.append(a<=b); print("%-88s %.9g <= %.9g   %s"%(name,a,b,"ok" if ok[-1] else "FAIL"))
def control(name,a,b): ctl.append(a>b); print("control, must fail: %-68s %.9g <= %.9g   %s"%(name,a,b,"fails" if ctl[-1] else "HOLDS"))
kA=lambda w:(24*w-13*w**3+3*w**5)/14; kB=lambda w:(2*w+w**3-w**5)/2; kn=lambda n:(lambda w:((n+2)*w**n-n*w**(n+2))/2)
th,wt=pan(pi/2*np.linspace(0,1,41)**2); th1,wt1=pan(np.linspace(0,1,5)); G=np.linspace(1e-7,pi/2-1e-7,20001)
def consts(k):
    # physical region x = a/cos(theta), s = x+a: j = int nu^2/W ds with nu = (T/pi) Im k/(s(s-T)), W = 8T(s-T)/s^3, at T = 1;  window: average of k over 0<x<a
    a=.5; x=a/np.cos(th); s=x+a; dx=x*np.tan(th)*wt; nu=k(np.exp(1j*th)).imag/pi/(s*(s-1)); m=th>3e-4
    j=(nu**2*s**3/(8*(s-1))*dx)[m].sum(); f=th1*pi/2; xw=a*np.sin(f); kb=(k(xw/(a+a*np.cos(f)))*np.cos(f)*wt1).sum()*pi/2
    return j,kb,np.max((1+1/np.cos(G))*abs(k(np.exp(1j*G)).real))
def solve(c,w,p4,Q2,K=0):                                                         # largest alpha0 with alpha0 = c int_0^Q2 [1-w-K T^4-p4 alpha0 T^3]_+^2 dT
    T,W=pan(np.linspace(0,Q2,60)); lo,hi=0.,1.
    for _ in range(60): m=(lo+hi)/2; lo,hi=(m,hi) if c*(W*np.maximum(0,1-w-K*T**4-p4*m*T**3)**2).sum()>=m else (lo,m)
    return lo
j,kb,p=consts(kA); c0=pi**2/768/j; g=2*kb/pi
check("Theorem 10: pi^2 j, exact value 5388/1715",pi**2*j,5388/1715,1e-6); check("  kbar, exact value (121-156 ln 2)/28",kb,(121-156*math.log(2))/28,1e-10); atmost("  p/4",p/4,1.59)
r=solve(c0,g,p/4,1); check("  kappa = Q = 1: alpha",r,.01976,1e-5); check("  kappa = 0.1, Q = 1: alpha",solve(c0,g/10,p/4,1),.0369,1e-4)
print("  larger windows (kappa, Q^2: alpha): "+"; ".join("%g, %g: %.4f"%(q,Q,solve(c0,q*g,p/4,Q)) for q,Q in ((0,1),(0,2.22),(1,2),(2,1),(3,1))))
j2,kb2,p2=consts(kB); d0=pi**2/768/j2; check("Theorem 11: pi^2 j, exact value 11768/315",pi**2*j2,11768/315,1e-4); check("  kbar, exact value 3 ln 2 - 7/4",kb2,3*math.log(2)-1.75,1e-10); atmost("  p/4",p2/4,.793)
check("  kappa = Q = 1: alpha",solve(d0,2*kb2/pi,p2/4,1),.00212,1e-5)
J=[(n+1,*consts(kn(n))) for n in range(3,60,2)]
atmost("Theorem 12, N = 4,...,60: largest pi^2 j/N^4",max(pi**2*q[1]/q[0]**4 for q in J),1.431); atmost("  largest kbar (N^2-4)/3",max(q[2]*(q[0]**2-4)/3 for q in J),1); atmost("  largest p/(2(N^2+1))",max(q[3]/(2*(q[0]**2+1)) for q in J),1)
worst=9
for kap in np.geomspace(1,2000,4000):
    M=4
    while M*M-4<12*kap/pi: M+=2
    worst=min(worst,4*math.sqrt(kap)/M)
atmost("  N <= 4 sqrt(kappa) at 4000 values: N/(4 sqrt(kappa)), largest",1/worst,1)
w1=pi**2*(3*pi**2-29)/3456
for K,A in ((100,.041),(1e3,.024),(1e4,.0139),(1e6,.0044)): atmost("Corollary 14, window %g times one loop: printed bound, computed bound"%K,A,solve(c0,0,p/4,(K*w1)**-.25,K*w1))
q,wq=pan([0,.5,1]); f=np.maximum(0,pi/16-q**3/12)**2*q/(5+3.4*q+1.25*q*q); check("Theorem 15, phi_0 = 1/2, K = 1, Q^2 = Y: alpha/Y",pi/3*(wq*f).sum(),.00193,1e-5)
u,wu=pan(np.r_[0,np.geomspace(1e-3,1e3,60)]); dual=max((wu*(u+r)**5*np.maximum(u-r,0)*(u>r)/(u*u+1)**4).sum()/(pi/32*(5+6.8*r+5*r*r)) for r in np.linspace(0,3,61)); atmost("  dual integral over its bound, largest (r = a/Y up to 3)",dual,1.0005)
control("alpha >= 0.0199 from kappa = Q = 1",.0199,r); control("p/4 <= 1.58 for the kernel of Theorem 10",p/4,1.58); control("pi^2 j_n <= 0.9 N^4 for all n",max(pi**2*q[1]/q[0]**4 for q in J),.9)
print("RESULT: %d of %d checks agree; %d of %d controls fail as they must"%(sum(ok),len(ok),sum(ctl),len(ctl)))
