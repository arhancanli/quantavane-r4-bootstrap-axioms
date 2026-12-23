# Copyright (c) 2026 Arhan Canli (Quantavane). MIT License.
# CHECK of Proposition 19: the absorptive part of the one-loop term at the unphysical points 0 < u < s, s+u = |t| = 1 (s+i0, u-i0).  Closed form against
# (a) its definition by principal value integrals, (b) the published amplitude (B11) of arXiv 2102.02847 on the right sheet; the bounds 0 <= H <= 5/6 and the
# exact average pi^2(3 pi^2-29)/3456.  Double precision.                              usage: python3 one_loop_window.py
import numpy as np, math
from numpy.polynomial.legendre import leggauss
x0,w0=leggauss(24); pi=math.pi; c1=pi**2/960; ok=[]; ctl=[]
def pan(ed): ed=np.asarray(ed,float); d=np.diff(ed)/2; m=(ed[1:]+ed[:-1])/2; return (m[:,None]+d[:,None]*x0).ravel(),(d[:,None]*w0).ravel()
def check(name,v): ok.append(bool(v)); print("%-112s %s"%(name,"ok" if v else "FAIL"))
X,WX=pan(np.linspace(0,1,9))
def H(s):                                                                         # Im M_1 = pi c_1 |t| H(s/|t|);  J = int x^2 (1-x+px)/(1-x+p x^2)
    u=1-s; p=s*u; J=(WX*X**2*(1-X+p*X)/(1-X+p*X*X)).sum(); return (s-u)*(.5+p+J)+2*p*p*math.log(s/u)
def pv(a,v):                                                                      # a^2 int_0^inf q^2/((a+q)^3 (q-v)) dq, principal value for v > 0
    f=lambda q:a*a*q*q/(a+q)**3
    if v<0: q,w=pan(np.r_[0,np.geomspace(1e-6,1e7,70)]); return (w*f(q)/(q-v)).sum()
    r,w=pan([0,.25,.5,1]); r=r*v; w=w*v; A=(w*(f(v+r)-f(v-r))/r).sum(); q,w=pan(np.geomspace(1,1e9,60)*2*v); return A+(w*f(q)/(q-v)).sum()
def published(s,u,sg):                                                            # Im of (B11) divided by pi c_1; logs at s+i0 and u-i0 (sg=-1) or u+i0 (sg=+1), t=-1
    t=-1.; e=s*t*u; S2=s*s+t*t+u*u; Lg={s:complex(math.log(s),-pi),t:0j,u:complex(math.log(u),-sg*pi)}; f=0
    for a,b,c in ((s,t,u),(t,u,s),(u,s,t)): f+=-a**3*(b**5+c**5)*Lg[a]**2/(2*b*b*c*c)-a**4*(a*a+7*(b-c)**2)*Lg[a]/(8*b*c)+a**3*b**3*Lg[a]*Lg[b]/c**2
    return ((-S2**2/8*(1+pi**2*(s**6+t**6+u**6-13*e*e)/(2*e*e))-f)/e).imag/pi
S=np.array([.501,.53,.6,.7,.8,.9,.95,.99]); h=np.array([H(s) for s in S])
d=np.array([pv(s,-1)-pv(1-s,-1)+pv(s,1-s)-pv(1-s,s) for s in S]); P=np.array([published(s,1-s,-1) for s in S]); Q=np.array([published(s,1-s,1) for s in S])
print("s      :",S); print("closed :",np.round(h,8)); print("def.   :",np.round(d,8)); print("publ.  :",np.round(P,8))
check("closed form = definition by principal value integrals (largest difference %.1e)"%abs(h-d).max(),abs(h-d).max()<1e-6)
check("closed form = published amplitude at s+i0, u-i0 (largest difference %.1e)"%abs(h-P).max(),abs(h-P).max()<1e-6)
g=np.r_[.5+np.geomspace(1e-9,.4,2000),1-np.geomspace(1e-9,.1,2000)]; v=np.array([H(s) for s in g]); p=g*(1-g); up=abs(2*g-1)*(5/6+5*p/4)+2*p*p*np.log(g/(1-g))
check("0 <= H <= (s-u)(5/6+5su/4)+2(su)^2 ln(s/u) <= 5/6 at 4000 points",v.min()>=0 and (v<=up+1e-12).all() and up.max()<=5/6+1e-12)
check("edge u -> 0: H -> 5/6, so Im M_1 -> pi^3 |t|/1152 (%.8f)"%H(1-1e-9),abs(H(1-1e-9)-5/6)<1e-7)
q,w=pan(np.r_[.5,.7,.9,1-np.geomspace(1e-2,1e-9,8),1]); om=2*c1*(w*(q-.5)*np.array([H(s) for s in q])).sum(); ex=pi**2*(3*pi**2-29)/3456
check("average with weight x: %.12f, exact pi^2(3 pi^2-29)/3456 = %.12f"%(om,ex),abs(om-ex)<1e-10)
r=pi*c1*v.max()/4; check("largest Im M_1/(4/|t|^3) at |t| = 1: %.6f = 1/%.1f (exact limit pi^3/4608)"%(r,1/r),abs(r-pi**3/4608)<1e-8)
ctl.append(abs(h-Q).max()>.01); print("control, must fail: the value at s+i0, u+i0 is not H (largest difference %.3g)   %s"%(abs(h-Q).max(),"fails" if ctl[-1] else "HOLDS"))
ctl.append(abs(om-.00174)>1e-7); print("control, must fail: 0.00174 in place of the exact average   %s"%("fails" if ctl[-1] else "HOLDS"))
print("RESULT: %d of %d checks agree; %d of %d controls fail as they must"%(sum(ok),len(ok),sum(ctl),len(ctl)))
