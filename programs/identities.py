# Copyright (c) 2026 Arhan Canli (Quantavane). MIT License.
# NUMERICAL CHECK of the exact statements used in the paper (they are proved there): Lemma 1, the one-loop absorption against the published formula,
# formula (3) for Theta, alpha by the forward sum rule, the constants of Section 6.      usage: python3 identities.py
import numpy as np, math
from numpy.polynomial.legendre import leggauss
x0,w0=leggauss(24); c1=math.pi**2/960; CG=math.pi**3/12288; ok=[]
def pan(ed):
    ed=np.asarray(ed,float); d=np.diff(ed)/2; m=(ed[1:]+ed[:-1])/2; return (m[:,None]+d[:,None]*x0).ravel(),(d[:,None]*w0).ravel()
def check(name,a,b,tol): ok.append(abs(a-b)<=tol*abs(b)); print("%-62s %.12g   %.12g   %s"%(name,a,b,"ok" if ok[-1] else "FAIL"))
th,wt=pan([0,.02,.08,.25,.6,1.1,math.pi/2]); x=np.cos(th); W=2*wt*np.sin(th)**7; G=[np.ones_like(x),x]
for l in range(1,20): G.append(((2*l+7)*x*G[l]-l*G[l-1])/(l+7))
Lam=lambda l: math.prod(range(l+1,l+7))
for l in (0,2,6,10): check("Lemma 1(ii): [1/y]_%d = 768/Lambda"%l,(W*G[l]/np.sin(th)**2).sum(),768/Lam(l),1e-8)
for l in (0,2,6,20):
    w,ww=pan(np.r_[0,np.geomspace(1e-5,1,20)]); ta,wa=pan(np.r_[0,np.geomspace(1e-6,1e9,90)])
    q=384*math.factorial(l)/math.factorial(l+3)*np.array([(ww*np.exp((l+3)*np.log(w*(1-w))-(l+1)*np.log(t+w))).sum() for t in ta])
    check("Lemma 1(iii), l=%d"%l,(wa*ta**2/(1+ta)**3*q).sum(),92160/Lam(l)**2,1e-6)
r,wr=pan(np.linspace(0,9,30))
for o in (.3,2.,5.): check("formula (3): Im Theta(-i w), w=%g"%o,(wr*2*r*np.exp(-r*r)*np.sin(o*r)).sum(),math.sqrt(math.pi)/2*o*math.exp(-o*o/4),1e-9)
tp,wp=pan(np.r_[0,np.geomspace(1e-7,1e7,90)])
for c in (.0,.4,-.8,.99):       # Im M_1 at s=1 against Im f_1/(stu) of arXiv 2102.02847, formula (B10)
    s=1.; t=-s/2*(1-c); u=-s-t; a=math.pi*c1*(wp*(s*tp)**2/(s+tp)**3*(1/(tp-t)+1/(tp-u))).sum()
    b=math.pi**3*s**3/(7680*t*t*u*u)*(-s*t*u*(s*s+7*(t-u)**2)+8*t**5*math.log(-t/s)+8*u**5*math.log(-u/s))/(s*t*u); check("Im M_1 at cos(theta)=%g, published one-loop formula"%c,a,b,1e-6)
B,Rm=1e7,60.; Xi=lambda r: np.where(r<Rm,(1+B*r)*np.clip(1-(r/Rm)**2,0,None)**4,0); r,w=pan(np.linspace(0,Rm,9)); al=c1/2*(w*Xi(r)).sum()
Ss,ws=pan(np.r_[0,np.geomspace(1e-6,Rm,40)]); I=0
for s,q in zip(Ss,ws):
    t,v=pan(np.r_[0,np.geomspace(1e-7,1,25)]); t=t*(Rm-s); v=v*(Rm-s); I+=q/s*math.pi*c1*(v*(s*t)**2/(s+t)**3*Xi(s+t)*(1/t+1/(t+s))).sum()
check("alpha*nu0: forward sum rule of the second term, formula",2/math.pi*I,al,1e-6)
sh=[(2*l+7)/Lam(l) for l in range(0,400,2)]; check("spin 0 share of the one-loop forward absorption = 14/15",sh[0]/sum(sh),14/15,1e-6)
check("tree_0 = 2 at s = (5760/pi^3)^(1/4)",math.pi**3/4*3.69185**4/720,2,1e-4)
print("RESULT: %d of %d checks agree"%(sum(ok),len(ok)))
