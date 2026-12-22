# Copyright (c) 2026 Arhan Canli (Quantavane). MIT License.
# NUMERICAL ILLUSTRATION, not part of the proof.  The amplitude of the paper in its two scaling limits nu0 -> infinity, n -> infinity.
# Limit 1: sigma = s*nu0 fixed.  a_l = a1 (real, first order) + a2 (second order).  Unitarity becomes r = 2 Im a2/a1^2 >= 1.
# Limit 2: s/nu0^3 fixed.  Only the first term of the amplitude matters.  Unitarity is R = 2 Im a/|a|^2 >= 1.
# Xi(r) = (1+B r)(1-r^2/Rm^2)^4 on [0,Rm].     usage: python3 unitarity_limits.py [L B Rm kappa sigma_c delta]
import numpy as np, sys, math
from scipy.special import wofz, expn, jv
from numpy.polynomial.legendre import leggauss
L,B,Rm,kap,sc,de=map(float,sys.argv[1:7]) if len(sys.argv)>6 else (400.,1e7,60.,.005,1e20,.2)
CG=math.pi**3/12288; c1=math.pi**2/960; SP=math.sqrt(math.pi)/2
X20,W20=leggauss(20); X12,W12=leggauss(12)
H=.5*np.arange(-13,14)*de; GH=np.exp(-H**2/2/de**2); GH=GH/GH.sum(); EH=np.exp(H)      # Gaussian average over h
def pan(ed,x,w):
    ed=np.asarray(ed); d=np.diff(ed)/2; m=(ed[1:]+ed[:-1])/2
    return (m[:,None]+d[:,None]*x).ravel(),(d[:,None]*w).ravel()
def Th(z):                                                 # Theta(z); asymptotic series for |z| > 40
    z=np.asarray(z,complex); big=abs(z)>40; w=np.where(big,1,z); q=np.where(big,z,1)**-2.
    return np.where(big,2*q-12*q*q+120*q**3-1680*q**4,1-SP*w*wofz(1j*w/2))
r6=math.sqrt(.6); NI=np.array([(1-r6)/2,.5,(1+r6)/2]); WI=np.array([5/18,4/9,5/18])
Psi=lambda X: sum(w*n**-3*np.exp(-n*X) for w,n in zip(WI,NI))+expn(3,X)
Phi=lambda X: sum(w*np.exp(-n*X) for w,n in zip(WI,NI))+np.exp(-X)/X                 # int d(measure) e^{-nu X}
av=lambda f,X: (GH*f(X[:,None]*EH)).sum(1)
av1=lambda f,X: (GH*EH*f(X[:,None]*EH)).sum(1)
Xi=lambda r: np.where(r<Rm,(1+B*r)*np.clip(1-(r/Rm)**2,0,None)**4,0.)
def N(s,y):                      # nu0*N as a function of sigma and y, complex
    ed=np.r_[0,np.geomspace(1e-5*min(s,1),Rm*.999,26),Rm]; tp,wt=pan(ed,X12,W12); A=np.zeros(len(tp),complex)
    for i,t in enumerate(tp):
        La=Rm-t; e=np.r_[0,np.geomspace(1e-5*min(s,t,La),La,22)]
        if s<La: e=np.unique(np.r_[e,s,s*.8,min(s*1.2,(s+La)/2)])
        sp,ws=pan(e,X12,W12); b=lambda q: q*q/(q+t)**3*Xi(q+t); bs=b(sp)
        if s<La: b0=float(b(np.array(s))); v=(ws*(bs-b0)/(sp-s)).sum()+b0*math.log((La-s)/s)+1j*math.pi*b0
        else: v=(ws*bs/(sp-s)).sum()
        A[i]=c1*t*t*(v+(ws*bs/(sp+s+t)).sum())
    c=wt*A*(2*tp+s); return np.concatenate([(c/(tp*(tp+s)+s*s*q[:,None]/4)).sum(1) for q in np.array_split(y,len(y)//1500+1)])
BE=(0,.3,.6,1,1.5,2,2.5,3,4,5)                               # l/sqrt(sigma) sampled at high energy
def run(s):
    if s<3e3:                                              # exact projection on Gegenbauer polynomials
        lm=int(min(14+4*math.sqrt(s),160)); lo=min(1.,3/math.sqrt(s)); ed=[0]+[lo*q for q in (.01,.05,.15,.35,.7,1.1)]
        while ed[-1]<math.pi/2: ed.append(ed[-1]+min(.3*ed[-1],10/lm))
        ed[-1]=math.pi/2
    else:                                                  # small angles, u = sqrt(sigma)*theta, panels that resolve the oscillation
        ed=np.r_[0,.01,.05,.15,.35,.7,np.arange(1.2,2*math.sqrt(40*math.exp(6.5*de)/kap),.7)]/math.sqrt(s)
    th,w=pan(ed,X20,W20); y=np.sin(th)**2; E=s*np.sqrt(1-y/4); X=s*y/(4-y); W=2*w*np.sin(th)**7*CG*s**7
    hc=av1(lambda e:(1-Th(-1j*e))**4,E[:1] if s>=3e3 else E).real
    f1=av1(Phi,X)/E**2; fII=L*SP/E*hc*av1(Psi,X)
    fP=(N(s,y)*av(lambda v:(1+v)*np.exp(-v),kap*X)*av(lambda e:1-(1-Th(-1j*e))**2,(E[:1] if s>=3e3 else E)/sc)).imag
    if s<3e3:
        out=[]; x=np.cos(th); p0,p1=np.ones_like(x),x
        for l in range(lm+1):
            if l%2==0: out.append((l,p0))
            p0,p1=p1,((2*l+9)*x*p1-(l+1)*p0)/(l+8)
    else: out=[(be*math.sqrt(s),np.where(be*math.sqrt(s)*th<.05,1-(be*math.sqrt(s)*th)**2/16,48*jv(3,be*math.sqrt(s)*th)/np.maximum(be*math.sqrt(s)*th,1e-9)**3)) for be in BE]
    R=[]
    for l,G in out:                       # keep the partial waves that double precision resolves
        a1=(W*G*f1).sum(); g=fII+fP; a2=(W*G*g).sum(); noise=3e-15*(abs(W*G)*(abs(fII)+abs(fP))).sum(); n1=3e-15*(abs(W*G*f1)).sum()
        if abs(a2)>30*noise and abs(a1)>30*n1: R.append((2*a2/a1**2,l,2*(W*G*fII).sum()/a1**2))
    m=min(R); return m,min(q[2] for q in R),len(R)
def limit2():
    K=math.pi**3/8; z,wz=pan(np.linspace(0,30,61),X12,W12); nu=np.r_[NI,np.exp(z)]; wn=np.r_[WI/NI,wz]; best=(9e9,)
    for w0 in np.logspace(-4,9,79):
        om=w0/nu**3; h=om*(GH*Th(-1j*om[:,None]*EH)).sum(1)
        for vl in np.r_[0,np.logspace(-2,4,40)]:
            I=(wn*h*(GH*EH**-3*np.exp(-vl/nu[:,None]/EH)).sum(1)).sum()*K; best=min(best,(2*I.imag/abs(I)**2,w0,vl))
    return best
if __name__=="__main__":
    q,w=pan(np.linspace(0,Rm,9),X12,W12)
    print("L=%g B=%g Rm=%g kappa=%g sigma_c=%g delta=%g:  alpha = %.4g/nu0"%(L,B,Rm,kap,sc,de,c1/2*(w*Xi(q)).sum()))
    b=limit2(); print("limit 2: min R = %.5f*L = %.3f at L s/nu0^3 = %.3g, l^2/(s nu0) = %.3g"%(b[0],b[0]*L,b[1],b[2]))
    bad=9e9; S=np.r_[np.geomspace(1e-3,.3,6),np.geomspace(.5,150,20),np.geomspace(300,3e2*sc,24)]
    for s in S:
        (r,l,r2),f,k=run(float(s)); bad=min(bad,r); print("limit 1: s*nu0=%-9.3g min r=%-10.4g at l=%-9.3g first term alone: min %-10.3g partial waves: %d"%(s,r,l,f,k))
    print("RESULT: limit 1: smallest r = %.4g on %d energies; limit 2: smallest R = %.4g; both must be >= 1: %s"%(bad,len(S),b[0]*L,"YES" if min(bad,b[0]*L)>=1 else "NO"))
