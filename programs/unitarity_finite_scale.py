# Copyright (c) 2026 Arhan Canli (Quantavane). MIT License.
# NUMERICAL ILLUSTRATION, not part of the proof.  Partial waves of the complete amplitude of the paper (n = infinity) at a FINITE value of nu0, all terms
# added, no expansion.  Written independently of unitarity_limits.py; numpy only.  R = 2 Im a/|a|^2, unitarity is R >= 1.
# sigma = s*nu0.  Below sigma = 10^4 the amplitude is projected on Gegenbauer polynomials; above, the small-angle limit is used with exact Gaussian transforms.
#   usage: python3 unitarity_finite_scale.py low|high [nu0 L B Rm kappa sigma_c delta]
import numpy as np, math, sys
from numpy.polynomial.legendre import leggauss
mode=sys.argv[1] if len(sys.argv)>1 else "low"
n0,L,B,Rm,kap,sc,de=map(float,sys.argv[2:9]) if len(sys.argv)>8 else (1e9,400.,1e7,60.,.005,1e20,.2)
sp=math.sqrt(math.pi); CG=math.pi**3/12288; c1=math.pi**2/960
H=.5*np.arange(-12,13)*de; GH=np.exp(-(H/de)**2/2); GH=GH/GH.sum(); EH=np.exp(H)      # Gaussian average over ln E and ln X
xg,wg=leggauss(16)
def pan(ed):
    ed=np.asarray(ed,float); d=np.diff(ed)/2; m=(ed[1:]+ed[:-1])/2; return (m[:,None]+d[:,None]*xg).ravel(),(d[:,None]*wg).ravel()
# Theta by Weideman's rational w(z) (|z|<12) and the asymptotic series
NW=44; Lw=math.sqrt(NW/math.sqrt(2)); k=np.arange(-2*NW+1,2*NW); th=k*math.pi/(2*NW); tt=Lw*np.tan(th/2); ff=np.r_[0,np.exp(-tt**2)*(Lw**2+tt**2)]
aw=np.real(np.fft.fft(np.fft.fftshift(ff)))/(4*NW); aw=np.flipud(aw[1:NW+1])
def wof(z): Z=(Lw+1j*z)/(Lw-1j*z); return 2*np.polyval(aw,Z)/(Lw-1j*z)**2+(1/sp)/(Lw-1j*z)
def OM(z,theta=False):                       # 1-Theta, or Theta itself (without cancellation at large z)
    z=np.asarray(z,complex); big=abs(z)>12; o=np.empty_like(z); zs=z[~big]; o[~big]=sp/2*zs*wof(.5j*zs)
    zb=z[big]
    if zb.size:
        q=1/zb**2; s=0*q; term=2*q
        for j in range(18): s=s+term; term=term*(-(2*j+3)*(2*j+2)/(j+1.))*q
        o[big]=s+1j*sp/2*(1j*zb).real*np.exp(-np.minimum((1j*zb).real**2,2800)/4)*(abs(zb.real)<1e-6*abs(zb))
    if theta: o[~big]=1-o[~big]
    else: o[big]=1-o[big]
    return o
r6=math.sqrt(.6); NI=np.array([(1-r6)/2,.5,(1+r6)/2]); WI=np.array([5,8,5])/18
def meas(zmax): e,w=pan(np.arange(0,zmax+.5,.5)); return np.r_[NI,np.exp(e)],np.r_[WI,w*np.exp(e)]     # nu/nu0
Xi=lambda r: np.where(r<Rm,(1+B*r)*np.clip(1-(r/Rm)**2,0,None)**4,0.)
def Acal(s,tps):                             # int rho(s',t')[1/(s'-s-i0)+1/(s'+s+t')] ds', PV by symmetric pairing
    out=np.zeros(len(tps),complex)
    for i,t in enumerate(tps):
        top=Rm-t
        if top<=0: continue
        b=lambda q: q*q*Xi(q+t)/(q+t)**3
        lo=min(s,t,top)*1e-4
        if s<top:
            d=min(s,top-s); v,wv=pan(d*np.r_[0,.25,.5,.75,.9,.97,1]); val=(wv*(b(s+v)-b(s-v))/v).sum()+1j*math.pi*b(np.array(s))
            if s>d*1.0000001: q,wq=pan(np.r_[0,np.geomspace(min(lo,(s-d)/4),s-d,16)]); val+=(wq*b(q)/(q-s)).sum()
            if s+d<top*.9999999: q,wq=pan(np.linspace(0,1,7)); q=(s+d)*(top/(s+d))**q; wq=wq*q*math.log(top/(s+d)); val+=(wq*b(q)/(q-s)).sum()
        else: q,wq=pan(top*np.r_[0,np.geomspace(1e-5,.5,12),.75,.9,1]); val=(wq*b(q)/(q-s)).sum()
        q,wq=pan(top*np.r_[0,np.geomspace(1e-6,1,18)]); val+=(wq*b(q)/(q+s+t)).sum(); out[i]=c1*t*t*val
    return out
gg=lambda v: sum(g*(1+v*e)*np.exp(-v*e) for g,e in zip(GH,EH))
pole=lambda v: np.where(v<.3,-phis(v),sum(b*np.exp(-a*v) for a,b in zip(NI,WI))+np.exp(-v)/v-1/v)    # int d(measure) e^{-nu X} - 1/X
chi=lambda z: sum(g*(1-OM(z*e)**2) for g,e in zip(GH,EH))
lam=lambda l: math.prod([float(l+j) for j in range(1,7)])
tree=lambda s,l: math.pi**3/4*s**4/lam(l)
def direct(sg,ls):
    s=sg/n0; m=min(1,1/math.sqrt(sg)); ed=[0]+[m*q for q in (.02,.1,.25,.5,.8)]
    while ed[-1]<math.pi/2: ed.append(ed[-1]+min(ed[-1]*.3,.14 if sg<300 else .06))
    ed[-1]=math.pi/2; h,w=pan(ed); y=np.sin(h)**2; x=np.cos(h); W=2*w*np.sin(h)**7*CG*s**7
    E=s*np.sqrt(1-y/4); v=sg*y/(4-y); nu,wn=meas(16+max(0,math.log((L*s)**(1/3)/n0)))
    fF=np.zeros(len(y),complex); hE=[(g,e,OM(-1j*n0*E*e)**4) for g,e in zip(GH,EH)]      # first term minus 1/(stu); the exact tree is added below
    for a,b in zip(nu,wn):
        if a*v.min()<700: fF-=b*sum(g*e*np.exp(-a*v*e) for g,e in zip(GH,EH))*sum(g*OM(-1j*L*(a*n0)**-3*E*e*cc) for g,e,cc in hE)
    fF=(fF+sum(g*e*pole(v*e) for g,e in zip(GH,EH)))*n0/E**2
    tp,wt=pan(np.r_[0,np.geomspace(1e-5*min(sg,1),Rm*.98,20),Rm]); A=Acal(sg,tp); Nh=((wt*A*(2*tp+sg))[None,:]/(tp*(tp+sg)+sg*sg*y[:,None]/4)).sum(1)
    fN=Nh*gg(kap*v)*chi(-1j*n0*E/sc)/n0; f=fF+fN; res=[]; p0,p1=np.ones_like(x),x
    for l in range(max(ls)+1):
        if l in ls: a=tree(s,l)+(W*p0*f.real).sum()+1j*(W*p0*f.imag).sum(); res.append((l,2*a.imag/abs(a)**2,2*(W*p0*fF.imag).sum()/abs(a)**2,2e-15*(abs(W*p0)*(abs(fF.imag)+abs(fN.imag))).sum()/abs(a.imag)))
        p0,p1=p1,((2*l+9)*x*p1-(l+1)*p0)/(l+8)
    return res
def bess(sg,betas):                          # l=sqrt(beta*sigma); small-angle limit. C_G s^7 [exp(-mu xi)]_l = (pi^3/8) s^3 nu0^-4 mu^-4 exp(-beta/mu), xi=sigma y/4
    s=sg/n0; nu,wn=meas(14+max(0,math.log((L*s)**(1/3)/n0))+math.log(1+max(betas))); om=sum(g*OM(-1j*L*s*e*(nu*n0)**-3,True) for g,e in zip(GH,EH)); K=math.pi**3/8; ch=complex(chi(np.array([-1j*sg/sc]))[0]); res=[]
    for be in betas:           # N: 1/(t'+xi)=int e^{-lam(t'+xi)} dlam and (1+kap xi)e^{-mu xi}=(1-kap d/dmu)e^{-mu xi}; no cancellation at large beta
        aF=K*s*n0**-3*(wn*nu**-4.*sum(g*e**-3*np.exp(-be/(nu*e)) for g,e in zip(GH,EH))*om).sum()
        aN=-K*s**3*n0**-5/sg**2*ch*sum(g*(WL*MT*(kap*e+LA)**-4*np.exp(-be/(kap*e+LA))*(1+4*kap*e/(kap*e+LA)-kap*e*be/(kap*e+LA)**2)).sum() for g,e in zip(GH,EH))
        a=aF+aN; res.append((be,2*a.imag/abs(a)**2,2*aF.imag/abs(a)**2,2*aN.imag/abs(a)**2))
    return res
def moments():
    tp,wt=pan(np.r_[0,np.geomspace(1e-8,1,30)*Rm]); m=np.zeros(len(tp))
    for i,t in enumerate(tp): q,wq=pan((Rm-t)*np.r_[0,np.geomspace(1e-7,1,18)]); m[i]=c1*t*t*(wq*q*q*(2*q+t)*Xi(q+t)/(q+t)**3).sum()
    la,wl=pan(np.r_[0,np.geomspace(1e-5,1e8,80)]); return la,wl,np.array([(wt*m*np.exp(-x*tp)).sum() for x in la])
def phis(X): return sum((-1)**k/math.factorial(k)*X**k*((WI*NI**k).sum()-1/(k+1)) for k in range(6,16))*(-1)
al=(lambda r,w:(w*Xi(r)).sum())(*pan(np.linspace(0,Rm,9)))*c1/2/n0; allm=9e99
print("nu0=%g L=%g B=%g Rm=%g kappa=%g sigma_c=%g delta=%g:  alpha = %.4g"%(n0,L,B,Rm,kap,sc,de,al))
if mode=="low":
    for sg in [1e-8,1e-6,1e-4,1e-3,1e-2,.1,.5,1.,1.4,2.7,4.5,8,15,28,45,61,90,140,300,1000,3000,1e4]:
        lm=int(min(12+3*math.sqrt(sg),150)); lm-=lm%2; d=[r for r in direct(sg,set(range(0,lm+1,2))) if r[3]<.05]; m=min(d,key=lambda r:r[1]); f=min(d,key=lambda r:r[2]); allm=min(allm,m[1])
        print("sigma=%-8.4g min R=%-10.4g at l=%-3d (first term alone %-9.3g; %d partial waves, l<=%d)"%(sg,m[1],m[0],f[2],len(d),d[-1][0]),flush=True)
else:
    LA,WL,MT=moments(); bs=np.r_[0,np.geomspace(.01,1e12,170)]
    for sg in np.r_[1e4,1e8,1e12,1e16,1e18,1e20,1e22,(n0**4/L)*np.geomspace(1e-6,1e14,41)]:
        r=bess(sg,bs); m=min(r,key=lambda q:q[1]); allm=min(allm,m[1]); print("sigma=%-9.3g L s/nu0^3=%-9.2g min R=%-9.4g at l^2/sigma=%.3g; R(l=0)=%.4g, R(l->inf)=%.4g"%(sg,L*sg/n0**4,m[1],m[0],r[0][1],r[-1][1]),flush=True)
print("RESULT: smallest R = %.4f, must be >= 1: %s"%(allm,"YES" if allm>=1 else "NO"))
