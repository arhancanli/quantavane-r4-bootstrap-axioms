# Copyright (c) 2026 Arhan Canli (Quantavane). MIT License.
# EXACT CHECK of the constants of Theorems 10, 11, 12 and Corollaries 13, 14: rational arithmetic (fractions), with rational lower and upper bounds for pi and
# ln 2.  Every inequality below is decided exactly; nothing is rounded.  Standard library only.          usage: python3 lower_constants_exact.py
from fractions import Fraction as F
from math import gcd
ok=[]; ctl=[]
def check(name,v): ok.append(bool(v)); print("%-124s %s"%(name,"ok" if v else "FAIL"))
def control(name,v): ctl.append(not v); print("%-124s %s"%("control, must be rejected: "+name,"rejected" if not v else "NOT REJECTED"))
# polynomials = lists of coefficients
def mul(a,b):
    r=[F(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): r[i+j]+=x*y
    return r
def add(a,b,c=1):
    n=max(len(a),len(b)); return [(a[i] if i<len(a) else 0)+c*(b[i] if i<len(b) else 0) for i in range(n)]
def strip(a):
    a=list(a)
    while a and a[-1]==0: a.pop()
    return a
ev=lambda a,x: sum(c*x**i for i,c in enumerate(a)); der=lambda a:[i*c for i,c in enumerate(a)][1:]; integ=lambda a: sum(c/(i+1) for i,c in enumerate(a))
# pi (Machin) and ln 2 with error bounds
def atan_inv(n,N=40): s=sum(F((-1)**k,(2*k+1)*n**(2*k+1)) for k in range(N)); e=F(1,(2*N+1)*n**(2*N+1)); return s-e,s+e
a5,a239=atan_inv(5),atan_inv(239); short=lambda lo,hi:(F(int(lo*10**30),10**30),F(int(hi*10**30)+1,10**30))
piL,piU=short(16*a5[0]-4*a239[1],16*a5[1]-4*a239[0]); s=sum(F(1,k*2**k) for k in range(1,120)); L2l,L2u=short(s,s+F(1,2**119)); s=0
print("pi in [%.15f, %.15f], ln 2 in [%.15f, %.15f]"%(piL,piU,L2l,L2u))
# powers of e^{i theta} in terms of c = cos, and S = sin^2 = 1-c^2:  Re e^{i m theta} = T_m(c), Im e^{i m theta} = sin(theta) U_{m-1}(c)
def cheb(m):                                                                    # T_m, U_{m-1}
    T=[[F(1)],[F(0),F(1)]]; U=[[F(0)],[F(1)],[F(0),F(2)]]
    while len(T)<=m: T.append(add([F(0)]+[2*x for x in T[-1]],T[-2],-1))
    while len(U)<=m: U.append(add([F(0)]+[2*x for x in U[-1]],U[-2],-1))
    return T[m],U[m]
SIN2=[F(1),F(0),F(-1)]
def kernel(k):
    """k = {power: coefficient}.  Returns Re k, V with Im k = 2 sin^3 V, pi^2 j, kbar = (a,b) meaning a + b ln 2."""
    re,im=[F(0)],[F(0)]
    for m,c in k.items(): T,U=cheb(m); re=add(re,[c*x for x in T]); im=add(im,[c*x for x in U])
    V=[F(0)]*len(im); r=strip(im)                                                 # exact division of Im k / sin by 2(1-c^2)
    while len(r)>=3: d=len(r)-3; V[d]=r[-1]/F(-2); r=strip(add(r,mul([F(0)]*d+[V[d]],[2*x for x in SIN2]),-1))
    V=strip(V) if not r else None
    j=integ(mul(mul(mul([F(1),F(1)],[F(1),F(1)]),mul([F(1),F(1)],[F(1),F(1)])),mul(V,V))) if V is not None else None
    def xi(m):                                                                   # int_0^1 w^m dxi = 1-2m int_0^1 w^m/(1+w^2) dw, m odd
        a,b,i=F(0),F(1,2),1                                                      # int w/(1+w^2) = (ln 2)/2;  I_{i+2} = 1/(i+1) - I_i
        while i<m: a,b=F(1,i+1)-a,-b; i+=2
        return 1-2*m*a,-2*m*b
    kb=(sum(c*xi(m)[0] for m,c in k.items()),sum(c*xi(m)[1] for m,c in k.items())); return strip(re),V,j,kb
def supP(re,N=40000):                                                             # sup (1+1/c)|Re k| on (0,1], exact values at N+1 points plus a Lipschitz bound
    P=mul([F(1),F(1)],re[1:]); den=1
    for x in P: den=den*x.denominator//gcd(den,x.denominator)
    q=[int(x*den) for x in P]; n=len(q)-1; m=max(abs(sum(q[i]*k**i*N**(n-i) for i in range(n+1))) for k in range(N+1))
    lip=sum(abs(i*x) for i,x in enumerate(P)); return F(m,den*N**n),F(m,den*N**n)+lip/(2*N)
def certify(A0,c0,w,p4,Q2,K=0,n=600):
    """If alpha >= c0 int_0^Q2 [1 - w - K T^4 - p4 alpha T^3]_+^2 dT, then alpha >= A0: the right side decreases in alpha, so it is enough that at alpha = A0
    it is >= A0. The integrand decreases in T, so right end points give a lower bound."""
    h=F(Q2)/n; s=F(0)
    for i in range(1,n+1):
        T=F(int(i*h*10**6)+1,10**6); f=1-w-K*T**4-p4*A0*T**3
        if f<=0: break
        s+=F(int(f*f*10**12),10**12)
    return c0*s*h>=A0
one=lambda k:sum(k.values())==1 and sum(m*c for m,c in k.items())==0
# ---- Theorem 10
k1={1:F(24,14),3:F(-13,14),5:F(3,14)}; re,V,j,kb=kernel(k1)
check("Theorem 10: k(1) = 1, k'(1) = 0; 14 k' = 3(5w^2-8)(w^2-1), so k increases on [0,1]",one(k1) and [14*c for c in der([0,k1[1],0,k1[3],0,k1[5]])]==mul([F(-24),0,F(15)],[F(-1),0,F(1)]))
check("Im k = 2 sin^3 (10-12c^2)/7,  Re k = c(39-56c^2+24c^4)/7",V==[F(10,7),0,F(-12,7)] and re==[0,F(39,7),0,F(-8),0,F(24,7)])
check("pi^2 j = 5388/1715;  768*5388 = 4137984;  kbar = (121-156 ln 2)/28",j==F(5388,1715) and 768*5388==4137984 and kb==(F(121,28),F(-156,28)))
c0=F(1715,4137984)*piL**4; gU=2*(kb[0]+kb[1]*L2l)/piL; gL=2*(kb[0]+kb[1]*L2u)/piU; lo,hi=supP(re)
check("c_0 >= 0.040371,  0.29259 < g < 0.29260,  6.358 < p < 6.36",c0>=F(40371,10**6) and gL>F(29259,10**5) and gU<F(2926,10**4) and F(6358,1000)<lo<=hi<F(636,100))
def poly(R,p4,c): return c*R*R/(1+c*2*R*p4/4)                                      # uses [R-y]_+^2 >= R^2-2Ry
b1=poly(1-gU,F(159,100),c0); check("kappa = 1, Q <= 1: alpha >= %.6f Q^2, so >= 0.01975 Q^2, and 51*0.01975 > 1"%b1,b1>=F(1975,10**5) and 51*F(1975,10**5)>1)
b2=poly(1-gU/10,F(159,100),c0); check("kappa = 0.1, Q = 1: alpha >= %.6f, so >= 0.0368"%b2,b2>=F(368,10**4))
check("k <= x/a:  (24-13v+3v^2)(1+v)-28 = (v-1)^2(3v-4)",add(mul([24,-13,3],[1,1]),[28],-1)==mul(mul([-1,1],[-1,1]),[-4,3]))
# ---- Theorem 11
k2={1:F(1),3:F(1,2),5:F(-1,2)}; re2,V2,j2,kb2=kernel(k2); d0=F(1,768)/j2*piL**4; g2=2*(kb2[0]+kb2[1]*L2u)/piL; lo2,hi2=supP(re2)
check("Theorem 11: k(1) = 1, k'(1) = 0, k(i) = 0;  Im k = 8 sin^3 c^2;  Re k = c(-3+12c^2-8c^4)",one(k2) and k2[1]-k2[3]+k2[5]==0 and strip(V2)==[0,0,4] and re2==[0,-3,0,12,0,-8])
check("pi^2 j = 11768/315,  kbar = 3 ln 2 - 7/4,  constant >= 0.003395,  (2/pi)kbar < 0.2098,  p < 3.172",j2==F(11768,315) and kb2==(F(-7,4),3) and d0>=F(3395,10**6) and g2<F(2098,10**4) and hi2<F(3172,1000))
b3=poly(1-g2,F(793,1000),d0); check("kappa = Q = 1: alpha >= %.6f, so >= 0.0021"%b3,b3>=F(21,10**4))
# ---- Theorem 12
v=F(185,100); J=4*(v*v/18+1/(4*v**4)+1/(2*v*v)); check("Theorem 12: pi^2 j_n <= 1.431 N^4 with the split at theta = 1.85/N",J<=F(1431,1000))
good=True
for N in range(4,61,2):
    n=N-1; _,_,jn,kbn=kernel({n:F(n+2,2),n+2:F(-n,2)}) if N<=22 else (0,0,0,(0,0)); e=F(1,10**30)
    if N<=22: good&=jn<=F(1431,1000)*N**4 and kbn[0]+max(kbn[1]*L2l,kbn[1]*L2u)<=F(3,N*N-4)
    q=piL**4/(768*F(1431,1000)*N**4); good&=q/4/(1+q*(N*N+1)/8)>=F(221,10**4)/N**4
check("exact j_n and kbar_n for N = 4,...,22 obey the bounds used; alpha >= 0.0221 Q^2/N^4 for N = 4,...,60",good)
check("N <= 4 sqrt(kappa): kappa > pi >= 9/4 for N = 6;  kappa > 8 pi/3 and 8 pi/3 (16-12/pi)^2 >= 16^2 beyond;  0.0221/256 >= 8*10^-5",piL>=F(9,4) and 8*piL/3*(16-12/piL)**2>=256 and F(221,10**4)/256>=F(8,10**5))
# ---- Corollary 14
w1U=piU**2*(3*piU**2-29)/3456; w1L=piL**2*(3*piL**2-29)/3456; check("one loop: pi^2(3 pi^2-29)/3456 lies in (0.0017386, 0.0017387)",F(17386,10**7)<w1L<=w1U<F(17387,10**7))
for K,A in ((100,F(41,1000)),(1000,F(24,1000)),(10**4,F(139,10**4)),(10**6,F(44,10**4))):
    Q2=F(int((4.897*K**-.25)*10**4),10**4); check("Corollary 14: window <= %d times one loop up to |t| = %.4f gives alpha >= %.4f"%(K,Q2,A),certify(A,c0,0,F(159,100),Q2,K*w1U))
# ---- controls
control("alpha >= 0.0199 for kappa = Q = 1",b1>=F(199,10**4)); control("alpha >= 0.0022 in Theorem 11",b3>=F(22,10**4)); control("p <= 6.35",hi<=F(635,100))
control("k = w satisfies k(1) = 1 and k'(1) = 0",one({1:F(1)})); control("alpha >= 0.043 for K = 100",certify(F(43,1000),c0,0,F(159,100),F(3,2),100*w1U))
control("kernel of Theorem 10 with weak growth (k(i) = 0 fails)",k1[1]-k1[3]+k1[5]==0)
print("RESULT: %d of %d exact checks hold; %d of %d false statements rejected"%(sum(ok),len(ok),sum(ctl),len(ctl)))
