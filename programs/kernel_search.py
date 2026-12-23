# Copyright (c) 2026 Arhan Canli (Quantavane). MIT License.
# NUMERICAL ILLUSTRATION, not part of the proofs: how much the constant of Theorem 10 grows with a better kernel.  Kernels k = v_1 k_1 + v_3 k_3 + v_5 k_5 + v_7 k_7,
# k_n = ((n+2)w^n - n w^{n+2})/2, and the exchange t <-> u inside the Cauchy-Schwarz step: at fixed s the momentum transfers T and u = s-T give the same |stu M|,
# so the two kernels nu_T and nu_u are added before squaring ("folded").  Floating point, local optimiser (scipy).       usage: python3 kernel_search.py
import numpy as np
from scipy.optimize import minimize
pi=np.pi; ns=[1,3,5,7]; m=len(ns); g,wg=np.polynomial.legendre.leggauss(120); g=(g+1)/2; wg=wg/2; Nn=np.array(ns)+1
imk=lambda c:(lambda h:np.array([np.cos(h)*np.sin(q*h)-q*np.sin(h)*np.cos(q*h) for q in Nn]))(np.arccos(np.clip(c,-1,1)))
rek=lambda c:(lambda h:np.array([np.cos(h)*np.cos(q*h)+q*np.sin(h)*np.sin(q*h) for q in Nn]))(np.arccos(c))
A=np.zeros((m,m)); B=np.zeros((m,m)); add=lambda M,w,I,J:M.__iadd__((w*I)@J.T)      # quadratic forms for 0 < T < 1, folded (A) and unfolded (B)
for x,wx in zip(g,wg):                                                              # u > 1: only one of the two points has momentum transfer below 1
    T=x*x; u=1/g; s=T+u; I=imk(T/(T+2*u)); w=2*x*wx*wg*u*u*(T/pi/(s*u))**2*s**3/(8*T*u); add(A,w/2,I,I); add(B,w,I,I)
for u,wu in zip(g,wg):                                                              # T < u < 1: both points
    T=u*g*g; w=2*u*g*wg*wu; s=T+u; W=8*T*u/s**3; K1=imk(T/(T+2*u))*T/pi/(s*u); K2=imk(u/(u+2*T))*u/pi/(s*T); S=K1+K2
    add(A,w/(2*W),S,S); add(B,w/W,K1,K1); add(B,w/W,K2,K2)
kb=np.array([(((n+2)*g**n-n*g**(n+2))/2*2*(1-g*g)/(1+g*g)**2*wg).sum() for n in ns]); cg=np.linspace(1e-4,1,60); R=((1+1/cg)*rek(cg)).T
def best(M,kap,Q2,al):                                                              # minimise v.M.v with average of 1 - window - p alpha T^3/4 equal to 1
    L=1-2*kap/pi*kb; e=al*Q2**3/16
    cons=[{'type':'eq','fun':lambda z:L@z[:m]-e*z[m]-1,'jac':lambda z:np.append(L,-e)}]+[{'type':'ineq','fun':lambda z,q=q:z[m]-q*(R@z[:m]),'jac':lambda z,q=q:np.hstack([-q*R,np.ones((60,1))])} for q in (1,-1)]
    z0=np.zeros(m+1); z0[0]=1/L[0]; z0[m]=5*z0[0]; r=minimize(lambda z:pi**2*z[:m]@M@z[:m],z0,jac=lambda z:np.append(2*pi**2*M@z[:m],0),constraints=cons,method='SLSQP',options={'maxiter':60})
    return pi**4/768*Q2/r.fun,r.x[:m]/r.x[:m].sum()
sol=np.linalg.lstsq(np.array([[1.5,0,0,0],[-.5,2.5,0,0],[0,-1.5,3.5,0],[0,0,-2.5,4.5]]),np.array([24,-13,3,0])/14,rcond=None)[0]                # kernel of Theorem 10 in this basis
j10=pi**2*sol@B@sol; print("kernel of Theorem 10 = %s in the basis k_1,k_3,k_5,k_7;  pi^2 j = %.5f (exact 3.14169), folded %.5f"%(np.round(sol,4),j10,pi**2*sol@A@sol))
out={}
for kap,Q2 in ((0,1),(1,1),(2,1),(1,2)):
    al=.02
    for _ in range(10): b,v=best(A,kap,Q2,al); al=(al+b)/2
    out[kap,Q2]=al; print("kappa = %g, Q^2 = %g: alpha >= about %.4f with v = %s"%(kap,Q2,al,np.round(v,3)))
good=abs(j10-5388/1715)<1e-3 and .0197<out[1,1]<.114; bad=pi**2*np.array([0,0,0,1])@B@np.array([0,0,0,1])<j10
print("control, must fail: the single kernel k_7 has a smaller j than the kernel of Theorem 10   %s"%("HOLDS" if bad else "fails"))
print("RESULT: %s; best constant found for kappa = Q = 1: %.4f (Theorem 10: 0.0197)"%("AS EXPECTED" if good and not bad else "NOT AS EXPECTED",out[1,1]))
