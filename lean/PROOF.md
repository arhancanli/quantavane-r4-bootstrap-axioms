# A simpler amplitude with a small R^4 coefficient: the proof that is formalised in Lean 4

Arhan Canli (Quantavane), December 2026. Not peer reviewed. This is the hand proof behind the Lean files in this folder.
The function constructed here is NOT the one in the paper. It satisfies (A2), (A3), (A4) and, of (A1), everything except the boundary values outside the physical region.
It does not satisfy (A5): at low energy its absorption is of order s^(1/2), larger than the one-loop term. The proof in the paper gives the stronger theorem with (A5).

Labels: PROVED = a lemma proved first in the Lean files; EXACT = checked in exact rational arithmetic; HAND = complete proof on this page. All steps below are now in Lean, in part with other constants.

## Intuition
Write z = x^2 = cos^2(theta). Every z^k has non-negative partial waves in EVERY spin (PROVED, mom_nonneg). So unitarity for all spins at once follows from one statement about the
Taylor coefficients D_k(s) of the amplitude in z. No large-spin analysis is needed. Three things stand in the way of a direct construction, and each has a small cure:
1. e^{-nu X}/E^2 has alternating (Laguerre) coefficients in z for every nu. Cure: the block 4(1+nu X)^{-5}; then E^{-2}(1+nu X)^{-5} = (4/s^2)(3+z)^4/((3+p)-(p-1)z)^5, p = nu s, positive for p >= 1.
2. The threshold b nu E = 1 depends on the angle. Cure: put the angle into the Gaussian weight. After eta = h1 + ln E the energy factor w_nu(-i e^eta) is a CONSTANT in z, and the angle sits in
   ((3+z)/4)^{kappa/2v} exp(-l(z)^2/2v), harmless when v is LARGE (v = 16), not small.
3. The error of finite n must be small coefficient by coefficient, so it is needed on the whole disc abs(z) <= 1, not only for real angles. There abs(8J) reaches 0.9966 (real angles: 0.77). It is < 1 (Lemma 5), so
   n -> infinity works, but slowly. This is why n = 100 failed.
Units: D_k ~ s^{-3} g_k(sN); block weight p^{-4} against p = nu s; the ratio in Lemma 4 is dimensionless and equals const N^{-1/2}/b.

## Definitions
N >= 6, 0 < b <= 1/13, c = c_nu = nu^{-7/2} (so c <= 1/10 for nu >= N/3), mu = mu_N = (3N/4) delta_{N/3} + (N/4) delta_N + 1_{nu>N} dnu,
w_nu(E) = 1/(1 + c(sqrt(1+(b nu E)^2) - 1)),   H(E,X) = 4X int dmu(nu) (1+nu X)^{-5} w_nu(E),   Phi(h1,h2) = H(e^{h1}, e^{h2}).
M_n = dampPhys n v Phi, that is M_n = avg(ln E - i pi/2 + eps_n, ln X - 2 eps_n)/P with E^2 = s^2(3+z)/4, X = s(1-z)/(3+z), P = E^2 X = s^3(1-z)/4 (PROVED: phys_logs).
gamma = Gaussian density of variance v. a_l = C_G s^7 int (1-x^2)^3 G_l M_n dx, S_l = 1 + i a_l, C_G = pi^3/12288.

## Theorem U
Let v = 16. For all sufficiently small b, all N >= N0(b) and all n >= n0(b,N): |S_l(s)| <= 1 for all s > 0 and all l. Moreover Phi is a Profile with a0 = 2 b^2 int nu^{-3/2} dmu, so by damped_A123 (PROVED for every
Profile) M_n satisfies (A1), (A2), (A3) with 0 < alpha = a0 e^{40} = 2 b^2 e^{40} (9 sqrt(3) + 9) N^{-1/2}/4, which tends to 0 as N -> infinity. Order of choices: v, then b, then N, then n.
(A5), the one-loop term, is not claimed.
Below C depends on nothing, C_v on v only (v = 16 is fixed, so C_v is a number), other dependence is shown.

## Lemma 0. Phi is a Profile
|Phi| <= 1: H <= F(NX), F(w) = w(3(1+w/3)^{-5}+(1+w)^{-5}) + (1+w)^{-4}, and (1+w/3)^5(1+w)^5(1-F) = (35/9)w^4 + (28/3)w^5 + (77/9)w^6 + (880/243)w^7 + (175/243)w^8 + (20/243)w^9 + w^10/243 (EXACT). So 0 <= 1-F <= 4 w^4.
Decay: 1 + c(sqrt(1+y^2)-1) >= c y for c <= 1, so w_nu <= nu^{5/2}/(bE) and H <= (4/b) E^{-1} X^{-4} int nu^{-5/2} dmu =: K_N E^{-1} X^{-4}.   (0.1)
Low energy, y = b nu E: |w - 1 + c y^2/2| <= C c min(y^2,y^4), and 1-(1+nu X)^{-5} <= min(1, 5 nu X). Integrate in nu first: int_0^infinity nu^{-3/2} min(1, 5 nu X) dnu = 4 sqrt(5) X^{1/2} (point masses have weight <= 3 nu, so they obey the same bounds)
:
|Phi - 1 + a0 E^2 X| <= C_{N,b} (E^{5/2} X + E^2 X^{3/2} + X^4).   (0.2)   All exponents (e1,e2) have e2 >= 1 and e1+e2 >= 7/2. Measurability is clear.

## Lemma 1. Criterion
Let M(x) = sum_k D_k x^{2k} on (-1,1) with bounded D_k, 0 <= I_k <= Im D_k, |D_k|^2 <= I_k E_k, m_k = int (1-x^2)^3 x^{2k} dx. If S := C_G s^7 sum_k m_k E_k <= 2, then |1 + i a_l| <= 1 for every l.
Proof. m_{kl} = int (1-x^2)^3 G_l x^{2k} dx satisfies 0 <= m_{kl} <= m_k (mom_nonneg, |G_l| <= 1: PROVED). a_l = C_G s^7 sum_k m_{kl} D_k, exchange allowed since m_k = O(k^{-4}). Cauchy-Schwarz:
|a_l|^2 <= (C_G s^7 sum m_{kl} E_k)(C_G s^7 sum m_{kl} I_k) <= S Im a_l <= 2 Im a_l. QED
Facts: m_k = 6/((k+1/2)(k+3/2)(k+5/2)(k+7/2)), so m_k C(k+4,4) <= 1.

## Representation at n = infinity
M_inf := avg(ln E - i pi/2, ln X)/P. By gauss_shift (PROVED) for each nu (w_nu is analytic and bounded for Re E >= 0) and Fubini, the first Gaussian average is over H(-i e^{h1} E, e^{h2} X). Put h1 = kappa - l(z), l(z) = ln(E/s) = (1/2) ln((3+z)/4):
M_inf = 16 s^{-2} int dm w_nu(-i s e^kappa) Psi_{p,kappa}(z),   dm = dmu(nu) gamma(kappa) dkappa gamma(h2) e^{h2} dh2,   p = nu s e^{h2},
Psi_{p,kappa}(z) = (3+z)^4/((3+p)-(p-1)z)^5 * ((3+z)/4)^theta * e^{-l(z)^2/2v},   theta = kappa/2v.
With Psi_k = [z^k]Psi: D_k := [z^k]M_inf = 16 s^{-2} int dm w Psi_k (absolute convergence follows from Lemma 2 (b),(c) and int_13^infinity tau_k dp <= 1/1024).
Notation: r = (p-1)/(p+3); tau_k(p) = C(k+4,4) r^k (p+3)^{-5} = [z^k] ((3+p)-(p-1)z)^{-5}; for p >= 13: 3/4 <= r < 1.

## Lemma 2. Coefficients (v = 16)
(a) p >= 13, theta >= -4: Psi_k > 0. If also 0 <= theta <= 1/2v: Psi_k >= 30 tau_k(p).
(b) p >= 13, all theta: |Psi_k| <= C0 e^{|theta|} tau_k(p).    (c) 0 < p < 13, all theta: |Psi_k| <= C1 e^{|theta|} (4/5)^k.
Proof. Put a = 4+theta, V = 3^a (1+z/3)^a (p+3)^{-5} (1-rz)^{-5}, so Psi = 4^{-theta} V e(z), e(z) = e^{-l(z)^2/2v}.
Step 1, a >= 0: [z^k] (1+z/3)^a/(1-rz) = r^k sum_{j<=k} C(a,j) y^j, y = 1/(3r) in (0,4/9]. For j >= a the terms alternate in sign and decrease in modulus (ratio (j-a)y/(j+1) < 1); for j <= a+1 they are >= 0, so the first negative term is preceded
by a larger positive term with index >= 1. Hence every partial sum is >= 1. Multiplying by (1-rz)^{-4}, which has non-negative coefficients: V_k >= 3^a tau_k > 0 and V_k - r V_{k-1} >= 0.
Step 2, any real a: |C(a,j)| <= C(|a|+j-1,j), so the same coefficient is at most r^k (1-y)^{-|a|} <= r^k (9/5)^{|a|}, and |V_k| <= 3^a (9/5)^{|a|} tau_k. Also tau_{k-1} <= tau_k/r.
Step 3: on |z| <= 2, |l(z)|^2 <= (ln^2 4 + arcsin^2(2/3))/4 < 0.62, so |e(z)-e(0)| <= 2/v and by Cauchy |e_j| <= (2/v) 2^{-j} for j >= 1; 0.99 <= e_0 <= 1.
(a): |sum_{j>=1} e_j V_{k-j}| <= (2/v) sum_j (2r)^{-j} V_k <= (2/v) sum_{j>=1} (2/3)^j V_k = (4/v) V_k = V_k/4. So Psi_k >= 4^{-theta} V_k/2 >= (81/2)(3/4)^theta tau_k. (b): the same with the majorant of Step 2; the constant is
(5/4) 4^{-theta} 3^a (9/5)^{|a|} <= 1100 e^{|theta|} (for theta < -4 the base is 4*9/15 = 2.4 < e). (c): |r| <= 3/4, Cauchy on |z| = 5/4: |1-rz| >= 1/16, 7/4 <= |3+z| <= 17/4, and 16/7 < e. QED

## Lemma 3. The energy factor on the imaginary axis
Let T = (b nu e^eta)^2, R = sqrt(T-1) for T > 1, f = Im w_nu(-i e^eta). T <= 1: w is real, 1 <= w <= 10/9. T > 1: w = 1/(1-c-icR), f = cR/((1-c)^2+c^2R^2) > 0, |w|^2/f = 1/(cR), |w| <= 10/9.
(i) f <= 1.3 c sqrt(T); f >= cR/(1+c^2R^2); for T >= 2, 1/(cR) <= sqrt(2)/(c sqrt(T)).  (ii) f_nu(e^{lambda} e^eta) >= (1/2) e^{-lambda} f_nu(e^eta) for lambda >= 0.
Proof of (ii). Let T > 1, R' = sqrt(e^{2 lambda}T-1) >= R. f(R')/f(R) = (R'/R)((1-c)^2+c^2R^2)/((1-c)^2+c^2R'^2) >= R/R'. If R >= 1 then R' <= sqrt(2) e^lambda R: done. If R < 1 and cR' <= 1-c: the ratio is >= (R'/R)/2 >= 1/2.
If R < 1 and cR' > 1-c: f(R') >= 1/(2cR') >= e^{-lambda}/(2 sqrt(2) c) and f(R) <= c/0.81, ratio >= 28 e^{-lambda}. QED

## Lemma 4. n = infinity
For b small (depending on v only) and I_k := 8 s^{-2} J_k, J_k := int_{p>=13, kappa>=-8v} dm f Psi_k: Im D_k >= I_k > 0 for all k and s, |D_k|^2 <= I_k E_k with C_G s^7 sum m_k E_k <= C_b N^{-1/2}, and
I_k >= c_v b^{15/2} s^{1/2} (k+1)^{-5/2} (1+Ns)^{-17/2}.   (4.1)
Proof. Put lam = ln(nu s), Lam = ln(1/b). J_k > 0 integrand by Lemma 2(a) (kappa >= -8v is theta >= -4). f != 0 needs kappa > Lam - lam.
Step 1, B1 = int_{p>=13, kappa<-8v} dm f |Psi_k| <= J_k/4. For kappa < -8v and kappa' in [0,1], Lemma 3(ii): f(s e^kappa) <= 2 e^{1+|kappa|} f(s e^{kappa'}). Average over kappa' and use Lemma 2(a),(b):
B1 <= J_k (C0 2e/30) int_{kappa<-8v} (gamma(kappa)/gamma(1)) e^{(1+1/2v)|kappa|} dkappa; the last integral is below e^{-370} for v = 16.
Step 2, B2 = int_{p<13} dm f |Psi_k| <= C_v (4/5)^k b s^{5/2} e^{-Lam^2/32v} (1+Ns)^{-17/2}. By Lemma 2(c), Lemma 3(i): f <= 1.3 b s nu^{-5/2} e^kappa. dnu = e^lam dlam/s, and a point mass has weight <= 3 nu. So
B2 <= C (4/5)^k b s^{5/2} [int_{lam >= ln Ns} dlam + sum over lam in {ln Ns, ln(Ns/3)}] e^{-3 lam/2} Q(lam), with Q = int_{kappa>Lam-lam} gamma e^{kappa+|kappa|/2v} dkappa * int_{h2<ln13-lam} gamma e^{h2} dh2
<= C_v exp(-((Lam-lam)_+^2 + lam_+^2)/8v) <= C_v exp(-(Lam^2+lam^2)/32v), because (Lam-lam)_+^2 + lam_+^2 >= (Lam^2+lam^2)/4 for Lam > 0 (cases lam < 0, 0 <= lam <= Lam, lam > Lam). The factor e^{-lam^2/32v} controls e^{-3 lam/2} and,
since lam >= ln(Ns/3), every power of 1+Ns.
Step 3, lower bound. Use only nu in [nu1, 2 nu1], nu1 = (2/b)(k+1+Ns)/s >= N, and kappa, h2 in [0,1]. There p >= (2/b)(k+1+Ns) >= 26, T >= 4, tau_k >= c (k+1)^4 p^{-5} >= c b^5 (k+1)^4 (k+1+Ns)^{-5} (as r^k >= e^{-8k/p} >= e^{-4b}),
cR >= c b s nu1^{-5/2} and cR <= e b s N^{-5/2} <= e(1+Ns), so f >= c b s nu1^{-5/2} (1+Ns)^{-2}. The nu-length is nu1. Together J_k >= c_v b^{15/2} s^{5/2} (k+1)^4 (k+1+Ns)^{-13/2} (1+Ns)^{-2}
>= c_v b^{15/2} s^{5/2} (k+1)^{-5/2} (1+Ns)^{-17/2}. This is (4.1).
Step 4. B2/J_k <= C_v b^{-13/2} e^{-ln^2(1/b)/32v} (4/5)^k (k+1)^{5/2} -> 0 as b -> 0, uniformly in k, s, N. FIX b with B2 <= J_k/4. Then Im D_k >= 16 s^{-2}(J_k - B1 - B2) >= 8 s^{-2} J_k.
Step 5, upper bound. D_k = 16 s^{-2}(D' + D''), D' = the part p >= 13, T > 2. |D'|^2 <= int_{p>=13} dm f|Psi_k| * A_k <= (5/4) J_k A_k, A_k = int_{p>=13,T>2} dm |Psi_k|/(cR). D'' has |w| <= 10/9 and two parts:
p < 13: at most C_v (4/5)^k int dmu(nu) int_{h2<ln13-lam} gamma e^{h2} <= C_v s^{-1}(1+Ns)^{-A} for every A (constant depending on A).
p >= 13, T <= 2: tau_k <= 1/p, because C(k+4,4) r^k <= sum_{j<=k} C(j+3,3) r^j <= (1-r)^{-4} = ((p+3)/4)^4. dnu/p = e^{-h2} dlam/s, lam runs over an interval of length <= Lam + 1 + ln 13 + |kappa| + |h2|, and T <= 2 forces kappa <= Lam + 1 - ln(Ns/3).
So |D''| <= C_{b,A} s^{-1} (1+Ns)^{-A}, uniformly in k.
Hence |D_k|^2 <= I_k E_k with E_k = 80 s^{-2} A_k + 512 s^{-4} |D''|^2/I_k.
First part: sum m_k tau_k <= sum r^k (p+3)^{-5} <= p^{-4}/4 and 1/(cR) <= sqrt(2) nu^{5/2} e^{-kappa}/(b s), so s^7 s^{-2} sum m_k A_k <= C_v s^5 (bs)^{-1} int dmu nu^{5/2} (nu s)^{-4} = (C_v/b) int nu^{-3/2} dmu <= (C_v/b) N^{-1/2}.
Second part, by (4.1): s^7 s^{-4} s^{-2} s^{-1/2} (1+Ns)^{17/2-2A} sum m_k (k+1)^{5/2} C_b = C_b s^{1/2} (1+Ns)^{-1/2} <= C_b N^{-1/2} with A = 9/2; the sum converges since m_k (k+1)^{5/2} = O(k^{-3/2}). QED
Together with Lemma 1: unitarity at n = infinity for all spins and energies when C_b N^{-1/2} <= 2. FIX N such that S <= 1/5.

## Lemma 5. |8J| < 1 on the closed disc |z| <= 1
In the physical region 8J = -4i rho/(q-i)^3 with rho = sqrt(1-z), q = sqrt(1+rho) (PROVED for real z). For complex z off [1,infinity) use principal roots, Re rho > 0. On K_d = {Re rho >= 0, |1-rho^2| <= 1+d} the function is continuous (|q-i| >= 1 on K_0, see below).
Claim: |8J| < 1 on K_0. Put t = |1+rho| - 1 >= 0, e = 2|Im q|. Then e^2 = 2(|1+rho| - 1 - Re rho), |rho|^2 = t^2+e^2, |q-i|^2 >= t+2-e. |1-rho^2| <= 1 reads |rho|^4 <= 2 Re rho^2 = 4(t-e^2/2)^2 - 2|rho|^2, which simplifies EXACTLY to
2 e^2 (1+t)^2 <= t^2 (2-t^2). So t <= sqrt 2, e <= t/(1+t) < 1 and e <= t sqrt(1-t^2/2)/(1+t) <= ebar := t(68-25t^2)/(60(1+t)) (from sqrt(Y) <= (Y+0.36)/1.2). |8J|^2 <= 16(t^2+e^2)/(t+2-e)^3, increasing in e, and
(t+2-ebar)^3 - 16(t^2+ebar^2) > 0 on [0, 1.4143] (EXACT: Bernstein coefficients on 3 pieces). QED claim. K_0 is compact and K_d decreases to K_0, so there are d in (0,1/4] and q0 < 1 with |8J| <= q0 on K_d. Also |8J| <= C|rho|.
Hence on U = {|z| < 1+d} minus [1,1+d): eps_n(z) = (1/2) sum_{j>n} (8J)^j/j is analytic and |eps_n(z)| <= eta_n |1-z|^8, eta_n = C q0^{n-15}/(1-q0) -> 0.   (5.1)

## Proof of Theorem U: finite n
On U put Y1 = ln(s/2) + (1/2) ln(3+z) - i pi/2, Y2 = ln s + ln(1-z) - ln(3+z), P = s^3(1-z)/4 and Delta(z) = [avg(Y1+eps_n, Y2-2eps_n) - avg(Y1,Y2)]/P. avg is entire (PROVED), so Delta is analytic on U, and by phys_logs M_n = M_inf + Delta for z = x^2.
avg = 1 - a0 e^{5v/2} e^{2Y1+Y2} + avg_rest (PROVED: avg_exp, avg_split). The first two terms do not change under (Y1,Y2) -> (Y1+eps, Y2-2eps). |Im Y1|, |Im Y2| <= 6, so avg_norm_le (PROVED) and (0.1), (0.2) give, also after shifts (delta,-2delta), |delta| <= 1:
|avg_rest| <= C_N sum |E|^{e1} |X|^{e2} and |avg| <= C_N |E|^{-1} |X|^{-4}. For n large enough |eps_n| <= 1/2 on U. By Cauchy in delta (Schwarz lemma) the difference is at most 2|eps_n| times these. With |E| ~ s, |X| ~ s|1-z|, |P| = s^3|1-z|/4, (5.1), e2 >= 1, e1+e2 >= 7/2 for s <= 1, and the second bound for s >= 1:
|Delta(z)| <= C_N eta_n min(s^{1/2}, s^{-8}) |1-z|^3 on U.   (6.1)
Let |z| < 1. The disc of radius (d/3)|1-z| about z lies in U, since dist(z,[1,infinity)) = |1-z|. Cauchy: |Delta'''(z)| <= C_N eta_n min(s^{1/2},s^{-8}) on |z| < 1. So |Delta_k| <= C_N eta_n min(s^{1/2},s^{-8}) (k+1)^{-3} for Delta_k = [z^k] Delta
(k >= 3 from Delta'''; k = 0, 1, 2 from Cauchy for Delta itself).
By (4.1), I_k >= c_{b,N} min(s^{1/2}, s^{-8}) (k+1)^{-5/2}. So for n >= n0(b,N): |Delta_k| <= I_k/2 for all k and s. Then the coefficients D_k + Delta_k of M_n have imaginary part >= I_k/2 and
|D_k+Delta_k|^2 <= 2 I_k E_k + I_k^2/2 <= (I_k/2)(5 E_k), as I_k <= |D_k| gives I_k^2 <= |D_k|^2 <= I_k E_k. Lemma 1 with I_k/2 and 5E_k: 5S <= 1 <= 2. QED

## What the proof does not give
A usable n (P_n converges like 0.9966^n at best); (A5); a constant in (A3) uniform in alpha. The paper uses real angles only in its Lemma E and in the step to finite n, where |8J| <= 0.77.

