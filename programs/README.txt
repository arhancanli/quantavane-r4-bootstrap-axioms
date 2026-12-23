Programs for "The R^4 coefficient in ten dimensions is not bounded away from zero by crossing, analyticity and unitarity alone,
and a low-energy condition that gives a positive bound" (Arhan Canli, Quantavane)
https://github.com/arhancanli/quantavane-r4-bootstrap-axioms

Python 3 with numpy; scipy is needed for symmetry_and_growth.py, unitarity_limits.py and kernel_search.py; program 6 needs only the standard library.
All programs except number 6 use double precision.

First part (Sections 2 to 8)
The proof of the first part uses no computer. Programs 1 to 5 are checks of formulas (1, 2) and numerical illustrations (3, 4, 5). They sample finitely
many energies, spins and momenta. They are not certificates and prove nothing. Times are from a busy laptop.

1. python3 programs/identities.py                          1 second
   Lemma 1, the one-loop absorption against the published formula (B10) of arXiv 2102.02847, formula (3), alpha by the forward sum rule, constants of Section 6.
   Last line: RESULT: 18 of 18 checks agree

2. python3 programs/one_loop_term.py                       1 second
   The one-loop term from its double spectral density against the complete published amplitude, formula (B11) of arXiv 2102.02847, at complex momenta.
   Last line: RESULT: ALL AGREE

3. python3 programs/symmetry_and_growth.py                 10 seconds
   The first term of the amplitude at complex momenta: value at the pole, the bound on the cut domain, the decay at fixed complex t, and the
   average over scales in the physical region.
   Last line: RESULT: ALL TESTS AS EXPECTED

4. python3 programs/unitarity_limits.py                    10 seconds
   The unitarity ratios in the two limits nu0 -> infinity (s*nu0 fixed, and s/nu0^3 fixed), with the parameters of Section 7.
   Last line: RESULT: limit 1: smallest r = 62.67 on 50 energies; limit 2: smallest R = 7.867; both must be >= 1: YES

5. python3 programs/unitarity_finite_scale.py low          90 seconds
   python3 programs/unitarity_finite_scale.py high         30 seconds
   Written separately from program 4. The complete amplitude at nu0 = 10^9, where alpha = 0.0185, all terms added; "low" is s*nu0 <= 10^4 by direct
   projection, "high" is s*nu0 >= 10^4 in the small-angle limit. For s*nu0 -> 0 the ratio tends to 1 from above, as the one-loop term requires.
   Last line (low):  RESULT: smallest R = 1.1079, must be >= 1: YES
   Last line (high): RESULT: smallest R = 7.8666, must be >= 1: YES

Second part (Sections 9 to 12)
Every program has controls: false statements that it must reject. Each takes about a second.

6. python3 programs/lower_constants_exact.py               1 second
   EXACT. All constants of Theorems 10, 11, 12 and Corollaries 13, 14 in rational arithmetic, with rational bounds for pi and ln 2. For Theorem 12 the exact
   j_n and kbar_n are compared with the bounds used for N = 4,...,22; the bounds themselves are proved in the paper for all N.
   Last line: RESULT: 18 of 18 exact checks hold; 6 of 6 false statements rejected

7. python3 programs/lower_constants_numeric.py             1 second
   The same constants, and the examples of Theorem 15 and Corollary 14, by numerical integration from the definitions. Another method than program 6.
   Last line: RESULT: 19 of 19 checks agree; 3 of 3 controls fail as they must

8. python3 programs/window_sum_rule.py                     1 second
   The sum rule of Lemma 18 for three kernels on a function with full crossing symmetry, a simplified member of the family of the first part, at five
   momentum transfers; how much of it the window carries; and how strongly this function violates the further condition. The function is not unitary.
   Last line: RESULT: 17 of 17 checks agree; 7 of 7 controls fail as they must

9. python3 programs/one_loop_window.py                     1 second
   Proposition 19: the closed form of the one-loop absorption in the window against its definition and against the published amplitude, formula (B11) of
   arXiv 2102.02847, continued to s+i0, u-i0; the bounds, and the exact average pi^2(3 pi^2-29)/3456.
   Last line: RESULT: 6 of 6 checks agree; 2 of 2 controls fail as they must

10. python3 programs/kernel_search.py                      1 second
   Illustration, not a proof: kernels with four terms and the exchange of t and u raise the constant of Theorem 10 to about 0.029.
   Last line: RESULT: AS EXPECTED; best constant found for kappa = Q = 1: 0.0292 (Theorem 10: 0.0197)
