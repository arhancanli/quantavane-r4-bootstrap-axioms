Programs for "The R^4 coefficient in ten dimensions is not bounded away from zero by crossing, analyticity and unitarity alone" (Arhan Canli, Quantavane)
https://github.com/arhancanli/quantavane-r4-bootstrap-axioms

Python 3 with numpy; scipy is needed for symmetry_and_growth.py and unitarity_limits.py. Double precision throughout.
The proof in the paper uses no computer. These programs are checks of formulas (1, 2) and numerical illustrations (3, 4, 5). They sample finitely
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
