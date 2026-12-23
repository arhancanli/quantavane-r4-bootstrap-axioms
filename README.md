# The R⁴ coefficient in ten dimensions is not bounded away from zero by crossing, analyticity and unitarity alone, and a low-energy condition that gives a positive bound

**Arhan Canli** (Quantavane). Preprint, December 2026 (version 2.1, 23 December 2026): [`paper/main.pdf`](paper/main.pdf). Analytic proofs, not peer reviewed. Only a weaker version of the first result is proved in Lean 4.

In ten dimensions the first correction to maximal supergravity is the R⁴ term, with coefficient α in Planck units. String theory gives every α ≥ 0.1389. How small can α be if one asks only for general principles, and what must be added to get a positive bound?


**Version 2.1** corrects one number of the numerical illustration in Section 8: on a finer grid the smallest unitarity ratio at high energy is 5.085, not 7.87. Unitarity (a ratio of at least 1) holds as before, and no theorem or proof uses this number.
## What is not enough
**Theorem 4.** For every ε > 0 there is a function M(s,t,u) with
- full crossing symmetry and analyticity in the cut domain,
- the exact graviton pole 1/(stu) and, as s, t → 0, the universal one-loop term of maximal supergravity,
- |M| ≤ C (1 + 1/|stu|) on the whole cut domain, and T/s² → 0 at every fixed t in the cut plane,
- |S_ℓ(s)| ≤ 1 for all s > 0 and all even ℓ,

whose R⁴ coefficient lies between 0 and ε. So these conditions alone do not improve the known bound α ≥ 0. The constant C is finite for each function, but in this construction it is not uniform in ε.

## What is enough (new in version 2.0)
At fixed t < 0 the points s > 0, u > 0, s + u = |t| lie in no physical region, and unitarity says nothing about M there. Suppose in addition to the conditions above (less is needed, see the paper) that for |t| ≤ Q², at these points with u < s (values at s + i0, u − i0),

Im M ≤ 4κ/|t|³,

that is, at most κ times the smallest absolute value of graviton exchange there. Then α is bounded below by an explicit positive constant:

| condition | bound | in the paper |
|---|---|---|
| κ = Q = 1 in Planck units | α ≥ 0.0197 | Theorem 10 |
| κ = Q = 1, growth T/s⁴ → 0 only | α ≥ 0.0021 | Theorem 11 |
| any κ ≥ 1 and Q ≤ 1 | α ≥ 8·10⁻⁵ Q²/κ² | Theorem 12 |

**The additional condition is an assumption.** It does not follow from the others: any amplitude with α < 0.0197 violates it, with κ = 1, at some |t| ≤ 51 α (Corollary 13). One-loop supergravity satisfies it for |t| ≤ 1 with a margin of about 150 (Proposition 19). For the full theory it is not proved, and it fails at tree level in weakly coupled string theory (coupling below 1/16 for Q = 1), where a massive string level enters the region.

The paper also proves the inequality α ≥ (2/π) ∫ Im M(s,0) ds/s from the conditions alone (Lemma 16); version 1.1 assumed this sum rule in Section 6. Theorem 15 answers a part of open question (c) of version 1.1.

## What was known
Guerrieri, Penedones and Vieira ([arXiv 2102.02847](https://arxiv.org/abs/2102.02847)) obtained α ≥ 0 from a dispersion relation and found numerical minima near 0.13 with a crossing symmetric ansatz. Later numerical values are 0.124 ± 0.003 (with Murali, [arXiv 2212.00151](https://arxiv.org/abs/2212.00151)) and 0.114 ± 0.003 (Armanini, Guerrieri and Häring, [arXiv 2612.37743](https://arxiv.org/abs/2612.37743)). The bounds here are weaker than these minima and do not explain them.
For weakly coupled gravity in four dimensions Häring and Zhiboedov ([arXiv 2311.13631](https://arxiv.org/abs/2311.13631)) found that the lower bound extrapolates to about 0. A conditional positive bound under a different assumption, typical realness, is in Ghosh, Raman and Sinha ([arXiv 2204.07617](https://arxiv.org/abs/2204.07617)). If you know an earlier statement of either result, please open an issue and it will be credited.

## What it does not say
The functions of Theorem 4 are not supergravity amplitudes. They follow the one-loop term only in an energy range that shrinks to zero with ε, and they absorb where supergravity is still elastic. The second result is a theorem about amplitudes that satisfy the additional condition. It is not a bound on α in quantum gravity. Nothing is said about the limit of the numerical ansatz.

## Checked by Lean
A weaker version of Theorem 4 is proved in Lean 4 with Mathlib (folder `lean`; [public build](https://github.com/arhancanli/quantavane-r4-bootstrap-axioms/actions/workflows/lean.yml) from the sources, with a replay through Lean's kernel): for every ε > 0 there is a function with full crossing symmetry, analyticity in the cut domain, the exact graviton pole, both growth conditions and |S_ℓ(s)| ≤ 1 for all s > 0 and all even ℓ, whose R⁴ coefficient lies between 0 and ε.
It is a simpler function than the one in the paper, and it does not have the one-loop term. Only the three standard axioms are used. The statement, with every definition written out, is `R4Statement.small_R4_growth` in [`lean/QGRfStatements.lean`](lean/QGRfStatements.lean); the proof by hand is in [`lean/PROOF.md`](lean/PROOF.md).

Not in Lean: Theorem 4 as stated above, because of the one-loop term; continuity of M at the boundary of the cut domain outside the physical region; Proposition 9; and everything in the second part (Sections 9 to 12).

## Programs
The proofs are analytic. A computer is used only to evaluate elementary constants of the second part, in exact arithmetic. `programs/` holds these checks, numerical tests of the formulas and numerical illustrations. See [`programs/README.txt`](programs/README.txt). They run in a [public workflow](https://github.com/arhancanli/quantavane-r4-bootstrap-axioms/actions/workflows/checks.yml).

## Use of AI
AI tools were used for assistance in all parts of this work: finding and writing the proofs, the programs, the literature search, the internal checks and the text. The author takes responsibility for the content.
Nobody outside the project has checked it yet.

## Licence
Copyright (c) 2026 Arhan Canli (Quantavane). Text: CC BY 4.0 (`LICENSE`). Programs: MIT (`LICENSE-CODE`).
