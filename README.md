# The R⁴ coefficient in ten dimensions is not bounded away from zero by crossing, analyticity and unitarity alone

**Arhan Canli** (Quantavane). Preprint, December 2026 (version 1.1, 23 December 2026): [`paper/main.pdf`](paper/main.pdf). Analytic proof, not peer reviewed. A weaker version, without the one-loop term, is proved in Lean 4.

In ten dimensions the first correction to maximal supergravity is the R⁴ term, with coefficient α in Planck units. String theory gives every α ≥ 0.1389. How small can α be if one asks only for general principles?

**Theorem.** For every ε > 0 there is a function M(s,t,u) with
- full crossing symmetry and analyticity in the cut domain,
- the exact graviton pole 1/(stu) and, as s, t → 0, the universal one-loop term of maximal supergravity,
- |M| ≤ C (1 + 1/|stu|) on the whole cut domain, and T/s² → 0 at every fixed t in the cut plane,
- |S_ℓ(s)| ≤ 1 for all s > 0 and all even ℓ,

whose R⁴ coefficient lies between 0 and ε. So these conditions alone do not improve the known bound α ≥ 0. The constant C is finite for each function, but in this construction it is not uniform in ε.

**What was known.** Guerrieri, Penedones and Vieira ([arXiv 2102.02847](https://arxiv.org/abs/2102.02847)) proved α ≥ 0 from a dispersion relation and found numerical minima near 0.13 with a crossing symmetric ansatz; the later paper with Murali
([arXiv 2212.00151](https://arxiv.org/abs/2212.00151)) gives 0.124 ± 0.003. For weakly coupled gravity in four dimensions Häring and Zhiboedov ([arXiv 2311.13631](https://arxiv.org/abs/2311.13631)) found that the lower bound extrapolates to about 0. We found no earlier statement at finite
Planck length. If you know one, please open an issue and it will be credited.

**What it does not say.** These functions are not supergravity amplitudes. They follow the one-loop term only in an energy range that shrinks to zero with ε, and they absorb where supergravity is still elastic. Nothing is said about string theory, about the smallest α in
quantum gravity, or about the limit of the numerical ansatz. A positive bound needs a further input. For example, if the spin-0 wave has at least its tree-level size up to an energy s₀, then α ≥ 0.01599 s₀ (Proposition in Section 6, given the forward sum rule).

## Checked by Lean
A weaker version of the theorem is proved in Lean 4 with Mathlib (folder `lean`; [public build](https://github.com/arhancanli/quantavane-r4-bootstrap-axioms/actions/workflows/lean.yml) from the sources, with a replay through Lean's kernel): for every ε > 0 there is a function with full crossing symmetry, analyticity in the cut domain, the exact graviton pole, both growth conditions and |S_ℓ(s)| ≤ 1 for all s > 0 and all even ℓ, whose R⁴ coefficient lies between 0 and ε.
It is a simpler function than the one in the paper, and it does not have the one-loop term. Only the three standard axioms are used. The statement, with every definition written out, is `R4Statement.small_R4_growth` in [`lean/QGRfStatements.lean`](lean/QGRfStatements.lean); the proof by hand is in [`lean/PROOF.md`](lean/PROOF.md).

Not in Lean: the theorem as stated above, because of the one-loop term; continuity of M at the boundary of the cut domain outside the physical region; the known bound α ≥ 0; the Proposition in Section 6.

## Programs
The proof in the paper uses no computer. `programs/` holds numerical checks and one numerical illustration, with samples in energy and spin; they are not certificates. See [`programs/README.txt`](programs/README.txt).

## Use of AI
AI tools were used for assistance in all parts of this work: finding and writing the proof, the programs, the literature search, the internal checks and the text. The author takes responsibility for the content.
Nobody outside the project has checked it yet.

## Licence
Copyright (c) 2026 Arhan Canli (Quantavane). Text: CC BY 4.0 (`LICENSE`). Programs: MIT (`LICENSE-CODE`).
