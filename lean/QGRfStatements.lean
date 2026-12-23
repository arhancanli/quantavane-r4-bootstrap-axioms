import QGRfUMain

/-! # The statement, self-contained

This file repeats every definition from Mathlib notions only, so that the theorem `small_R4_growth` below can be
read without any other file of the project.  Ten dimensions, maximal supergravity, `s + t + u = 0`, Planck units:
the four-point amplitude is `T = 64 π⁷ s⁴ M` with `M = 1/(stu) + α + …` (this is where the constant
`π³/12288 = (1/2) · 64 π⁷ / ((16 π)⁴ Γ(4))` in `S` comes from).  The physics is only in this sentence; the theorem is about `M`.

* `Cut`      : the complex plane without the closed half line `[0,∞)`.
* `Dom`      : pairs `(s,t)` with `s`, `t` and `u = -s-t` all in `Cut`.
* `Geg`      : the Gegenbauer polynomials of index `7/2`, divided by their value at `1`, by their recursion.
* `wave`     : `∫_{-1}^{1} (1-x²)³ G_ℓ(x) f(x) dx`.
* `S`        : `S_ℓ(s) = 1 + i (π³/12288) s⁷ ∫ (1-x²)³ G_ℓ(x) M(s+i0,x) dx`.

NOT included, compared with the conditions (A1) to (A5) of the paper:
* in (A1), continuous boundary values outside the physical region (here: only `M(s+i0, t, u)` for `-s < t < 0`);
* (A5), the one-loop term of the low-energy expansion. The amplitude in the proof is not the amplitude of the paper.
  It does not satisfy (A5): its absorption at low energy is larger than the one-loop term (this remark is not proved here). -/

open MeasureTheory Filter Topology

namespace R4Statement

def Cut : Set ℂ := {z | ¬ (0 ≤ z.re ∧ z.im = 0)}
def Dom : Set (ℂ × ℂ) := {p | p.1 ∈ Cut ∧ p.2 ∈ Cut ∧ -p.1 - p.2 ∈ Cut}

noncomputable def Geg : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => x
  | (n + 2), x => ((2 * n + 9) * x * Geg (n + 1) x - (n + 1) * Geg n x) / (n + 8)

noncomputable def wave (l : ℕ) (f : ℝ → ℂ) : ℂ := ∫ x in (-1 : ℝ)..1, (((1 - x ^ 2) ^ 3 * Geg l x : ℝ) : ℂ) * f x
noncomputable def S (F : ℝ → ℝ → ℂ) (l : ℕ) (s : ℝ) : ℂ :=
  1 + Complex.I * (((Real.pi ^ 3 / 12288 * s ^ 7 : ℝ) : ℂ) * wave l (F s))

lemma geg_eq : ∀ (n : ℕ) (x : ℝ), Geg n x = QGRf.G n x
  | 0, _ => rfl
  | 1, _ => rfl
  | n + 2, x => by rw [Geg, QGRf.G, geg_eq (n + 1) x, geg_eq n x]

/-- For every `ε > 0` there is an amplitude with `0 < α < ε` and all the listed properties. (A5), and boundary values outside the
physical region, are not listed. -/
theorem small_R4_growth (ε : ℝ) (hε : 0 < ε) :
    ∃ (M : ℂ → ℂ → ℂ → ℂ) (F : ℝ → ℝ → ℂ) (α : ℝ), 0 < α ∧ α < ε ∧
      -- crossing symmetry
      (∀ s t u, M s t u = M t s u ∧ M s t u = M s u t) ∧
      -- reality
      (∀ p ∈ Dom, M (star p.1) (star p.2) (star (-p.1 - p.2)) = star (M p.1 p.2 (-p.1 - p.2))) ∧
      -- analyticity on the whole cut domain
      AnalyticOnNhd ℂ (fun p : ℂ × ℂ => M p.1 p.2 (-p.1 - p.2)) Dom ∧
      -- the graviton pole `1/(stu)`, with a bounded remainder on bounded sets
      (∀ R : ℝ, ∃ C : ℝ, ∀ p ∈ Dom, ‖p.1‖ ≤ R → ‖p.2‖ ≤ R →
        ‖M p.1 p.2 (-p.1 - p.2) - 1 / (p.1 * p.2 * (-p.1 - p.2))‖ ≤ C) ∧
      -- the `R⁴` coefficient is `α`
      Tendsto (fun p : ℂ × ℂ => M p.1 p.2 (-p.1 - p.2) - 1 / (p.1 * p.2 * (-p.1 - p.2))) (𝓝[Dom] 0) (𝓝 (α : ℂ)) ∧
      -- `F s x` is the value `M(s+i0, t, u)` at `t = -s(1-x)/2`
      (∀ s x : ℝ, 0 < s → |x| < 1 → Tendsto (fun p : ℂ × ℂ => M p.1 p.2 (-p.1 - p.2))
        (𝓝[Dom ∩ {p | 0 < p.1.im}] ((s : ℂ), ((-(s / 2 * (1 - x)) : ℝ) : ℂ))) (𝓝 (F s x))) ∧
      -- (A3), first half, at all complex momenta
      (∃ C : ℝ, ∀ p ∈ Dom, ‖M p.1 p.2 (-p.1 - p.2)‖ ≤ C * (1 + 1 / ‖p.1 * p.2 * (-p.1 - p.2)‖)) ∧
      -- (A3), second half: `s² M → 0`, uniformly for `m ≤ |t| ≤ R`
      (∀ m R : ℝ, 0 < m → ∀ δ : ℝ, 0 < δ → ∃ S0 : ℝ, ∀ p ∈ Dom, m ≤ ‖p.2‖ → ‖p.2‖ ≤ R → S0 ≤ ‖p.1‖ →
        ‖p.1 ^ 2 * M p.1 p.2 (-p.1 - p.2)‖ ≤ δ) ∧
      -- every partial-wave integral converges
      (∀ l : ℕ, ∀ s : ℝ, 0 < s → IntervalIntegrable
        (fun x : ℝ => (((1 - x ^ 2) ^ 3 * Geg l x : ℝ) : ℂ) * F s x) volume (-1) 1) ∧
      -- unitarity
      ∀ l : ℕ, Even l → ∀ s : ℝ, 0 < s → ‖S F l s‖ ≤ 1 := by
  obtain ⟨M, F, α, h0, h1, g, i, u⟩ := QGRf.exists_small_R4_growth_int ε hε
  refine ⟨M, F, α, h0, h1, g.crossing, g.real, g.analytic, g.pole, g.r4, g.physical, g.growth, g.regge,
    fun l s hs => ?_, fun l hl s hs => ?_⟩
  · simp only [geg_eq]; exact i l s hs
  have h := u l hl s hs
  have e : S F l s = QGRf.SMatrix F l s := by
    simp only [S, wave, geg_eq]; rfl
  rw [e]; exact h

end R4Statement

#print axioms R4Statement.small_R4_growth
