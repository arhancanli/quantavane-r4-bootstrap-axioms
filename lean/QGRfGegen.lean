import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic

/-! # Ten-dimensional partial waves: the Gegenbauer polynomials

`G ℓ` is the Gegenbauer polynomial `C_ℓ^{(7/2)}` normalised to `G ℓ 1 = 1`, the angular function of
spin `ℓ` in ten dimensions.  Proved here: `|G ℓ x| ≤ 1` on `[-1,1]`, and
`∫_{-1}^1 (1-x²)³ x^k G ℓ x dx ≥ 0` for all `k, ℓ`. -/

open Set MeasureTheory Filter Topology

namespace QGRf

/-- The Gegenbauer polynomial `C_ℓ^{(7/2)}(x) / C_ℓ^{(7/2)}(1)`, defined by its three-term recurrence
`(ℓ+7) G_{ℓ+1} = (2ℓ+7) x G_ℓ - ℓ G_{ℓ-1}`, `G_0 = 1`, `G_1 = x`. -/
noncomputable def G : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => x
  | (n + 2), x => ((2 * n + 9) * x * G (n + 1) x - (n + 1) * G n x) / (n + 8)

/-- The derivative of `G`. -/
noncomputable def dG : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, _ => 1
  | (n + 2), x => ((2 * n + 9) * (G (n + 1) x + x * dG (n + 1) x) - (n + 1) * dG n x) / (n + 8)

lemma G_zero (x : ℝ) : G 0 x = 1 := by simp [G]
lemma G_one (x : ℝ) : G 1 x = x := by simp [G]

lemma G_rec (n : ℕ) (x : ℝ) :
    ((n : ℝ) + 8) * G (n + 2) x = (2 * n + 9) * x * G (n + 1) x - (n + 1) * G n x := by
  have h : (n : ℝ) + 8 ≠ 0 := by positivity
  rw [G]; field_simp

lemma dG_rec (n : ℕ) (x : ℝ) : ((n : ℝ) + 8) * dG (n + 2) x
    = (2 * n + 9) * (G (n + 1) x + x * dG (n + 1) x) - (n + 1) * dG n x := by
  have h : (n : ℝ) + 8 ≠ 0 := by positivity
  rw [dG]; field_simp

lemma hasDerivAt_G : ∀ (n : ℕ) (x : ℝ), HasDerivAt (G n) (dG n x) x
  | 0, x => by
      have h : G 0 = fun _ => (1 : ℝ) := by funext y; simp [G]
      rw [h]; simpa [dG] using hasDerivAt_const x (1 : ℝ)
  | 1, x => by
      have h : G 1 = fun y => y := by funext y; simp [G]
      rw [h]; simpa [dG] using hasDerivAt_id' x
  | (n + 2), x => by
      have h1 := hasDerivAt_G (n + 1) x
      have h0 := hasDerivAt_G n x
      have h := ((((hasDerivAt_id' x).const_mul (2 * (n : ℝ) + 9)).mul h1).sub
        (h0.const_mul ((n : ℝ) + 1))).div_const ((n : ℝ) + 8)
      refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
      · rw [dG]; ring
      · simp [G]

lemma continuous_G (n : ℕ) : Continuous (G n) :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_G n x).continuousAt

lemma continuous_dG : ∀ n : ℕ, Continuous (dG n)
  | 0 => by
      have h : dG 0 = fun _ => (0 : ℝ) := by funext y; simp [dG]
      rw [h]; exact continuous_const
  | 1 => by
      have h : dG 1 = fun _ => (1 : ℝ) := by funext y; simp [dG]
      rw [h]; exact continuous_const
  | (n + 2) => by
      have h1 := continuous_dG (n + 1)
      have h0 := continuous_dG n
      have g1 := continuous_G (n + 1)
      have h : dG (n + 2) = fun x => ((2 * (n : ℝ) + 9) * (G (n + 1) x + x * dG (n + 1) x)
          - (n + 1) * dG n x) / (n + 8) := by funext y; rw [dG]
      rw [h]; fun_prop

lemma dG_both (x : ℝ) : ∀ n : ℕ,
    (1 - x ^ 2) * dG (n + 1) x = ((n : ℝ) + 1) * (G n x - x * G (n + 1) x) ∧
    (1 - x ^ 2) * dG n x = ((n : ℝ) + 7) * (x * G n x - G (n + 1) x)
  | 0 => by simp [G, dG]; ring
  | (n + 1) => by
      obtain ⟨h1, h2⟩ := dG_both x n
      have hg := G_rec n x
      have hd := dG_rec n x
      have h8 : (n : ℝ) + 8 ≠ 0 := by positivity
      constructor
      · apply mul_left_cancel₀ h8
        push_cast
        linear_combination (1 - x ^ 2) * hd + (2 * (n : ℝ) + 9) * x * h1 - ((n : ℝ) + 1) * h2
          + ((n : ℝ) + 2) * x * hg
      · push_cast
        linear_combination h1 + hg

lemma G_at_one : ∀ n : ℕ, G n 1 = 1
  | 0 => by simp [G]
  | 1 => by simp [G]
  | (n + 2) => by
      have h8 : (n : ℝ) + 8 ≠ 0 := by positivity
      apply mul_left_cancel₀ h8
      rw [G_rec, G_at_one (n + 1), G_at_one n]; ring

lemma G_neg (x : ℝ) : ∀ n : ℕ, G n (-x) = (-1) ^ n * G n x
  | 0 => by simp [G]
  | 1 => by simp [G]
  | (n + 2) => by
      have h8 : (n : ℝ) + 8 ≠ 0 := by positivity
      apply mul_left_cancel₀ h8
      rw [G_rec, G_neg x (n + 1), G_neg x n]
      linear_combination (-1) ^ n * -(G_rec n x) + (-1 : ℝ) ^ n * 2 * (((n : ℝ) + 8) * G (n + 2) x)
        - (-1 : ℝ) ^ n * 2 * (((n : ℝ) + 8) * G (n + 2) x)

/-- Sonin's monotone function: `G² + (1-x²) G'² / (ℓ(ℓ+7))` increases on `[0,1]`. -/
lemma G_sq_le_one (n : ℕ) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : G (n + 1) x ^ 2 ≤ 1 := by
  set N : ℝ := ((n : ℝ) + 1) * (n + 8) with hN
  have hNpos : 0 < N := by positivity
  let F : ℝ → ℝ := fun y => G (n + 1) y ^ 2 + (1 - y ^ 2) * dG (n + 1) y ^ 2 / N
  have hcont : Continuous F := by
    have := continuous_G (n + 1); have := continuous_dG (n + 1)
    simp only [F]; fun_prop
  have hder : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt F
      (14 * (((n : ℝ) + 1) / (n + 8)) * y * (G n y - y * G (n + 1) y) ^ 2 / (1 - y ^ 2) ^ 2) y := by
    intro y hy
    have hne : ∀ z ∈ Ioo (0 : ℝ) 1, (1 - z ^ 2) ≠ 0 := by
      intro z hz; have := hz.1; have := hz.2; nlinarith
    have hy0 := hne y hy
    obtain ⟨e1, e2⟩ := dG_both y n
    have e1' : dG (n + 1) y = ((n : ℝ) + 1) * (G n y - y * G (n + 1) y) / (1 - y ^ 2) := by
      field_simp; linear_combination e1
    have e2' : dG n y = ((n : ℝ) + 7) * (y * G n y - G (n + 1) y) / (1 - y ^ 2) := by
      field_simp; linear_combination e2
    have hr := (hasDerivAt_G n y).sub ((hasDerivAt_id' y).mul (hasDerivAt_G (n + 1) y))
    have hden : HasDerivAt (fun z : ℝ => 1 - z ^ 2) (-(2 * y)) y := by
      simpa using ((hasDerivAt_id' y).pow 2).const_sub 1
    have h := ((hasDerivAt_G (n + 1) y).pow 2).add
      (((hr.pow 2).const_mul (((n : ℝ) + 1) / (n + 8))).div hden hy0)
    have hn8 : (n : ℝ) + 8 ≠ 0 := by positivity
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
    · simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, e1', e2']
      field_simp
      ring
    · filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
      have hz0 := hne z hz
      obtain ⟨f1, -⟩ := dG_both z n
      have f1' : dG (n + 1) z = ((n : ℝ) + 1) * (G n z - z * G (n + 1) z) / (1 - z ^ 2) := by
        field_simp; linear_combination f1
      simp only [F, hN, f1', Pi.add_apply, Pi.div_apply, Pi.pow_apply, Pi.sub_apply,
        Pi.mul_apply]
      field_simp <;> ring
  have hmono : MonotoneOn F (Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hcont.continuousOn
    · intro y hy; rw [interior_Icc] at hy
      exact (hder y hy).differentiableAt.differentiableWithinAt
    · intro y hy; rw [interior_Icc] at hy
      rw [(hder y hy).deriv]
      have := hy.1
      positivity
  have h := hmono ⟨h0, h1⟩ ⟨zero_le_one, le_refl _⟩ h1
  simp only [F, G_at_one] at h
  have h2 : 0 ≤ (1 - x ^ 2) * dG (n + 1) x ^ 2 / N := by
    have : 0 ≤ 1 - x ^ 2 := by nlinarith
    positivity
  norm_num at h
  linarith

/-- `|G ℓ x| ≤ 1` on `[-1,1]`. -/
theorem abs_G_le (n : ℕ) {x : ℝ} (hx : |x| ≤ 1) : |G n x| ≤ 1 := by
  have key : ∀ y : ℝ, 0 ≤ y → y ≤ 1 → |G n y| ≤ 1 := by
    intro y h0 h1
    cases n with
    | zero => simp [G]
    | succ n => exact abs_le_one_iff_mul_self_le_one.2 (by have := G_sq_le_one n h0 h1; nlinarith)
  rcases le_total 0 x with h | h
  · exact key x h (by rwa [abs_of_nonneg h] at hx)
  · have h2 := key (-x) (by linarith) (by rwa [abs_of_nonpos h] at hx)
    rw [G_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at h2
    exact h2

/-- The `k`-th moment of spin `ℓ`. -/
noncomputable def mom (k n : ℕ) : ℝ := ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ 3 * (x ^ k * G n x)

lemma mom_zero_succ (n : ℕ) : mom 0 (n + 1) = 0 := by
  have hder : ∀ x : ℝ, HasDerivAt (fun x => (1 - x ^ 2) ^ 3 * (G n x - x * G (n + 1) x))
      (-((n : ℝ) + 8) * ((1 - x ^ 2) ^ 3 * (x ^ 0 * G (n + 1) x))) x := by
    intro x
    have hden : HasDerivAt (fun z : ℝ => 1 - z ^ 2) (-(2 * x)) x := by
      simpa using ((hasDerivAt_id' x).pow 2).const_sub 1
    have h := (hden.pow 3).mul
      ((hasDerivAt_G n x).sub ((hasDerivAt_id' x).mul (hasDerivAt_G (n + 1) x)))
    obtain ⟨e1, e2⟩ := dG_both x n
    refine h.congr_deriv ?_
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
    push_cast
    linear_combination (1 - x ^ 2) ^ 2 * e2 - x * (1 - x ^ 2) ^ 2 * e1
  have hc : Continuous fun x : ℝ =>
      (-((n : ℝ) + 8) * ((1 - x ^ 2) ^ 3 * (x ^ 0 * G (n + 1) x))) := by
    have := continuous_G (n + 1); fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -1) (b := 1)
    (fun x _ => hder x) (hc.intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at h
  have h8 : -((n : ℝ) + 8) ≠ 0 := by
    have : (0 : ℝ) < (n : ℝ) + 8 := by positivity
    exact neg_ne_zero.2 this.ne'
  have h' : -((n : ℝ) + 8) * mom 0 (n + 1) = 0 := by rw [mom, h]; norm_num
  exact (mul_eq_zero.1 h').resolve_left h8

/-- All moments of all spins are non-negative. -/
theorem mom_nonneg : ∀ k n : ℕ, 0 ≤ mom k n
  | 0, 0 => by
      rw [mom]
      apply intervalIntegral.integral_nonneg (by norm_num)
      intro x hx
      have : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      simp only [G_zero, pow_zero]; positivity
  | 0, (n + 1) => (mom_zero_succ n).ge
  | (k + 1), 0 => by
      have h := mom_nonneg k 1
      have e : mom (k + 1) 0 = mom k 1 := by
        simp only [mom, G_zero, G_one, pow_succ, mul_one]
      rw [e]; exact h
  | (k + 1), (n + 1) => by
      have h1 := mom_nonneg k (n + 2)
      have h2 := mom_nonneg k n
      have hint : ∀ j, IntervalIntegrable (fun x : ℝ => (1 - x ^ 2) ^ 3 * (x ^ k * G j x)) volume
          (-1) 1 := by
        intro j; have := continuous_G j
        exact Continuous.intervalIntegrable (by fun_prop) _ _
      have e : (2 * (n : ℝ) + 9) * mom (k + 1) (n + 1)
          = ((n : ℝ) + 8) * mom k (n + 2) + ((n : ℝ) + 1) * mom k n := by
        simp only [mom]
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_add ((hint _).const_mul _) ((hint _).const_mul _)]
        apply intervalIntegral.integral_congr
        intro x _
        simp only
        linear_combination -((1 - x ^ 2) ^ 3 * x ^ k) * G_rec n x
      have h3 : 0 ≤ (2 * (n : ℝ) + 9) * mom (k + 1) (n + 1) := by rw [e]; positivity
      exact nonneg_of_mul_nonneg_right h3 (by positivity)

end QGRf

#print axioms QGRf.abs_G_le
#print axioms QGRf.mom_nonneg
