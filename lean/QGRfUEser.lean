import QGRfPhys
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! # The Taylor coefficients of the Gaussian factor (PROOF.md, Lemma 2, Step 3), `v = 16`

`e(z) = exp(-ℓ(z)²/32)`, `ℓ(z) = ½ ln((3+z)/4)`: `e(z) = 1 + ∑ c_j z^j` with `|c_j| ≤ (1/7) 2^{-j}`. -/

open Metric Set

namespace QGRf

noncomputable def ef (z : ℂ) : ℂ := Complex.exp (-(Complex.log ((3 + z) / 4) / 2) ^ 2 / 32) - 1

lemma ef_slit {z : ℂ} (hz : ‖z‖ < 3) : (3 + z) / 4 ∈ Complex.slitPlane := by
  refine Or.inl ?_
  have h := (abs_le.1 (Complex.abs_re_le_norm z)).1
  have e : ((3 + z) / 4).re = (3 + z.re) / 4 := by
    rw [show (3 + z) / 4 = ((1 / 4 : ℝ) : ℂ) * (3 + z) by push_cast; ring, Complex.re_ofReal_mul]; simp; ring
  rw [e]; linarith

lemma ef_diff : DifferentiableOn ℂ ef (ball 0 3) := by
  intro z hz
  have h := ef_slit (mem_ball_zero_iff.1 hz)
  have h1 : DifferentiableAt ℂ (fun z : ℂ => (3 + z) / 4) z := by fun_prop
  have h2 := h1.clog h
  unfold ef
  exact (((((h2.div_const 2).pow 2).neg).div_const 32).cexp.sub_const 1).differentiableWithinAt

lemma ef_bound {z : ℂ} (hz : ‖z‖ = 2) : ‖ef z‖ ≤ 1 / 7 := by
  set w := (3 + z) / 4 with hw
  have hs := ef_slit (z := z) (by rw [hz]; norm_num)
  have n1 : 1 / 4 ≤ ‖w‖ := by
    have := norm_sub_norm_le (3 : ℂ) (-z)
    rw [hw, norm_div]; norm_num at this ⊢; rw [hz] at this; linarith
  have n2 : ‖w‖ ≤ 5 / 4 := by
    have := norm_add_le (3 : ℂ) z
    rw [hw, norm_div]; norm_num at this ⊢; rw [hz] at this; linarith
  have hw0 : 0 < ‖w‖ := by linarith
  have l1 : |(Complex.log w).re| ≤ 1.4 := by
    rw [Complex.log_re, abs_le]
    constructor
    · have h1 := Real.log_le_log (by norm_num) n1
      have h2 : Real.log (1 / 4) = -(2 * Real.log 2) := by
        rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
      have := Real.log_two_lt_d9; linarith
    · have := Real.log_le_sub_one_of_pos hw0; linarith
  have l2 : |(Complex.log w).im| ≤ 1.6 := by
    rw [Complex.log_im]
    have := (Complex.abs_arg_lt_pi_div_two_iff (z := w)).2 (Or.inl (by
      rcases hs with h | h
      · exact h
      · have e : (3 + z) / 4 = ((1 / 4 : ℝ) : ℂ) * (3 + z) := by push_cast; ring
        have hh := (abs_le.1 (Complex.abs_re_le_norm z)).1
        rw [hw, e, Complex.re_ofReal_mul]; simp; linarith))
    have := Real.pi_lt_d2; linarith
  have l3 : ‖Complex.log w‖ ^ 2 ≤ 4.52 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    nlinarith [abs_le.1 l1, abs_le.1 l2, sq_abs (Complex.log w).re, sq_abs (Complex.log w).im,
      abs_nonneg (Complex.log w).re, abs_nonneg (Complex.log w).im]
  have l4 : ‖-(Complex.log w / 2) ^ 2 / 32‖ ≤ 1 / 14 := by
    rw [norm_div, norm_neg, norm_pow, norm_div]; norm_num; nlinarith
  have := Complex.norm_exp_sub_one_le (x := -(Complex.log w / 2) ^ 2 / 32) (l4.trans (by norm_num))
  unfold ef
  rw [← hw]; linarith

theorem eser_exists : ∃ c : ℕ → ℝ, (∀ j, |c j| ≤ 1 / 7 * (1 / 2) ^ j) ∧ ∀ x : ℝ, |x| < 1 →
    HasSum (fun j => c j * x ^ j) (Real.exp (-(Real.log ((3 + x) / 4) / 2) ^ 2 / 32) - 1) := by
  refine ⟨fun j => (((j.factorial : ℂ))⁻¹ * iteratedDeriv j ef 0).re, fun j => ?_, fun x hx => ?_⟩
  · have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (c := 0) (R := 2) (C := 1 / 7) (f := ef) j
      (by norm_num) ((ef_diff.mono (closedBall_subset_ball (by norm_num))).diffContOnCl_ball (le_refl _))
      fun z hz => ef_bound (by simpa using hz)
    refine (Complex.abs_re_le_norm _).trans ?_
    have hj : (0 : ℝ) < j.factorial := by exact_mod_cast j.factorial_pos
    rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hj]
    refine h.trans (le_of_eq ?_)
    rw [one_div_pow]; ring
  · have h := Complex.hasSum_taylorSeries_on_ball (c := 0) (r := 3) (z := (x : ℂ)) ef_diff (by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; norm_num; linarith)
    have h2 := Complex.hasSum_re h
    have e : (ef (x : ℂ)).re = Real.exp (-(Real.log ((3 + x) / 4) / 2) ^ 2 / 32) - 1 := by
      have hp : 0 ≤ (3 + x) / 4 := by linarith [(abs_lt.1 hx).1]
      have : ef (x : ℂ) = ((Real.exp (-(Real.log ((3 + x) / 4) / 2) ^ 2 / 32) - 1 : ℝ) : ℂ) := by
        unfold ef; push_cast [Complex.ofReal_log hp]; ring_nf
      rw [this, Complex.ofReal_re]
    rw [e] at h2
    refine HasSum.congr_fun h2 fun j => ?_
    rw [sub_zero, smul_eq_mul, smul_eq_mul, ← Complex.ofReal_pow, ← mul_assoc, mul_comm _ (((x ^ j : ℝ) : ℂ)), mul_assoc,
      Complex.re_ofReal_mul]; ring

end QGRf

#print axioms QGRf.eser_exists
