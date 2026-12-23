import QGRfGauss
import Mathlib.Analysis.Complex.CauchyIntegral

/-! # Contour shift for Gaussian averages (Lemma av (b) of the paper) -/

open MeasureTheory Filter Topology Set

namespace QGRf

/-- **The average at a centre moved down by `i c` is the average of the values on the line `Im = -c`.** -/
theorem gauss_shift {v : ℝ} (hv : 0 < v) {φ : ℂ → ℂ} {c M : ℝ} (hc : 0 ≤ c)
    (hφc : ContinuousOn φ {z | -c ≤ z.im ∧ z.im ≤ 0})
    (hφd : DifferentiableOn ℂ φ {z | -c < z.im ∧ z.im < 0})
    (hb : ∀ z : ℂ, -c ≤ z.im → z.im ≤ 0 → ‖φ z‖ ≤ M) (y : ℂ) :
    ∫ h : ℝ, gk v ((h : ℂ) - (y - c * Complex.I)) * φ h
      = ∫ h : ℝ, gk v ((h : ℂ) - y) * φ ((h : ℂ) - c * Complex.I) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hb 0 (by simpa using hc) (by simp))
  set F : ℂ → ℂ := fun z => gk v (z - (y - c * Complex.I)) * φ z with hF
  have gd : Differentiable ℂ (gk v) := by unfold gk; fun_prop
  have Fc : ContinuousOn F {z | -c ≤ z.im ∧ z.im ≤ 0} :=
    (gd.continuous.comp (by fun_prop : Continuous fun z : ℂ => z - (y - c * Complex.I))).continuousOn.mul hφc
  have Fd : DifferentiableOn ℂ F {z | -c < z.im ∧ z.im < 0} := by
    refine DifferentiableOn.mul ?_ hφd
    exact (gd.comp (by fun_prop : Differentiable ℂ fun z : ℂ => z - (y - c * Complex.I))).differentiableOn
  -- integrability on the two lines
  have line : ∀ t : ℝ, -c ≤ t → t ≤ 0 → Integrable fun x : ℝ => F ((x : ℂ) + (t : ℂ) * Complex.I) := by
    intro t h1 h2
    have hi := ((gk_norm_integral hv (y - c * Complex.I - (t : ℂ) * Complex.I) 0).1.mul_const M)
    refine hi.mono' (Continuous.aestronglyMeasurable ?_) (Eventually.of_forall fun x => ?_)
    · refine Fc.comp_continuous (by fun_prop) fun x => ?_
      simp only [mem_setOf_eq, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im]
      constructor <;> linarith
    · have e : (x : ℂ) + (t : ℂ) * Complex.I - (y - c * Complex.I)
          = (x : ℂ) - (y - c * Complex.I - (t : ℂ) * Complex.I) := by ring
      simp only [hF]
      rw [norm_mul, e, zero_mul, Real.exp_zero, mul_one]
      refine mul_le_mul_of_nonneg_left (hb _ ?_ ?_) (norm_nonneg _) <;> simp <;> assumption
  -- the vertical sides
  set K : ℝ := (√(2 * Real.pi * v))⁻¹ * Real.exp ((|y.im| + c) ^ 2 / (2 * v)) * M with hK
  have side : ∀ T t : ℝ, t ∈ uIoc (-c) 0 →
      ‖F ((T : ℂ) + (t : ℂ) * Complex.I)‖ ≤ K * Real.exp (-(1 / (2 * v)) * (T - y.re) ^ 2) := by
    intro T t ht
    rw [uIoc_of_le (by linarith)] at ht
    have e : (T : ℂ) + (t : ℂ) * Complex.I - (y - c * Complex.I)
        = (T : ℂ) - (y - c * Complex.I - (t : ℂ) * Complex.I) := by ring
    simp only [hF]
    rw [norm_mul, e, gk_norm]
    have hre : (y - c * Complex.I - (t : ℂ) * Complex.I).re = y.re := by simp
    have him : (y - c * Complex.I - (t : ℂ) * Complex.I).im = y.im - c - t := by simp
    have hsq : (y.im - c - t) ^ 2 ≤ (|y.im| + c) ^ 2 := by
      apply sq_le_sq'
      · linarith [neg_abs_le y.im, ht.1, ht.2]
      · linarith [le_abs_self y.im, ht.1, ht.2]
    have hφ : ‖φ ((T : ℂ) + (t : ℂ) * Complex.I)‖ ≤ M := by
      refine hb _ ?_ ?_ <;> simp <;> linarith [ht.1, ht.2]
    rw [hre, him, Real.exp_add, hK]
    calc (√(2 * Real.pi * v))⁻¹ * (Real.exp ((y.im - c - t) ^ 2 / (2 * v))
          * Real.exp (-(1 / (2 * v)) * (T - y.re) ^ 2)) * ‖φ ((T : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ (√(2 * Real.pi * v))⁻¹ * (Real.exp ((|y.im| + c) ^ 2 / (2 * v))
          * Real.exp (-(1 / (2 * v)) * (T - y.re) ^ 2)) * M := by gcongr
      _ = _ := by ring
  have sq_top : ∀ r : ℝ, Tendsto (fun T : ℝ => K * Real.exp (-(1 / (2 * v)) * (T - r) ^ 2) * |0 - -c|)
      atTop (𝓝 0) := by
    intro r
    have h1 : Tendsto (fun T : ℝ => (T - r) ^ 2) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).comp (tendsto_atTop_add_const_right _ (-r) tendsto_id)
    have h2 : Tendsto (fun T : ℝ => -(1 / (2 * v)) * (T - r) ^ 2) atTop atBot :=
      h1.const_mul_atTop_of_neg (by have : 0 < 1 / (2 * v) := by positivity
                                    linarith)
    simpa using ((Real.tendsto_exp_atBot.comp h2).const_mul K).mul_const |0 - -c|
  have V1 : Tendsto (fun T : ℝ => ∫ t in (-c)..0, F ((T : ℂ) + (t : ℂ) * Complex.I)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun T => intervalIntegral.norm_integral_le_of_norm_le_const (side T)) (sq_top y.re)
  have V2 : Tendsto (fun T : ℝ => ∫ t in (-c)..0, F (((-T : ℝ) : ℂ) + (t : ℂ) * Complex.I)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun T => ?_) (sq_top (-y.re))
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (side (-T))).trans (le_of_eq ?_)
    congr 3; ring
  have H1 : ∀ t : ℝ, -c ≤ t → t ≤ 0 → Tendsto (fun T : ℝ => ∫ x in (-T)..T, F ((x : ℂ) + (t : ℂ) * Complex.I))
      atTop (𝓝 (∫ x : ℝ, F ((x : ℂ) + (t : ℂ) * Complex.I))) := fun t h1 h2 =>
    intervalIntegral_tendsto_integral (line t h1 h2) tendsto_neg_atTop_atBot tendsto_id
  have rect : ∀ T : ℝ, (∫ x in (-T)..T, F ((x : ℂ) + ((-c : ℝ) : ℂ) * Complex.I))
      - (∫ x in (-T)..T, F ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I))
      + Complex.I • (∫ t in (-c)..0, F ((T : ℂ) + (t : ℂ) * Complex.I))
      - Complex.I • (∫ t in (-c)..0, F (((-T : ℝ) : ℂ) + (t : ℂ) * Complex.I)) = 0 := by
    intro T
    have h := Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn F
      ⟨-T, -c⟩ ⟨T, 0⟩ (Fc.mono fun z hz => ?_) (Fd.mono fun z hz => ?_)
    · exact h
    · have := (Complex.mem_reProdIm.1 hz).2
      rw [uIcc_of_le (by linarith : -c ≤ 0)] at this; exact this
    · have := (Complex.mem_reProdIm.1 hz).2
      simp only [min_eq_left (by linarith : -c ≤ 0), max_eq_right (by linarith : -c ≤ 0)] at this
      exact this
  have lim := (((H1 (-c) le_rfl (by linarith)).sub (H1 0 (by linarith) le_rfl)).add
    (V1.const_smul Complex.I)).sub (V2.const_smul Complex.I)
  have h0 := tendsto_nhds_unique lim (tendsto_const_nhds.congr fun T => (rect T).symm)
  simp only [smul_zero, add_zero, sub_zero] at h0
  have h1 := sub_eq_zero.1 h0
  refine Eq.trans ?_ (h1.symm.trans ?_)
  · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp [hF]
  · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have e : (x : ℂ) + ((-c : ℝ) : ℂ) * Complex.I = (x : ℂ) - c * Complex.I := by push_cast; ring
    simp only [hF, e]; congr 2; ring

end QGRf

#print axioms QGRf.gauss_shift
