import QGRfUBdry
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! # The energy factor on the imaginary axis as a function of `Y = b ν s e^κ` -/

open MeasureTheory Set

namespace QGRf

noncomputable def wi (c Y : ℝ) : ℂ := wC c (-Complex.I * Y)

variable {c Y : ℝ}

lemma wi_low (h0 : 0 ≤ Y) (h1 : Y ≤ 1) : (wi c Y).im = 0 := by
  rw [wi, (wC_values (c := c)).2.1 Y h0 h1, Complex.ofReal_im]

lemma wi_high (h1 : 1 ≤ Y) : wi c Y = wI c √(Y ^ 2 - 1) := (wC_values (c := c)).2.2 Y h1

lemma quad_mem (h0 : 0 ≤ Y) : -Complex.I * (Y : ℂ) ∈ Quad := ⟨by simp, by simpa using h0⟩

lemma wi_nonneg (h0 : 0 < c) (hc : c ≤ 1 / 10) (hY : 0 ≤ Y) : 0 ≤ (wi c Y).im := by
  rcases le_total Y 1 with h | h
  · rw [wi_low hY h]
  · rw [wi_high h, (wI_facts h0 hc (Real.sqrt_nonneg _)).1]; exact (fI_bounds h0 hc (Real.sqrt_nonneg _)).1

theorem wi_facts (h0 : 0 < c) (hc : c ≤ 1 / 10) (hY : 0 ≤ Y) :
    ‖wi c Y‖ ≤ 10 / 9 ∧ (wi c Y).im ≤ 13 / 10 * (c * Y) * Y ^ 7 ∧
    (2 ≤ Y ^ 2 → ‖wi c Y‖ ^ 2 ≤ (wi c Y).im * (2 / (c * Y))) ∧
    (2 ≤ Y ^ 2 → c * Y / (2 * (1 + (c * Y) ^ 2)) ≤ (wi c Y).im) := by
  refine ⟨wC_le h0.le hc (quad_mem hY), ?_, fun h2 => ?_, fun h2 => ?_⟩
  · rcases le_total Y 1 with h | h
    · rw [wi_low hY h]; positivity
    · have hR : √(Y ^ 2 - 1) ≤ Y := Real.sqrt_le_iff.2 ⟨hY, by linarith⟩
      rw [wi_high h, (wI_facts h0 hc (Real.sqrt_nonneg _)).1]
      refine (fI_bounds h0 hc (Real.sqrt_nonneg _)).2.1.trans ?_
      have h7 : 1 ≤ Y ^ 7 := one_le_pow₀ h
      have hcY : 0 ≤ c * Y := by positivity
      have := mul_le_mul_of_nonneg_left hR h0.le
      nlinarith [mul_le_mul_of_nonneg_left h7 hcY]
  all_goals
    have h1 : 1 ≤ Y := by nlinarith
    have hY0 : 0 < Y := by linarith
    have hR : Y / 2 ≤ √(Y ^ 2 - 1) := Real.le_sqrt_of_sq_le (by nlinarith)
    have hR2 : √(Y ^ 2 - 1) ≤ Y := Real.sqrt_le_iff.2 ⟨hY, by linarith⟩
    have hR0 : 0 < √(Y ^ 2 - 1) := by linarith
    obtain ⟨a1, a2, -⟩ := wI_facts h0 hc (Real.sqrt_nonneg (Y ^ 2 - 1))
    obtain ⟨b1, -, b3⟩ := fI_bounds h0 hc (Real.sqrt_nonneg (Y ^ 2 - 1))
    rw [wi_high h1, a1]
    set R := √(Y ^ 2 - 1)
  · have e : fI c R = ‖wI c R‖ ^ 2 * (c * R) := a2.symm
    have hcY : 0 < c * Y := by positivity
    rw [e, mul_assoc]
    refine le_mul_of_one_le_right (sq_nonneg _) ?_
    rw [← mul_div_assoc, one_le_div hcY]; nlinarith
  · refine le_trans ?_ b3
    have q1 : c * Y / 2 ≤ c * R := by nlinarith
    have q2 : c * R ≤ c * Y := by nlinarith
    have q0 : 0 ≤ c * R := by positivity
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul q2 q2 q0 (by positivity : 0 ≤ c * Y), mul_nonneg q0 (sq_nonneg (c * Y)),
      mul_le_mul_of_nonneg_right q1 (sq_nonneg (c * R)), sq_nonneg (c * R),
      mul_le_mul_of_nonneg_right (by linarith : c * Y ≤ 2 * (c * R)) (by nlinarith : 0 ≤ 1 + (c * R) ^ 2),
      mul_le_mul_of_nonneg_left (by nlinarith : 1 + (c * R) ^ 2 ≤ 1 + (c * Y) ^ 2) (by linarith : 0 ≤ 2 * (c * R))]

theorem wi_scale (h0 : 0 < c) (hc : c ≤ 1 / 10) (hY : 0 ≤ Y) {L : ℝ} (hL : 1 ≤ L) :
    (wi c Y).im ≤ 2 * L * (wi c (L * Y)).im := by
  rcases le_or_gt Y 1 with h | h
  · rw [wi_low hY h]
    exact mul_nonneg (by linarith) (wi_nonneg h0 hc (by positivity))
  · have hLY : 1 ≤ L * Y := by nlinarith
    rw [wi_high h.le, wi_high hLY, (wI_facts h0 hc (Real.sqrt_nonneg _)).1, (wI_facts h0 hc (Real.sqrt_nonneg _)).1]
    have := fI_scale h0 hc hL (T := Y ^ 2) (by nlinarith)
    rw [mul_pow]; linarith

lemma wi_meas : Measurable fun q : ℝ × ℝ => wi q.1 q.2 := by
  have h : Measurable sq := by
    unfold sq
    exact measurable_const.mul ((by fun_prop : Measurable fun y : ℂ => -(1 + y ^ 2)).pow_const _)
  have h2 : Measurable fun q : ℝ × ℝ => sq (-Complex.I * (q.2 : ℂ)) :=
    h.comp (measurable_const.mul (Complex.measurable_ofReal.comp measurable_snd))
  unfold wi wC
  exact measurable_const.div (measurable_const.add ((Complex.measurable_ofReal.comp measurable_fst).mul
    (h2.sub measurable_const)))

end QGRf

#print axioms QGRf.wi_facts
#print axioms QGRf.wi_scale
#print axioms QGRf.wi_meas
