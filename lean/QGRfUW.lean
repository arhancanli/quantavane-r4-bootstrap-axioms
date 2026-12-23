import QGRfPhys

/-! # The energy factor on the imaginary axis (PROOF.md, Lemma 3)

`w = 1/(1 - c - i c R)`, `R = √(T-1)`, for `T > 1`.  `fI c R = Im w`. -/

namespace QGRf

noncomputable def fI (c R : ℝ) : ℝ := c * R / ((1 - c) ^ 2 + c ^ 2 * R ^ 2)
noncomputable def wI (c R : ℝ) : ℂ := 1 / (1 - c - Complex.I * (c * R))

variable {c R R' T : ℝ}

lemma den_pos (hc : c ≤ 1 / 10) : 0 < (1 - c) ^ 2 + c ^ 2 * R ^ 2 := by
  have : 0 < 1 - c := by linarith
  positivity

lemma wI_facts (h0 : 0 < c) (hc : c ≤ 1 / 10) (hR : 0 ≤ R) :
    (wI c R).im = fI c R ∧ ‖wI c R‖ ^ 2 * (c * R) = fI c R ∧ ‖wI c R‖ ≤ 10 / 9 := by
  have hd := den_pos (R := R) hc
  have n1 : Complex.normSq (1 - c - Complex.I * (c * R)) = (1 - c) ^ 2 + c ^ 2 * R ^ 2 := by
    rw [Complex.normSq_apply]; simp; ring
  have n2 : ‖wI c R‖ ^ 2 = 1 / ((1 - c) ^ 2 + c ^ 2 * R ^ 2) := by
    rw [wI, ← Complex.normSq_eq_norm_sq, one_div, Complex.normSq_inv, n1, one_div]
  refine ⟨?_, ?_, ?_⟩
  · rw [wI, one_div, Complex.inv_im, n1, fI]; simp
  · rw [n2, fI]; ring
  · refine le_of_sq_le_sq ?_ (by norm_num)
    rw [n2, div_le_iff₀ hd]
    nlinarith [mul_nonneg (sq_nonneg c) (sq_nonneg R)]

lemma fI_bounds (h0 : 0 < c) (hc : c ≤ 1 / 10) (hR : 0 ≤ R) :
    0 ≤ fI c R ∧ fI c R ≤ 13 / 10 * (c * R) ∧ c * R / (1 + (c * R) ^ 2) ≤ fI c R := by
  have hd := den_pos (R := R) hc
  have hcR : 0 ≤ c * R := by positivity
  refine ⟨by unfold fI; positivity, ?_, ?_⟩
  · rw [fI, div_le_iff₀ hd]
    have : 1 ≤ 13 / 10 * ((1 - c) ^ 2 + c ^ 2 * R ^ 2) := by nlinarith [mul_nonneg (sq_nonneg c) (sq_nonneg R)]
    nlinarith [mul_le_mul_of_nonneg_left this hcR]
  · rw [fI]
    exact div_le_div_of_nonneg_left hcR hd (by nlinarith)

/-- **More energy, not much less absorption**: `f(e^λ E) ≥ ½ e^{-λ} f(E)`; here `L = e^λ`. -/
theorem fI_scale (h0 : 0 < c) (hc : c ≤ 1 / 10) {L : ℝ} (hL : 1 ≤ L) (hT : 1 < T) :
    1 / 2 * fI c √(T - 1) ≤ L * fI c √(L ^ 2 * T - 1) := by
  set R := √(T - 1) with hR
  set S := √(L ^ 2 * T - 1) with hS
  have R0 : 0 < R := Real.sqrt_pos.2 (by linarith)
  have R2 : R ^ 2 = T - 1 := Real.sq_sqrt (by linarith)
  have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hL
  have S2 : S ^ 2 = L ^ 2 * T - 1 := Real.sq_sqrt (by nlinarith)
  have S0 : 0 ≤ S := Real.sqrt_nonneg _
  have RS : R ≤ S := Real.sqrt_le_sqrt (by nlinarith)
  have hS0 : 0 < S := R0.trans_le RS
  have hSL : S ^ 2 ≤ L ^ 2 * (1 + R ^ 2) := by rw [S2, R2]; linarith
  have d1 := den_pos (R := R) hc
  have d2 := den_pos (R := S) hc
  have c1 : 81 / 100 ≤ (1 - c) ^ 2 := by nlinarith
  have goal : 1 / 2 * R * ((1 - c) ^ 2 + c ^ 2 * S ^ 2) ≤ L * S * ((1 - c) ^ 2 + c ^ 2 * R ^ 2) := by
    have hc2 : c ^ 2 ≤ 1 / 100 := by nlinarith
    have p1 : 1 / 2 * R * (1 - c) ^ 2 ≤ 1 / 2 * (L * S) * (1 - c) ^ 2 := by
      have : R ≤ L * S := by nlinarith
      have := mul_le_mul_of_nonneg_right this (sq_nonneg (1 - c)); linarith
    have p2 : 1 / 2 * R * (c ^ 2 * S ^ 2) ≤ 1 / 2 * (L * S) * (1 - c) ^ 2 + L * S * (c ^ 2 * R ^ 2) := by
      have q1 : S ≤ L * (1 + R) := le_of_sq_le_sq (by linarith [mul_nonneg (sq_nonneg L) R0.le]) (by positivity)
      have q2 : R * S ≤ L * (R + R ^ 2) := by linarith [mul_le_mul_of_nonneg_left q1 R0.le]
      have q3 : R * (c ^ 2 * S ^ 2) ≤ c ^ 2 * (L * S) * (R + R ^ 2) := by
        linarith [mul_le_mul_of_nonneg_left q2 (mul_nonneg (sq_nonneg c) S0)]
      have q4 : c ^ 2 * (R + R ^ 2) ≤ (1 - c) ^ 2 + 2 * (c ^ 2 * R ^ 2) := by
        linarith [mul_nonneg (sq_nonneg c) (sq_nonneg (R - 1)), mul_nonneg (sq_nonneg c) (sq_nonneg R)]
      have q5 := mul_le_mul_of_nonneg_left q4 (by positivity : 0 ≤ L * S)
      linarith
    linarith
  rw [fI, fI, ← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ d1 d2]
  linarith [mul_le_mul_of_nonneg_left goal h0.le]

end QGRf

#print axioms QGRf.wI_facts
#print axioms QGRf.fI_scale
