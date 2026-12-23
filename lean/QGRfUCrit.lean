import QGRfAmp

/-! # Unitarity from Taylor coefficients (PROOF.md, Lemma 1)

If `F(x) = ∑ D_k x^{2k}` with `0 ≤ I_k ≤ Im D_k` and `|D_k|² ≤ I_k E_k`, then one inequality that does not
contain the spin, `A ∑ m_k E_k ≤ 2`, gives `|1 + i A F_ℓ| ≤ 1` for every spin `ℓ`. -/

open MeasureTheory Filter Topology Set

namespace QGRf

lemma mom_int (k l : ℕ) : IntervalIntegrable (fun x : ℝ => (1 - x ^ 2) ^ 3 * (x ^ k * G l x)) volume (-1) 1 := by
  have := continuous_G l
  exact Continuous.intervalIntegrable (by fun_prop) _ _

lemma mom_le_zero (k l : ℕ) : mom (2 * k) l ≤ mom (2 * k) 0 := by
  unfold mom
  refine intervalIntegral.integral_mono_on (by norm_num) (mom_int _ _) (mom_int _ _) fun x hx => ?_
  have h1 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have h2 := (abs_le.1 (abs_G_le l (abs_le.2 ⟨hx.1, hx.2⟩))).2
  have h3 : 0 ≤ x ^ (2 * k) := by rw [pow_mul]; positivity
  rw [G_zero]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 h3) (pow_nonneg h1 3)

lemma ae_lt : ∀ᵐ x : ℝ ∂volume, x ∈ uIoc (-1 : ℝ) 1 → |x| < 1 := by
  have h : ∀ᵐ x : ℝ ∂volume, x ≠ 1 := by simp [ae_iff, measure_singleton]
  filter_upwards [h] with x hx hm
  rw [uIoc_of_le (by norm_num)] at hm
  exact abs_lt.2 ⟨hm.1, lt_of_le_of_ne hm.2 hx⟩

/-- the partial wave of a power series is the series of the moments -/
lemma wave_hasSum {D : ℕ → ℂ} {F : ℝ → ℂ} {B : ℝ}
    (hF : ∀ x : ℝ, |x| < 1 → HasSum (fun k => D k * (x : ℂ) ^ (2 * k)) (F x)) (hB : ∀ k, ‖D k‖ ≤ B) (l : ℕ) :
    HasSum (fun k => ((mom (2 * k) l : ℝ) : ℂ) * D k) (partialWave l F) := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have key := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume) (a := (-1 : ℝ)) (b := 1)
    (F := fun (k : ℕ) (x : ℝ) => (((1 - x ^ 2) ^ 3 * G l x : ℝ) : ℂ) * (D k * (x : ℂ) ^ (2 * k)))
    (f := fun x : ℝ => (((1 - x ^ 2) ^ 3 * G l x : ℝ) : ℂ) * F x)
    (fun k x => B * ((1 - x ^ 2) ^ 3 * (x ^ 2) ^ k)) ?_ ?_ ?_ ?_ ?_
  · refine HasSum.congr_fun key fun k => ?_
    rw [mom, ← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun x _ => ?_
    push_cast; ring
  · intro k
    have := continuous_G l
    exact (Continuous.aestronglyMeasurable (by fun_prop))
  · intro k
    filter_upwards [ae_lt] with x hx hm
    have h1 : 0 ≤ 1 - x ^ 2 := by nlinarith [abs_lt.1 (hx hm)]
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_mul, abs_of_nonneg (pow_nonneg h1 3), pow_mul, sq_abs]
    calc (1 - x ^ 2) ^ 3 * |G l x| * (‖D k‖ * (x ^ 2) ^ k)
        ≤ (1 - x ^ 2) ^ 3 * 1 * (B * (x ^ 2) ^ k) := by
          have := abs_G_le l (hx hm).le
          have := hB k
          gcongr
      _ = _ := by ring
  · filter_upwards [ae_lt] with x hx hm
    have h1 : x ^ 2 < 1 := by nlinarith [abs_lt.1 (hx hm)]
    exact ((summable_geometric_of_lt_one (sq_nonneg x) h1).mul_left _).mul_left _
  · have hc : IntervalIntegrable (fun x : ℝ => B * (1 - x ^ 2) ^ 2) volume (-1) 1 :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    refine hc.congr_ae ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [ae_lt] with x hx hm
    have h1 : x ^ 2 < 1 := by nlinarith [abs_lt.1 (hx hm)]
    rw [tsum_mul_left, tsum_mul_left, tsum_geometric_of_lt_one (sq_nonneg x) h1]
    have : 1 - x ^ 2 ≠ 0 := by linarith
    field_simp
  · filter_upwards [ae_lt] with x hx hm
    exact (hF x (hx hm)).mul_left _

lemma mom_summable (l : ℕ) : Summable fun k => mom (2 * k) l := by
  have h := wave_hasSum (D := fun _ => 1) (F := fun x : ℝ => (1 - (x : ℂ) ^ 2)⁻¹) (B := 1) (fun x hx => ?_)
    (fun k => by simp) l
  · have := h.summable
    simp only [mul_one] at this
    exact Complex.summable_ofReal.1 this
  · have : ‖(x : ℂ) ^ 2‖ < 1 := by
      rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]; nlinarith [abs_nonneg x]
    simpa [pow_mul] using hasSum_geometric_of_norm_lt_one this

/-- **Unitarity for all spins from one inequality without spin.** -/
theorem unitary_of_coeff {D : ℕ → ℂ} {I E : ℕ → ℝ} {F : ℝ → ℂ} {A B : ℝ} (hA : 0 ≤ A)
    (hF : ∀ x : ℝ, |x| < 1 → HasSum (fun k => D k * (x : ℂ) ^ (2 * k)) (F x)) (hB : ∀ k, ‖D k‖ ≤ B)
    (hI : ∀ k, 0 ≤ I k) (hIm : ∀ k, I k ≤ (D k).im) (hE0 : ∀ k, 0 ≤ E k) (hE : ∀ k, ‖D k‖ ^ 2 ≤ I k * E k)
    (hS : Summable fun k => mom (2 * k) 0 * E k) (hA2 : A * ∑' k, mom (2 * k) 0 * E k ≤ 2) (l : ℕ) :
    ‖1 + Complex.I * ((A : ℂ) * partialWave l F)‖ ≤ 1 := by
  set a := partialWave l F with ha
  have hs := wave_hasSum hF hB l
  have m0 := fun k => mom_nonneg (2 * k) l
  have ms := mom_summable l
  have sI : Summable fun k => mom (2 * k) l * I k :=
    Summable.of_nonneg_of_le (fun k => mul_nonneg (m0 k) (hI k)) (fun k => mul_le_mul_of_nonneg_left
      ((hIm k).trans ((Complex.abs_im_le_norm _).trans' (le_abs_self _) |>.trans (hB k))) (m0 k)) (ms.mul_right B)
  have sD : Summable fun k => mom (2 * k) l * ‖D k‖ :=
    Summable.of_nonneg_of_le (fun k => mul_nonneg (m0 k) (norm_nonneg _))
      (fun k => mul_le_mul_of_nonneg_left (hB k) (m0 k)) (ms.mul_right B)
  have him : ∑' k, mom (2 * k) l * I k ≤ a.im := by
    have h1 := Complex.hasSum_im hs
    have h2 : HasSum (fun k => mom (2 * k) l * (D k).im) a.im := by
      refine HasSum.congr_fun h1 fun k => ?_
      simp
    exact hasSum_le (fun k => mul_le_mul_of_nonneg_left (hIm k) (m0 k)) sI.hasSum h2
  have hn : ‖a‖ ≤ ∑' k, mom (2 * k) l * ‖D k‖ := by
    rw [show a = _ from hs.tsum_eq.symm]
    have e : ∀ k, ‖((mom (2 * k) l : ℝ) : ℂ) * D k‖ = mom (2 * k) l * ‖D k‖ := fun k => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (m0 k)]
    refine (norm_tsum_le_tsum_norm (by simpa only [e] using sD)).trans (le_of_eq (tsum_congr e))
  have hcs : (∑' k, mom (2 * k) l * ‖D k‖) ^ 2 ≤ (∑' k, mom (2 * k) 0 * E k) * ∑' k, mom (2 * k) l * I k := by
    refine le_of_tendsto_of_tendsto' (sD.hasSum.pow 2) (Filter.Tendsto.mul hS.hasSum sI.hasSum) fun s => ?_
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun k _ => mul_nonneg (mom_nonneg _ _) (hE0 k))
      (fun k _ => mul_nonneg (m0 k) (hI k)) fun k _ => ?_
    have h1 := mul_le_mul_of_nonneg_left (hE k) (mul_nonneg (m0 k) (m0 k))
    have h2 := mul_le_mul_of_nonneg_right (mom_le_zero k l) (mul_nonneg (m0 k) (mul_nonneg (hI k) (hE0 k)))
    nlinarith [h1, h2]
  have hy : 0 ≤ ∑' k, mom (2 * k) l * I k := tsum_nonneg fun k => mul_nonneg (m0 k) (hI k)
  set Y := ∑' k, mom (2 * k) l * I k
  set Z := ∑' k, mom (2 * k) 0 * E k
  have h3 : ‖a‖ ^ 2 ≤ Z * Y := (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans hcs
  have h4 : A * ‖a‖ ^ 2 ≤ 2 * a.im := by nlinarith [mul_le_mul_of_nonneg_left h3 hA, mul_le_mul_of_nonneg_right hA2 hy]
  have h5 : ‖1 + Complex.I * ((A : ℂ) * a)‖ ^ 2 = 1 - 2 * A * a.im + A ^ 2 * ‖a‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
    simp; ring
  have h6 : ‖1 + Complex.I * ((A : ℂ) * a)‖ ^ 2 ≤ 1 := by rw [h5]; nlinarith [mul_le_mul_of_nonneg_left h4 hA]
  exact (sq_le_one_iff₀ (norm_nonneg _)).1 h6

end QGRf

#print axioms QGRf.unitary_of_coeff
