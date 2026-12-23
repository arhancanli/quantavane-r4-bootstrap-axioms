import QGRfUProf
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Real.Pi.Bounds

/-! # The measure `dμ_N(ν) γ(h) dh γ(κ) dκ` and domination (PROOF.md, Lemma 4)

No Gaussian tail is estimated: a region like `p < 13` is used as a pointwise bound by `e^{20|h|}`. -/

open MeasureTheory Filter Topology Set ProbabilityTheory

namespace QGRf

noncomputable def Gm : Measure ℝ := gaussianReal 0 16
instance : IsProbabilityMeasure Gm := by unfold Gm; infer_instance
instance (N : ℝ) : SFinite (muN N) := by unfold muN; infer_instance

/-- points `ω = ((ν, h), κ)` -/
noncomputable def Om (N : ℝ) : Measure ((ℝ × ℝ) × ℝ) := ((muN N).prod Gm).prod Gm
instance (N : ℝ) : SFinite (Om N) := by unfold Om; infer_instance

noncomputable def ea (x : ℝ) : ℝ := Real.exp (20 * |x|)
lemma ea_pos (x : ℝ) : 0 < ea x := Real.exp_pos _

lemma ea_int : Integrable ea Gm := by
  have h1 := integrable_exp_mul_gaussianReal (μ := 0) (v := 16) 20
  have h2 := integrable_exp_mul_gaussianReal (μ := 0) (v := 16) (-20)
  refine (h1.add h2).mono' (by unfold ea; fun_prop) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (ea_pos x).le, ea]
  show _ ≤ Real.exp (20 * x) + Real.exp (-20 * x)
  rcases abs_cases x with h | h
  · rw [h.1]; linarith [Real.exp_pos (-20 * x)]
  · rw [h.1, show 20 * -x = -20 * x by ring]; linarith [Real.exp_pos (20 * x)]

noncomputable def cG : ℝ := ∫ x, ea x ∂Gm
lemma cG_nonneg : 0 ≤ cG := integral_nonneg fun x => (ea_pos x).le

variable {N : ℝ}

lemma muN_ae (hN : 0 < N) : ∀ᵐ ν ∂(muN N), N / 3 ≤ ν := (flat_muN hN).supp

lemma Om_ae (hN : 0 < N) : ∀ᵐ ω ∂(Om N), N / 3 ≤ ω.1.1 := by
  have h1 : ∀ᵐ q ∂((muN N).prod Gm), N / 3 ≤ q.1 := Measure.quasiMeasurePreserving_fst.ae (muN_ae hN)
  exact Measure.quasiMeasurePreserving_fst.ae h1

theorem dom {E : Type*} [NormedAddCommGroup E] (hN : 0 < N) {F : (ℝ × ℝ) × ℝ → E}
    (hF : AEStronglyMeasurable F (Om N)) {G : ℝ → ℝ} (hG : Integrable G (muN N))
    (h : ∀ ν h κ : ℝ, N / 3 ≤ ν → ‖F ((ν, h), κ)‖ ≤ G ν * (ea h * ea κ)) :
    Integrable F (Om N) ∧ ∫ ω, ‖F ω‖ ∂(Om N) ≤ (∫ ν, G ν ∂(muN N)) * cG ^ 2 := by
  have i1 : Integrable (fun ω : (ℝ × ℝ) × ℝ => G ω.1.1 * ea ω.1.2 * ea ω.2) (Om N) :=
    (hG.mul_prod ea_int).mul_prod ea_int
  have hle : ∀ᵐ ω ∂(Om N), ‖F ω‖ ≤ G ω.1.1 * ea ω.1.2 * ea ω.2 := by
    filter_upwards [Om_ae hN] with ω hω
    have := h ω.1.1 ω.1.2 ω.2 hω
    rw [← mul_assoc] at this; exact this
  have i2 := i1.mono' hF hle
  refine ⟨i2, (integral_mono_ae i2.norm i1 hle).trans (le_of_eq ?_)⟩
  have e1 := integral_prod_mul (μ := (muN N).prod Gm) (ν := Gm) (fun q : ℝ × ℝ => G q.1 * ea q.2) ea
  have e2 := integral_prod_mul (μ := muN N) (ν := Gm) G ea
  rw [Om, e1, e2, cG]; ring

noncomputable def cB : ℝ := 4 + ∫ u in Ioi (0 : ℝ), ((1 + u) ^ 2)⁻¹

lemma cB_nonneg : 0 ≤ cB := by
  have : 0 ≤ ∫ u in Ioi (0 : ℝ), ((1 + u) ^ 2)⁻¹ := integral_nonneg fun u => by positivity
  unfold cB; linarith

lemma base (hN : 0 < N) {a : ℝ} (ha : 0 < a) : Integrable (fun ν => ((1 + a * ν) ^ 2)⁻¹) (muN N) ∧
    ∫ ν, ((1 + a * ν) ^ 2)⁻¹ ∂(muN N) ≤ a⁻¹ * cB := by
  have hi : IntegrableOn (fun u : ℝ => ((1 + u) ^ 2)⁻¹) (Ioi 0) := by
    refine int_of_bounds (by fun_prop) (p := 0) (q := -2) (by norm_num) (by norm_num) (fun u hu => ?_) fun u hu => ?_
    · rw [Real.rpow_zero, abs_of_nonneg (by positivity)]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
    · rw [abs_of_nonneg (by positivity), Real.rpow_neg hu.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hu.le (by linarith) 2)
  exact mu_scale (G := fun u => ((1 + u) ^ 2)⁻¹) (fun u hu => by positivity) hi (fun u hu => by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]; nlinarith) ha hN

/-- the form used everywhere -/
theorem dom1 {E : Type*} [NormedAddCommGroup E] (hN : 0 < N) {F : (ℝ × ℝ) × ℝ → E}
    (hF : AEStronglyMeasurable F (Om N)) {A a : ℝ} (hA : 0 ≤ A) (ha : 0 < a)
    (h : ∀ ν h κ : ℝ, N / 3 ≤ ν → ‖F ((ν, h), κ)‖ ≤ A * ((1 + a * ν) ^ 2)⁻¹ * (ea h * ea κ)) :
    Integrable F (Om N) ∧ ∫ ω, ‖F ω‖ ∂(Om N) ≤ A * a⁻¹ * (cB * cG ^ 2) := by
  obtain ⟨b1, b2⟩ := base hN ha
  obtain ⟨h1, h2⟩ := dom hN hF (b1.const_mul A) h
  refine ⟨h1, h2.trans ?_⟩
  rw [integral_const_mul]
  calc _ ≤ A * (a⁻¹ * cB) * cG ^ 2 := by gcongr
    _ = _ := by ring

lemma ea_mono {a x : ℝ} (ha : a ≤ 20) : Real.exp (a * |x|) ≤ ea x :=
  Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ha (abs_nonneg x))

/-- the density of `Gm` -/
lemma Gm_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) :
    ∫ x, f x ∂Gm = ∫ x, ((√(2 * Real.pi * 16))⁻¹ * Real.exp (-x ^ 2 / 32)) • f x := by
  rw [Gm, integral_gaussianReal_eq_integral_smul (by norm_num)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [gaussianPDFReal, sub_zero, NNReal.coe_ofNat]
  norm_num

/-- `Gm [0,1] ≥ 1/20` -/
lemma Gm_box : 1 / 20 ≤ Gm.real (Icc 0 1) := by
  have h := Gm_integral (fun x : ℝ => (Icc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) x)
  rw [integral_indicator_const _ measurableSet_Icc, smul_eq_mul, mul_one] at h
  rw [h]
  have e : (fun x : ℝ => ((√(2 * Real.pi * 16))⁻¹ * Real.exp (-x ^ 2 / 32)) • (Icc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) x)
      = (Icc (0 : ℝ) 1).indicator fun x => (√(2 * Real.pi * 16))⁻¹ * Real.exp (-x ^ 2 / 32) := by
    ext x; by_cases hx : x ∈ Icc (0 : ℝ) 1 <;> simp [hx]
  rw [e, integral_indicator measurableSet_Icc]
  have hs : √(2 * Real.pi * 16) ≤ 11 := Real.sqrt_le_iff.2 ⟨by norm_num, by nlinarith [Real.pi_lt_d2]⟩
  have hs0 : 0 < √(2 * Real.pi * 16) := by positivity
  have low : ∀ x ∈ Icc (0 : ℝ) 1, 1 / 20 ≤ (√(2 * Real.pi * 16))⁻¹ * Real.exp (-x ^ 2 / 32) := fun x hx => by
    have a : 31 / 32 ≤ Real.exp (-x ^ 2 / 32) := by
      have := Real.add_one_le_exp (-x ^ 2 / 32); nlinarith [hx.1, hx.2]
    have b : (11 : ℝ)⁻¹ ≤ (√(2 * Real.pi * 16))⁻¹ := inv_anti₀ hs0 hs
    calc (1 / 20 : ℝ) ≤ 11⁻¹ * (31 / 32) := by norm_num
      _ ≤ _ := by gcongr
  have hc : ContinuousOn (fun x : ℝ => (√(2 * Real.pi * 16))⁻¹ * Real.exp (-x ^ 2 / 32)) (Icc 0 1) := by fun_prop
  have := setIntegral_mono_on (μ := volume) (integrableOn_const (by simp) (by simp)) (hc.integrableOn_Icc) measurableSet_Icc low
  simpa using this

/-- the far left tail against the box `[0,1]` -/
theorem tail_box {φ : ℝ → ℝ} (hm : Measurable φ) {B : ℝ} (hB : ∀ κ, |φ κ| ≤ B) (h0 : ∀ κ, 0 ≤ φ κ)
    (hs : ∀ κ κ' : ℝ, κ ≤ κ' → φ κ ≤ 2 * Real.exp (κ' - κ) * φ κ') :
    ∫ κ, (Iio (-128 : ℝ)).indicator (fun κ => φ κ * Real.exp |κ / 32|) κ ∂Gm ≤
      1 / 1000 * ∫ κ, (Icc (0 : ℝ) 1).indicator φ κ ∂Gm := by
  set m := ∫ κ, (Icc (0 : ℝ) 1).indicator φ κ ∂Gm with hm'
  have hφi : Integrable φ Gm := Integrable.of_bound hm.aestronglyMeasurable B (Eventually.of_forall hB)
  have hi : Integrable ((Icc (0 : ℝ) 1).indicator φ) Gm := hφi.indicator measurableSet_Icc
  have m0 : 0 ≤ m := integral_nonneg fun κ => indicator_nonneg (fun x _ => h0 x) κ
  have key : ∀ κ : ℝ, κ ≤ 0 → φ κ ≤ 40 * Real.exp (1 - κ) * m := fun κ hκ => by
    have h1 : Gm.real (Icc 0 1) * φ κ ≤ 2 * Real.exp (1 - κ) * m := by
      have a : ∫ κ', (Icc (0 : ℝ) 1).indicator (fun _ => φ κ) κ' ∂Gm ≤
          ∫ κ', 2 * Real.exp (1 - κ) * (Icc (0 : ℝ) 1).indicator φ κ' ∂Gm := by
        refine integral_mono ((integrable_const _).indicator measurableSet_Icc) (hi.const_mul _) fun κ' => ?_
        by_cases hx : κ' ∈ Icc (0 : ℝ) 1
        · simp only [hx, indicator_of_mem]
          refine (hs κ κ' (hκ.trans hx.1)).trans ?_
          have := h0 κ'
          gcongr; exact hx.2
        · simp [hx]
      rw [integral_indicator_const _ measurableSet_Icc, smul_eq_mul, integral_const_mul] at a
      exact a
    have h2 := mul_le_mul_of_nonneg_right Gm_box (h0 κ)
    linarith
  have hg : Integrable (fun κ : ℝ => Real.exp (-9 * κ)) Gm := integrable_exp_mul_gaussianReal _
  have hv : ∫ κ, Real.exp (-9 * κ) ∂Gm = Real.exp 648 := by
    have := congrFun (mgf_id_gaussianReal (μ := 0) (v := 16)) (-9)
    rw [mgf] at this
    calc _ = _ := this
      _ = _ := by congr 1; norm_num
  calc _ ≤ ∫ κ, 40 * m * Real.exp (-1000) * Real.exp (-9 * κ) ∂Gm := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun κ => indicator_nonneg
          (fun x _ => mul_nonneg (h0 x) (Real.exp_pos _).le) κ) (hg.const_mul _) (Eventually.of_forall fun κ => ?_)
        by_cases hx : κ ∈ Iio (-128 : ℝ)
        · have hx' : κ < -128 := hx
          simp only [hx, indicator_of_mem]
          have e1 : |κ / 32| = -κ / 32 := by rw [abs_of_nonpos (by linarith)]; ring
          calc _ ≤ 40 * Real.exp (1 - κ) * m * Real.exp |κ / 32| := by gcongr; exact key κ (by linarith)
            _ = 40 * m * Real.exp (1 - κ + -κ / 32) := by rw [Real.exp_add, e1]; ring
            _ ≤ 40 * m * Real.exp (-1000 + -9 * κ) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by positivity)
            _ = _ := by rw [Real.exp_add]; ring
        · simp only [hx, not_false_eq_true, indicator_of_notMem]; positivity
    _ = 40 * Real.exp (-352) * m := by
        rw [integral_const_mul, hv, show (-352 : ℝ) = -1000 + 648 by norm_num, Real.exp_add]; ring
    _ ≤ _ := by
        gcongr
        have : (353 : ℝ) ^ 2 ≤ Real.exp 352 := by
          have h := Real.add_one_le_exp (88 : ℝ)
          calc (353 : ℝ) ^ 2 ≤ (88 + 1) ^ 4 := by norm_num
            _ ≤ Real.exp 88 ^ 4 := by gcongr
            _ = Real.exp 352 := by rw [← Real.exp_nat_mul]; norm_num
        have h2 : Real.exp (-352) ≤ (353 ^ 2 : ℝ)⁻¹ := by rw [Real.exp_neg]; exact inv_anti₀ (by norm_num) this
        calc _ ≤ 40 * (353 ^ 2 : ℝ)⁻¹ := by gcongr
          _ ≤ _ := by norm_num

end QGRf

#print axioms QGRf.dom1
#print axioms QGRf.Gm_box
#print axioms QGRf.tail_box
