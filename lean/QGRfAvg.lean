import QGRfKin
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Prod

/-! # Gaussian averages in the logarithms of two variables

`avg v Φ y₁ y₂ = ∫∫ γ(h₁-y₁) γ(h₂-y₂) Φ(h₁,h₂) dh₁ dh₂`, `γ` the Gaussian density of variance `v`, for a
real function `Φ` of two real logarithms.  It is entire in `(y₁,y₂)`, and bounded on strips. -/

open MeasureTheory Filter Topology Set

namespace QGRf

/-! ## Laplace integrals are entire, jointly in two variables -/

/-- the monomial `y ↦ (L y)^n` as a multilinear map -/
noncomputable def powMap (n : ℕ) (L : ℂ × ℂ →L[ℂ] ℂ) : (ℂ × ℂ) [×n]→L[ℂ] ℂ :=
  (ContinuousMultilinearMap.mkPiAlgebraFin ℂ n ℂ).compContinuousLinearMap fun _ => L

lemma powMap_apply (n : ℕ) (L : ℂ × ℂ →L[ℂ] ℂ) (y : ℂ × ℂ) : powMap n L (fun _ => y) = L y ^ n := by
  simp [powMap, List.ofFn_const, List.prod_replicate]

lemma powMap_norm (n : ℕ) (L : ℂ × ℂ →L[ℂ] ℂ) : ‖powMap n L‖ ≤ ‖L‖ ^ n := by
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [ContinuousMultilinearMap.norm_mkPiAlgebraFin, one_mul]; simp

lemma powMap_continuous (n : ℕ) : Continuous (powMap n) := by
  have h : Continuous fun L : ℂ × ℂ →L[ℂ] ℂ =>
      ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℂ
        (fun _ : Fin n => ℂ × ℂ) (fun _ : Fin n => ℂ) ℂ (fun _ => L) :=
    (ContinuousMultilinearMap.cont _).comp (continuous_pi fun _ => continuous_id)
  exact h.clm_apply continuous_const

theorem analytic_laplace {α : Type*} [MeasurableSpace α] {μ : Measure α} {g : α → ℂ}
    {L : α → (ℂ × ℂ →L[ℂ] ℂ)} (hg : AEStronglyMeasurable g μ) (hL : AEStronglyMeasurable L μ)
    (hi : ∀ R : ℝ, Integrable (fun a => ‖g a‖ * Real.exp (R * ‖L a‖)) μ) :
    AnalyticOnNhd ℂ (fun y => ∫ a, g a * Complex.exp (L a y) ∂μ) univ := by
  let q : (n : ℕ) → α → ((ℂ × ℂ) [×n]→L[ℂ] ℂ) := fun n a =>
    (g a * (n.factorial : ℂ)⁻¹) • powMap n (L a)
  have qm : ∀ n, AEStronglyMeasurable (q n) μ := fun n =>
    (hg.mul aestronglyMeasurable_const).smul ((powMap_continuous n).comp_aestronglyMeasurable hL)
  have qb : ∀ (n : ℕ) (R : ℝ), 0 ≤ R → ∀ a, ‖q n a‖ * R ^ n ≤ ‖g a‖ * Real.exp (R * ‖L a‖) := by
    intro n R hR a
    have h1 := Real.pow_div_factorial_le_exp (R * ‖L a‖) (mul_nonneg hR (norm_nonneg (L a))) n
    have h2 := powMap_norm n (L a)
    have h3 : ‖q n a‖ = ‖g a‖ / n.factorial * ‖powMap n (L a)‖ := by
      simp only [q]; rw [norm_smul, norm_mul, norm_inv, Complex.norm_natCast, div_eq_mul_inv]
    rw [h3]
    calc ‖g a‖ / n.factorial * ‖powMap n (L a)‖ * R ^ n
        ≤ ‖g a‖ / n.factorial * ‖L a‖ ^ n * R ^ n := by gcongr
      _ = ‖g a‖ * ((R * ‖L a‖) ^ n / n.factorial) := by rw [mul_pow]; ring
      _ ≤ _ := by gcongr
  have qi : ∀ n, Integrable (q n) μ := fun n => by
    refine (hi 1).mono' (qm n) (Eventually.of_forall fun a => ?_)
    simpa using qb n 1 zero_le_one a
  let p : FormalMultilinearSeries ℂ (ℂ × ℂ) ℂ := fun n => ∫ a, q n a ∂μ
  have pb : ∀ (n : ℕ) (R : ℝ), 0 ≤ R →
      (∫ a, ‖q n a‖ ∂μ) * R ^ n ≤ ∫ a, ‖g a‖ * Real.exp (R * ‖L a‖) ∂μ := by
    intro n R hR
    rw [← integral_mul_const]
    exact integral_mono ((qi n).norm.mul_const _) (hi R) (qb n R hR)
  have ps : ∀ R : ℝ, 0 ≤ R → Summable fun n => (∫ a, ‖q n a‖ ∂μ) * R ^ n := by
    intro R hR
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left
        (∫ a, ‖g a‖ * Real.exp ((2 * R) * ‖L a‖) ∂μ))
    have h := mul_le_mul_of_nonneg_right (pb n (2 * R) (by positivity))
      (by positivity : (0 : ℝ) ≤ (1 / 2) ^ n)
    calc (∫ a, ‖q n a‖ ∂μ) * R ^ n
        = (∫ a, ‖q n a‖ ∂μ) * (2 * R) ^ n * (1 / 2) ^ n := by
          rw [mul_assoc, ← mul_pow]; congr 2; ring
      _ ≤ _ := h
  have hball : HasFPowerSeriesOnBall (fun y => ∫ a, g a * Complex.exp (L a y) ∂μ) p 0 ⊤ := by
    refine ⟨?_, ENNReal.zero_lt_top, ?_⟩
    · refine (p.radius_eq_top_of_summable_norm fun r => ?_).ge
      refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) (ps r r.2)
      gcongr
      exact norm_integral_le_integral_norm _
    · intro y _
      have e1 : ∀ n, p n (fun _ => y) = ∫ a, g a * ((L a y) ^ n * (n.factorial : ℂ)⁻¹) ∂μ := by
        intro n
        have h := ContinuousLinearMap.integral_comp_comm
          (ContinuousMultilinearMap.apply ℂ (fun _ : Fin n => ℂ × ℂ) ℂ (fun _ => y)) (qi n)
        have h' : p n (fun _ => y) = ∫ a, (q n a) (fun _ => y) ∂μ := h.symm
        rw [h']
        refine integral_congr_ae (Eventually.of_forall fun a => ?_)
        simp only [q, ContinuousMultilinearMap.smul_apply, powMap_apply, smul_eq_mul]
        ring
      have b1 : ∀ n a, ‖g a * ((L a y) ^ n * (n.factorial : ℂ)⁻¹)‖ ≤ ‖q n a‖ * ‖y‖ ^ n := by
        intro n a
        have h := (q n a).le_opNorm (fun _ => y)
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
        refine le_trans (le_of_eq ?_) h
        congr 1
        simp only [q, ContinuousMultilinearMap.smul_apply, powMap_apply, smul_eq_mul]
        ring
      have hLy : AEStronglyMeasurable (fun a => L a y) μ :=
        (ContinuousLinearMap.apply ℂ ℂ y).continuous.comp_aestronglyMeasurable hL
      have i1 : ∀ n : ℕ, Integrable (fun a => g a * ((L a y) ^ n * (n.factorial : ℂ)⁻¹)) μ := fun n =>
        ((qi n).norm.mul_const (‖y‖ ^ n)).mono' (hg.mul ((hLy.pow n).mul aestronglyMeasurable_const))
          (Eventually.of_forall (b1 n))
      have s1 : Summable fun n : ℕ => ∫ a, ‖g a * ((L a y) ^ n * (n.factorial : ℂ)⁻¹)‖ ∂μ := by
        refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
          (ps ‖y‖ (norm_nonneg y))
        rw [← integral_mul_const]
        exact integral_mono (i1 n).norm ((qi n).norm.mul_const _) (b1 n)
      have h := hasSum_integral_of_summable_integral_norm i1 s1
      simp only [e1, zero_add]
      have h2 : ∀ a, ∑' n : ℕ, g a * ((L a y) ^ n * (n.factorial : ℂ)⁻¹) = g a * Complex.exp (L a y) := by
        intro a
        simp only [← div_eq_mul_inv]
        rw [tsum_mul_left, Complex.exp_eq_exp_ℂ, (NormedSpace.expSeries_div_hasSum_exp (L a y)).tsum_eq]
      simpa only [h2] using h
  intro y _
  exact hball.analyticAt_of_mem (by simp)

end QGRf

#print axioms QGRf.analytic_laplace
