import QGRfAvg

/-! # Gaussian averages: exact values, bounds on strips, analyticity -/

open MeasureTheory Filter Topology Set

namespace QGRf

/-- the Gaussian density of variance `v`, at complex argument -/
noncomputable def gk (v : ℝ) (z : ℂ) : ℂ :=
  (((√(2 * Real.pi * v))⁻¹ : ℝ) : ℂ) * Complex.exp ((((-(1 / (2 * v)) : ℝ)) : ℂ) * z ^ 2)

/-- the average of `Φ` over two Gaussian logarithms with (complex) centres `y₁`, `y₂` -/
noncomputable def avg (v : ℝ) (Φ : ℝ × ℝ → ℝ) (y1 y2 : ℂ) : ℂ :=
  ∫ h : ℝ × ℝ, gk v ((h.1 : ℂ) - y1) * gk v ((h.2 : ℂ) - y2) * (Φ h : ℂ)

lemma gk_continuous (v : ℝ) : Continuous (gk v) := by unfold gk; fun_prop

lemma gk_form {v : ℝ} (hv : 0 < v) (y p : ℂ) (h : ℝ) :
    gk v ((h : ℂ) - y) * Complex.exp (p * h) = (((√(2 * Real.pi * v))⁻¹ : ℝ) : ℂ) *
      Complex.exp (((-(1 / (2 * v)) : ℝ) : ℂ) * (h : ℂ) ^ 2 + (y / v + p) * h + -(y ^ 2 / (2 * v))) := by
  have hv' : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hv.ne'
  rw [gk, mul_assoc, ← Complex.exp_add]; congr 2; push_cast; field_simp; ring

lemma gk_integral {v : ℝ} (hv : 0 < v) (y p : ℂ) :
    Integrable (fun h : ℝ => gk v ((h : ℂ) - y) * Complex.exp (p * h)) ∧
    ∫ h : ℝ, gk v ((h : ℂ) - y) * Complex.exp (p * h) = Complex.exp (p * y + p ^ 2 * v / 2) := by
  have hv' : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hv.ne'
  have hb : (((-(1 / (2 * v)) : ℝ)) : ℂ).re < 0 := by
    rw [Complex.ofReal_re]; have : 0 < 1 / (2 * v) := by positivity
    linarith
  simp only [gk_form hv]
  refine ⟨(integrable_cexp_quadratic' hb _ _).const_mul _, ?_⟩
  rw [integral_const_mul, integral_cexp_quadratic hb]
  have h0 : 0 < 2 * Real.pi * v := by positivity
  have e1 : (Real.pi : ℂ) / -(((-(1 / (2 * v)) : ℝ)) : ℂ) = ((2 * Real.pi * v : ℝ) : ℂ) := by
    push_cast; field_simp
  rw [e1, ofReal_half h0.le, ← mul_assoc, ← Complex.ofReal_mul,
    inv_mul_cancel₀ (Real.sqrt_pos.2 h0).ne', Complex.ofReal_one, one_mul]
  congr 1; push_cast; field_simp; ring

lemma gk_norm (v : ℝ) (y : ℂ) (h : ℝ) :
    ‖gk v ((h : ℂ) - y)‖ = (√(2 * Real.pi * v))⁻¹ *
      Real.exp (y.im ^ 2 / (2 * v) + -(1 / (2 * v)) * (h - y.re) ^ 2) := by
  rw [gk, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    Complex.norm_exp, Complex.re_ofReal_mul]
  congr 2
  simp only [pow_two, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

lemma gk_norm_integral {v : ℝ} (hv : 0 < v) (y : ℂ) (r : ℝ) :
    Integrable (fun h : ℝ => ‖gk v ((h : ℂ) - y)‖ * Real.exp (r * h)) ∧
    ∫ h : ℝ, ‖gk v ((h : ℂ) - y)‖ * Real.exp (r * h)
      = Real.exp (y.im ^ 2 / (2 * v) + r * y.re + r ^ 2 * v / 2) := by
  have key : ∀ h : ℝ, ((‖gk v ((h : ℂ) - y)‖ * Real.exp (r * h) : ℝ) : ℂ)
      = ((Real.exp (y.im ^ 2 / (2 * v)) : ℝ) : ℂ)
        * (gk v ((h : ℂ) - (y.re : ℂ)) * Complex.exp ((r : ℂ) * h)) := by
    intro h
    rw [gk_norm, gk, Real.exp_add]; push_cast; ring
  obtain ⟨i, e⟩ := gk_integral hv (y.re : ℂ) (r : ℂ)
  have i' := i.const_mul ((Real.exp (y.im ^ 2 / (2 * v)) : ℝ) : ℂ)
  simp only [← key] at i'
  have i2 : Integrable (fun h : ℝ => ‖gk v ((h : ℂ) - y)‖ * Real.exp (r * h)) := by
    refine i'.re.congr (Eventually.of_forall fun h => ?_)
    exact Complex.ofReal_re _
  refine ⟨i2, ?_⟩
  apply Complex.ofReal_injective
  refine (integral_ofReal (𝕜 := ℂ)).symm.trans ?_
  refine (integral_congr_ae (Eventually.of_forall fun h => key h)).trans ?_
  rw [integral_const_mul, e, Complex.ofReal_exp, ← Complex.exp_add, Complex.ofReal_exp]
  congr 1; push_cast; ring

/-- **Bound on strips**: a sum of exponentials in the logarithms (powers) is reproduced by the average, up
to a constant that depends only on the imaginary parts. -/
theorem avg_norm_le {v : ℝ} (hv : 0 < v) {Φ : ℝ × ℝ → ℝ} (hm : Measurable Φ) (S : Finset (ℝ × ℝ))
    {K : ℝ} (hb : ∀ h : ℝ × ℝ, |Φ h| ≤ ∑ e ∈ S, K * Real.exp (e.1 * h.1 + e.2 * h.2)) (y1 y2 : ℂ) :
    Integrable (fun h : ℝ × ℝ => gk v ((h.1 : ℂ) - y1) * gk v ((h.2 : ℂ) - y2) * (Φ h : ℂ)) ∧
    ‖avg v Φ y1 y2‖ ≤ ∑ e ∈ S, K * (Real.exp (y1.im ^ 2 / (2 * v) + e.1 * y1.re + e.1 ^ 2 * v / 2)
      * Real.exp (y2.im ^ 2 / (2 * v) + e.2 * y2.re + e.2 ^ 2 * v / 2)) := by
  set D : ℝ × ℝ → ℝ × ℝ → ℝ := fun e h => K * ((‖gk v ((h.1 : ℂ) - y1)‖ * Real.exp (e.1 * h.1))
    * (‖gk v ((h.2 : ℂ) - y2)‖ * Real.exp (e.2 * h.2))) with hD
  have iD : ∀ e, Integrable (D e) := fun e =>
    ((gk_norm_integral hv y1 e.1).1.mul_prod (gk_norm_integral hv y2 e.2).1).const_mul K
  have eD : ∀ e, ∫ h, D e h = K * (Real.exp (y1.im ^ 2 / (2 * v) + e.1 * y1.re + e.1 ^ 2 * v / 2)
      * Real.exp (y2.im ^ 2 / (2 * v) + e.2 * y2.re + e.2 ^ 2 * v / 2)) := by
    intro e
    rw [hD]; simp only []
    rw [integral_const_mul, ← (gk_norm_integral hv y1 e.1).2, ← (gk_norm_integral hv y2 e.2).2,
      Measure.volume_eq_prod]
    congr 1
    exact integral_prod_mul (fun h : ℝ => ‖gk v ((h : ℂ) - y1)‖ * Real.exp (e.1 * h))
      (fun h : ℝ => ‖gk v ((h : ℂ) - y2)‖ * Real.exp (e.2 * h))
  have hle : ∀ h : ℝ × ℝ, ‖gk v ((h.1 : ℂ) - y1) * gk v ((h.2 : ℂ) - y2) * (Φ h : ℂ)‖
      ≤ ∑ e ∈ S, D e h := by
    intro h
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left (hb h) (by positivity)).trans (le_of_eq ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [hD, Real.exp_add]; ring
  have iS : Integrable fun h => ∑ e ∈ S, D e h := integrable_finset_sum _ fun e _ => iD e
  have ms : AEStronglyMeasurable
      (fun h : ℝ × ℝ => gk v ((h.1 : ℂ) - y1) * gk v ((h.2 : ℂ) - y2) * (Φ h : ℂ)) volume := by
    refine AEStronglyMeasurable.mul (Continuous.aestronglyMeasurable ?_)
      (Complex.measurable_ofReal.comp hm).aestronglyMeasurable
    exact ((gk_continuous v).comp (by fun_prop)).mul ((gk_continuous v).comp (by fun_prop))
  refine ⟨iS.mono' ms (Eventually.of_forall hle), ?_⟩
  refine (norm_integral_le_of_norm_le iS (Eventually.of_forall hle)).trans (le_of_eq ?_)
  rw [integral_finset_sum _ fun e _ => iD e]
  exact Finset.sum_congr rfl fun e _ => eD e

/-- the average of a power is the power, up to an explicit factor -/
lemma avg_exp {v : ℝ} (hv : 0 < v) (p q : ℝ) (y1 y2 : ℂ) :
    avg v (fun h => Real.exp (p * h.1 + q * h.2)) y1 y2
      = Complex.exp (p * y1 + p ^ 2 * v / 2) * Complex.exp (q * y2 + q ^ 2 * v / 2) := by
  rw [← (gk_integral hv y1 p).2, ← (gk_integral hv y2 q).2, avg, Measure.volume_eq_prod,
    ← integral_prod_mul (fun h : ℝ => gk v ((h : ℂ) - y1) * Complex.exp (p * h))
      (fun h : ℝ => gk v ((h : ℂ) - y2) * Complex.exp (q * h))]
  refine integral_congr_ae (Eventually.of_forall fun h => ?_)
  simp only [Real.exp_add]; push_cast; ring

/-- **The average of a bounded function is entire, jointly in the two centres.** -/
theorem avg_analytic {v : ℝ} (hv : 0 < v) {Φ : ℝ × ℝ → ℝ} (hm : Measurable Φ) (h1 : ∀ h, |Φ h| ≤ 1) :
    AnalyticOnNhd ℂ (fun y : ℂ × ℂ => avg v Φ y.1 y.2) univ := by
  have hv' : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hv.ne'
  set g : ℝ × ℝ → ℂ := fun h => gk v ((h.1 : ℂ) - 0) * gk v ((h.2 : ℂ) - 0) * (Φ h : ℂ) with hg
  set L : ℝ × ℝ → (ℂ × ℂ →L[ℂ] ℂ) := fun h =>
    ((h.1 / v : ℝ) : ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ + ((h.2 / v : ℝ) : ℂ) • ContinuousLinearMap.snd ℂ ℂ ℂ
    with hL
  have gm : AEStronglyMeasurable g volume := by
    have := (avg_norm_le hv hm {(0, 0)} (K := 1) (by simpa using h1) 0 0).1.aestronglyMeasurable
    exact this
  have Lm : AEStronglyMeasurable L volume := by
    apply Continuous.aestronglyMeasurable; rw [hL]; fun_prop
  have Ln : ∀ h : ℝ × ℝ, ‖L h‖ ≤ |h.1| / v + |h.2| / v := by
    intro h
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;>
    · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hv]
      refine mul_le_of_le_one_right (by positivity) ?_
      first
        | exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by
            rw [one_mul]; exact norm_fst_le y
        | exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by
            rw [one_mul]; exact norm_snd_le y
  have ex : ∀ r x : ℝ, 0 ≤ r → Real.exp (r * |x|) ≤ Real.exp (r * x) + Real.exp (-r * x) := by
    intro r x _
    rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
    · linarith [Real.exp_pos (-r * x)]
    · rw [show r * -x = -r * x by ring]; linarith [Real.exp_pos (r * x)]
  have hi : ∀ R : ℝ, Integrable (fun h => ‖g h‖ * Real.exp (R * ‖L h‖)) volume := by
    intro R
    set r := |R| / v with hr
    have hr0 : 0 ≤ r := by positivity
    have i1 : Integrable fun h : ℝ => ‖gk v ((h : ℂ) - 0)‖ * (Real.exp (r * h) + Real.exp (-r * h)) := by
      simp only [mul_add]
      exact (gk_norm_integral hv 0 r).1.add (gk_norm_integral hv 0 (-r)).1
    refine (i1.mul_prod i1).mono' (gm.norm.mul
      (Real.continuous_exp.comp_aestronglyMeasurable (Lm.norm.const_mul R)))
      (Eventually.of_forall fun h => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), hg]
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have b1 : Real.exp (R * ‖L h‖) ≤ Real.exp (r * |h.1|) * Real.exp (r * |h.2|) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.2
      calc R * ‖L h‖ ≤ |R| * ‖L h‖ := by gcongr; exact le_abs_self R
        _ ≤ |R| * (|h.1| / v + |h.2| / v) := by gcongr; exact Ln h
        _ = _ := by rw [hr]; ring
    calc ‖gk v ((h.1 : ℂ) - 0)‖ * ‖gk v ((h.2 : ℂ) - 0)‖ * |Φ h| * Real.exp (R * ‖L h‖)
        ≤ ‖gk v ((h.1 : ℂ) - 0)‖ * ‖gk v ((h.2 : ℂ) - 0)‖ * 1
          * ((Real.exp (r * h.1) + Real.exp (-r * h.1)) * (Real.exp (r * h.2) + Real.exp (-r * h.2))) := by
          gcongr
          · exact h1 h
          · exact b1.trans (by gcongr; exacts [ex r _ hr0, ex r _ hr0])
      _ = _ := by ring
  have hmain := analytic_laplace gm Lm hi
  have e : (fun y : ℂ × ℂ => avg v Φ y.1 y.2) = fun y => Complex.exp (((-(1 / (2 * v)) : ℝ) : ℂ)
      * (y.1 ^ 2 + y.2 ^ 2)) * ∫ h, g h * Complex.exp (L h y) := by
    funext y
    rw [avg, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun h => ?_)
    have e1 : ∀ (x : ℝ) (z : ℂ), gk v ((x : ℂ) - z) = gk v ((x : ℂ) - 0)
        * Complex.exp (((-(1 / (2 * v)) : ℝ) : ℂ) * z ^ 2) * Complex.exp (((x / v : ℝ) : ℂ) * z) := by
      intro x z
      have e3 : Complex.exp (((-(1 / (2 * v)) : ℝ) : ℂ) * ((x : ℂ) - z) ^ 2)
          = Complex.exp (((-(1 / (2 * v)) : ℝ) : ℂ) * ((x : ℂ) - 0) ^ 2)
            * Complex.exp (((-(1 / (2 * v)) : ℝ) : ℂ) * z ^ 2) * Complex.exp (((x / v : ℝ) : ℂ) * z) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; field_simp; ring
      rw [gk, gk, e3]; ring
    have e2 : L h y = ((h.1 / v : ℝ) : ℂ) * y.1 + ((h.2 / v : ℝ) : ℂ) * y.2 := by simp [hL]
    simp only [hg]
    rw [e1 h.1 y.1, e1 h.2 y.2, e2, mul_add, Complex.exp_add, Complex.exp_add]; ring
  rw [e]
  intro y hy
  refine AnalyticAt.mul ?_ (hmain y hy)
  exact (analyticAt_const.mul ((analyticAt_fst.pow 2).add (analyticAt_snd.pow 2))).cexp

end QGRf

#print axioms QGRf.avg_norm_le
#print axioms QGRf.avg_exp
#print axioms QGRf.avg_analytic
