import QGRfUFac
import QGRfUPsB
import QGRfUInt
import QGRfShift

/-! # The representation at `n = ∞` (PROOF.md)

`avg (ln E - iπ/2) (ln X) / P = Σ_k D_k z^k`, `z = x²`, `D_k = 16 s⁻² ∫ dm e^h w Ψ_k`. -/

open MeasureTheory Filter Topology Set

namespace QGRf

noncomputable def cn (ν : ℝ) : ℝ := ν ^ (-(7 / 2) : ℝ)
noncomputable def Wf (b s ν κ : ℝ) : ℂ := wi (cn ν) (b * ν * s * Real.exp κ)
noncomputable def Fk (b s : ℝ) (k : ℕ) (ω : (ℝ × ℝ) × ℝ) : ℂ :=
  ((Real.exp ω.1.2 * Ps (ω.1.1 * s * Real.exp ω.1.2) ω.2 k : ℝ) : ℂ) * Wf b s ω.1.1 ω.2
noncomputable def Dk (N b s : ℝ) (k : ℕ) : ℂ := ((16 / s ^ 2 : ℝ) : ℂ) * ∫ ω, Fk b s k ω ∂(Om N)

lemma cn_facts {N ν : ℝ} (hN : 6 ≤ N) (h : N / 3 ≤ ν) : 0 < cn ν ∧ cn ν ≤ 1 / 10 := by
  have hν : 2 ≤ ν := by linarith
  refine ⟨Real.rpow_pos_of_pos (by linarith) _, le_of_sq_le_sq ?_ (by norm_num)⟩
  have e : cn ν ^ 2 = (ν ^ 7)⁻¹ := by
    rw [cn, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith),
      show (-(7 / 2) : ℝ) * ((2 : ℕ) : ℝ) = -((7 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by linarith), Real.rpow_natCast]
  rw [e]
  calc (ν ^ 7)⁻¹ ≤ (2 ^ 7 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (pow_le_pow_left₀ (by norm_num) hν 7)
    _ ≤ _ := by norm_num

lemma Wf_meas (b s : ℝ) : Measurable fun q : ℝ × ℝ => Wf b s q.1 q.2 := by
  have m0 : Measurable fun q : ℝ × ℝ => cn q.1 := by unfold cn; fun_prop
  have m1 : Measurable fun q : ℝ × ℝ => b * q.1 * s * Real.exp q.2 := by fun_prop
  have h := wi_meas.comp (m0.prodMk m1)
  simp only [Function.comp_def] at h
  unfold Wf; exact h

lemma Wf_meas3 (b s : ℝ) : Measurable fun ω : (ℝ × ℝ) × ℝ => Wf b s ω.1.1 ω.2 := by
  have m0 : Measurable fun ω : (ℝ × ℝ) × ℝ => ω.1.1 := by fun_prop
  have m1 : Measurable fun ω : (ℝ × ℝ) × ℝ => ω.2 := by fun_prop
  have h := (Wf_meas b s).comp (m0.prodMk m1)
  simp only [Function.comp_def] at h
  exact h

lemma Ps_meas3 (s : ℝ) (k : ℕ) : Measurable fun ω : (ℝ × ℝ) × ℝ => Ps (ω.1.1 * s * Real.exp ω.1.2) ω.2 k := by
  have m0 : Measurable fun ω : (ℝ × ℝ) × ℝ => ω.1.1 * s * Real.exp ω.1.2 := by fun_prop
  have m1 : Measurable fun ω : (ℝ × ℝ) × ℝ => ω.2 := by fun_prop
  have h := (ps_meas k).comp (m0.prodMk m1)
  simp only [Function.comp_def] at h
  exact h

lemma Fk_meas (b s : ℝ) (k : ℕ) : Measurable (Fk b s k) := by
  have m0 : Measurable fun ω : (ℝ × ℝ) × ℝ => Real.exp ω.1.2 := by fun_prop
  have h1 := Complex.measurable_ofReal.comp (Measurable.mul m0 (Ps_meas3 s k))
  have h := Measurable.mul h1 (Wf_meas3 b s)
  simp only [Function.comp_def, Pi.mul_apply] at h
  unfold Fk; exact h

lemma Wf_le {N b s ν : ℝ} (hN : 6 ≤ N) (h : N / 3 ≤ ν) (hb : 0 < b) (hs : 0 < s) (κ : ℝ) : ‖Wf b s ν κ‖ ≤ 10 / 9 := by
  obtain ⟨c0, c1⟩ := cn_facts hN h
  have hν : 0 < ν := by linarith
  exact (wi_facts c0 c1 (by positivity)).1

lemma shrink {x h : ℝ} (hx : 0 ≤ x) : ((1 + x * Real.exp h) ^ 2)⁻¹ ≤ Real.exp (2 * |h|) * ((1 + x) ^ 2)⁻¹ := by
  have m1 : 1 ≤ Real.exp |h| := Real.one_le_exp (abs_nonneg h)
  have m2 : 1 ≤ Real.exp |h| * Real.exp h := by
    rw [← Real.exp_add]; exact Real.one_le_exp (by linarith [neg_abs_le h])
  have hE := Real.exp_pos h
  have m3 : 1 + x ≤ Real.exp |h| * (1 + x * Real.exp h) := by nlinarith [mul_le_mul_of_nonneg_left m2 hx]
  have m4 : (1 + x) ^ 2 ≤ (1 + x * Real.exp h) ^ 2 * Real.exp (2 * |h|) := by
    calc _ ≤ (Real.exp |h| * (1 + x * Real.exp h)) ^ 2 := pow_le_pow_left₀ (by linarith) m3 2
      _ = _ := by rw [mul_pow, ← Real.exp_nat_mul]; push_cast; ring
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]; exact m4

lemma eh_le (h : ℝ) {m : ℝ} (hm : m ≤ 19) : Real.exp h * Real.exp (m * |h|) ≤ ea h := by
  rw [← Real.exp_add, ea]; apply Real.exp_le_exp.2; nlinarith [le_abs_self h, abs_nonneg h]

lemma ek_le (κ : ℝ) {m : ℝ} (hm : m ≤ 19) : Real.exp |κ / 32| * Real.exp (m * |κ|) ≤ ea κ := by
  rw [← Real.exp_add, ea, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 32)]; apply Real.exp_le_exp.2
  nlinarith [abs_nonneg κ]

/-- all integrands are integrable, uniformly in `k` -/
theorem Fk_int : ∃ C : ℝ, 0 < C ∧ ∀ N b s : ℝ, 6 ≤ N → 0 < b → 0 < s → ∀ k,
    Integrable (Fk b s k) (Om N) ∧ ∫ ω, ‖Fk b s k ω‖ ∂(Om N) ≤ C / s := by
  obtain ⟨C0, hC0, hP⟩ := ps_all
  have g1 := cB_nonneg
  have g2 := cG_nonneg
  refine ⟨10 / 9 * C0 * (cB * cG ^ 2) + 1, by positivity, fun N b s hN hb hs k => ?_⟩
  have hN0 : 0 < N := by linarith
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (k : ℝ) + 1 := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hK]; positivity
  obtain ⟨h1, h2⟩ := dom1 (E := ℂ) (F := Fk b s k) hN0 (Fk_meas b s k).aestronglyMeasurable (A := 10 / 9 * C0 / K)
    (a := s / K) (by positivity) (by positivity) (fun ν h κ hν => by
      have hν0 : 0 < ν := by linarith
      have hp : 0 < ν * s * Real.exp h := by positivity
      have a1 := hP _ hp κ k
      rw [← hK] at a1
      have a2 := Wf_le hN hν hb hs κ
      have a3 := shrink (x := s / K * ν) (h := h) (by positivity)
      have a4 : K ^ 4 / (K + ν * s * Real.exp h) ^ 5 ≤ 1 / K * ((1 + s / K * ν * Real.exp h) ^ 2)⁻¹ := by
        have e : K + ν * s * Real.exp h = K * (1 + s / K * ν * Real.exp h) := by field_simp
        obtain ⟨y, hy⟩ : ∃ y, y = s / K * ν * Real.exp h := ⟨_, rfl⟩
        have y0 : 0 ≤ y := by rw [hy]; positivity
        rw [e, ← hy, show K ^ 4 / (K * (1 + y)) ^ 5 = 1 / K * ((1 + y) ^ 5)⁻¹ by field_simp]
        have : (1 + y) ^ 2 ≤ (1 + y) ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
        gcongr
      have b1 := eh_le h (m := 2) (by norm_num)
      have b2 := ek_le κ (m := 0) (by norm_num)
      rw [zero_mul, Real.exp_zero, mul_one] at b2
      show ‖((Real.exp h * Ps (ν * s * Real.exp h) κ k : ℝ) : ℂ) * Wf b s ν κ‖ ≤ _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos h)]
      have a5 : |Ps (ν * s * Real.exp h) κ k| ≤ C0 * Real.exp |κ / 32| *
          (1 / K * (Real.exp (2 * |h|) * ((1 + s / K * ν) ^ 2)⁻¹)) :=
        a1.trans (mul_le_mul_of_nonneg_left (a4.trans (mul_le_mul_of_nonneg_left a3 (by positivity))) (by positivity))
      calc _ ≤ Real.exp h * (C0 * Real.exp |κ / 32| * (1 / K * (Real.exp (2 * |h|) * ((1 + s / K * ν) ^ 2)⁻¹))) * (10 / 9) := by
            gcongr
        _ = 10 / 9 * C0 / K * ((1 + s / K * ν) ^ 2)⁻¹ * ((Real.exp h * Real.exp (2 * |h|)) * Real.exp |κ / 32|) := by ring
        _ ≤ _ := by
            have := (ea_pos h).le
            gcongr)
  refine ⟨h1, h2.trans ?_⟩
  rw [show 10 / 9 * C0 / K * (s / K)⁻¹ * (cB * cG ^ 2) = 10 / 9 * C0 * (cB * cG ^ 2) / s by field_simp]
  gcongr; linarith

set_option maxHeartbeats 1000000 in
lemma avg_HR {N b : ℝ} (hN : 6 ≤ N) (hb : 0 < b) (y1 y2 : ℂ) :
    avg 16 (HR N 1 b) y1 y2 = ∫ ν, (∫ h : ℝ, gk 16 ((h : ℂ) - y1) * ((wb 1 b ν (Real.exp h) : ℝ) : ℂ)) *
      (∫ h : ℝ, gk 16 ((h : ℂ) - y2) * ((4 * Real.exp h * ((1 + ν * Real.exp h) ^ 5)⁻¹ : ℝ) : ℂ)) ∂(muN N) := by
  have hN0 : 0 < N := by linarith
  have hG : (1 : ℝ) * (N / 3) ^ (-(7 / 2) : ℝ) ≤ 1 := by
    rw [one_mul]; exact (cn_facts hN le_rfl).2.trans (by norm_num)
  have good := (flat_muN hN0).good one_pos hG
  let f : ℝ → ℝ × ℝ → ℂ := fun ν h => gk 16 ((h.1 : ℂ) - y1) * gk 16 ((h.2 : ℂ) - y2) *
    ((4 * Real.exp h.2 * ((1 + ν * Real.exp h.2) ^ 5)⁻¹ * wb 1 b ν (Real.exp h.1) : ℝ) : ℂ)
  have hm : Measurable (Function.uncurry f) := by
    have g1 : Measurable fun q : ℝ × ℝ × ℝ => gk 16 ((q.2.1 : ℂ) - y1) := (gk_continuous 16).measurable.comp (by fun_prop)
    have g2 : Measurable fun q : ℝ × ℝ × ℝ => gk 16 ((q.2.2 : ℂ) - y2) := (gk_continuous 16).measurable.comp (by fun_prop)
    have g3 : Measurable fun q : ℝ × ℝ × ℝ => 4 * Real.exp q.2.2 * ((1 + q.1 * Real.exp q.2.2) ^ 5)⁻¹ *
      wb 1 b q.1 (Real.exp q.2.1) := by unfold wb; fun_prop
    exact (g1.mul g2).mul (Complex.measurable_ofReal.comp g3)
  have pos : ∀ h : ℝ × ℝ, ∀ᵐ ν ∂(muN N), 0 ≤ 4 * Real.exp h.2 * ((1 + ν * Real.exp h.2) ^ 5)⁻¹ * wb 1 b ν (Real.exp h.1) := fun h => by
    filter_upwards [good] with ν hν
    have w0 := (wb_bounds one_pos hb hν.2.1 (Real.exp_pos h.1) hν.2.2).1
    have := (B_facts hν.2.1 (Real.exp_pos h.2)).1
    positivity
  have hH : ∀ h : ℝ × ℝ, ∫ ν, ‖f ν h‖ ∂(muN N) =
      ‖gk 16 ((h.1 : ℂ) - y1) * gk 16 ((h.2 : ℂ) - y2) * ((HR N 1 b h : ℝ) : ℂ)‖ := fun h => by
    have e : ∀ᵐ ν ∂(muN N), ‖f ν h‖ = ‖gk 16 ((h.1 : ℂ) - y1) * gk 16 ((h.2 : ℂ) - y2)‖ *
        (4 * Real.exp h.2 * ((1 + ν * Real.exp h.2) ^ 5)⁻¹ * wb 1 b ν (Real.exp h.1)) := by
      filter_upwards [pos h] with ν hν
      simp only [f]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hν]
    have p0 : 0 ≤ HR N 1 b h := integral_nonneg_of_ae (pos h)
    rw [integral_congr_ae e, integral_const_mul, norm_mul _ ((HR N 1 b h : ℝ) : ℂ), Complex.norm_real, Real.norm_of_nonneg p0]
    rfl
  have hP := (profile_HR hN0 one_pos hb hG).1
  have hi : Integrable (Function.uncurry f) ((muN N).prod volume) := by
    refine (integrable_prod_iff' hm.aestronglyMeasurable).2 ⟨Eventually.of_forall fun h => ?_, ?_⟩
    · have h1 := Complex.ofRealCLM.integrable_comp (hr_int hN0 one_pos hb hG (Real.exp_pos h.1) (Real.exp_pos h.2))
      have h2 := h1.const_mul (gk 16 ((h.1 : ℂ) - y1) * gk 16 ((h.2 : ℂ) - y2))
      simp only [Complex.ofRealCLM_apply] at h2
      exact h2
    · have h1 := (avg_norm_le (v := 16) (by norm_num) hP.meas {((0 : ℝ), (0 : ℝ))} (K := 1)
        (fun h => by simpa using hP.bound h) y1 y2).1.norm
      have h2 : (fun h : ℝ × ℝ => ∫ ν, ‖Function.uncurry f (ν, h)‖ ∂(muN N)) =
          fun h : ℝ × ℝ => ‖gk 16 ((h.1 : ℂ) - y1) * gk 16 ((h.2 : ℂ) - y2) * ((HR N 1 b h : ℝ) : ℂ)‖ := by
        funext h; exact hH h
      rw [h2]; exact h1
  have e1 : avg 16 (HR N 1 b) y1 y2 = ∫ h : ℝ × ℝ, ∫ ν, f ν h ∂(muN N) := by
    unfold avg
    refine integral_congr_ae (Eventually.of_forall fun h => ?_)
    simp only [f]
    rw [integral_const_mul, integral_complex_ofReal]; rfl
  rw [e1, ← integral_integral_swap hi]
  refine integral_congr_ae (Eventually.of_forall fun ν => ?_)
  have := integral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (fun h : ℝ => gk 16 ((h : ℂ) - y1) * ((wb 1 b ν (Real.exp h) : ℝ) : ℂ))
    (fun h : ℝ => gk 16 ((h : ℂ) - y2) * ((4 * Real.exp h * ((1 + ν * Real.exp h) ^ 5)⁻¹ : ℝ) : ℂ))
  simp only
  rw [← this, Measure.volume_eq_prod]
  refine integral_congr_ae (Eventually.of_forall fun h => ?_)
  simp only [f]; push_cast; ring

lemma gk_real (κ l : ℝ) : gk 16 ((κ : ℂ) - (l : ℂ)) =
    ((((√(2 * Real.pi * 16))⁻¹ * Real.exp (-κ ^ 2 / 32)) * Real.exp (l * κ / 16 - l ^ 2 / 32) : ℝ) : ℂ) := by
  rw [mul_assoc, ← Real.exp_add, gk, Complex.ofReal_mul, Complex.ofReal_exp]
  congr 2; push_cast; ring

set_option maxHeartbeats 1000000 in
/-- the energy average, contour moved to the imaginary axis -/
lemma A_eq {N b s ν l : ℝ} (hN : 6 ≤ N) (hν : N / 3 ≤ ν) (hb : 0 < b) (hs : 0 < s) :
    ∫ h : ℝ, gk 16 ((h : ℂ) - (((Real.log s + l : ℝ) : ℂ) - ((Real.pi / 2 : ℝ) : ℂ) * Complex.I)) *
        ((wb 1 b ν (Real.exp h) : ℝ) : ℂ)
      = ∫ κ, ((Real.exp (l * κ / 16 - l ^ 2 / 32) : ℝ) : ℂ) * Wf b s ν κ ∂Gm := by
  obtain ⟨c0, c1⟩ := cn_facts hN hν
  have hν0 : 0 < ν := by linarith
  have hbν : 0 < b * ν := by positivity
  have hpi := Real.pi_pos
  have re_im : ∀ z : ℂ, (((b * ν : ℝ) : ℂ) * Complex.exp z).re = b * ν * (Real.exp z.re * Real.cos z.im) ∧
      (((b * ν : ℝ) : ℂ) * Complex.exp z).im = b * ν * (Real.exp z.re * Real.sin z.im) := fun z => by
    rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.exp_re, Complex.exp_im]; exact ⟨rfl, rfl⟩
  have Q : ∀ z : ℂ, -(Real.pi / 2) ≤ z.im → z.im ≤ 0 → ((b * ν : ℝ) : ℂ) * Complex.exp z ∈ Quad := fun z h1 h2 => by
    obtain ⟨r, i⟩ := re_im z
    refine ⟨?_, ?_⟩
    · rw [r]
      have := Real.cos_nonneg_of_neg_pi_div_two_le_of_le h1 (by linarith)
      positivity
    · rw [i]
      have := Real.sin_nonneg_of_nonneg_of_le_pi (x := -z.im) (by linarith) (by linarith)
      rw [Real.sin_neg] at this
      have h3 : 0 ≤ b * ν * (Real.exp z.re * -Real.sin z.im) := by positivity
      linarith
  let φ : ℂ → ℂ := fun z => wC (cn ν) (((b * ν : ℝ) : ℂ) * Complex.exp z)
  have shift := gauss_shift (v := 16) (by norm_num) (φ := φ) (c := Real.pi / 2) (M := 10 / 9) (by positivity)
    ((wC_cont c0.le c1).comp (by fun_prop) fun z hz => Q z hz.1 hz.2)
    (fun z hz => by
      obtain ⟨r, i⟩ := re_im z
      have d1 : 0 < (((b * ν : ℝ) : ℂ) * Complex.exp z).re := by
        rw [r]; have := Real.cos_pos_of_mem_Ioo ⟨hz.1, by linarith [hz.2]⟩; positivity
      have d2 : (((b * ν : ℝ) : ℂ) * Complex.exp z).im < 0 := by
        rw [i]
        have := Real.sin_pos_of_pos_of_lt_pi (x := -z.im) (by linarith [hz.2]) (by linarith [hz.1])
        rw [Real.sin_neg] at this
        have h3 : 0 < b * ν * (Real.exp z.re * -Real.sin z.im) := by positivity
        linarith
      have d3 : DifferentiableAt ℂ (fun z : ℂ => ((b * ν : ℝ) : ℂ) * Complex.exp z) z := by fun_prop
      exact (DifferentiableAt.comp z (wC_diff c0.le c1 d1 d2) d3).differentiableWithinAt)
    (fun z h1 h2 => wC_le c0.le c1 (Q z h1 h2)) ((Real.log s + l : ℝ) : ℂ)
  have e1 : ∀ h : ℝ, ((wb 1 b ν (Real.exp h) : ℝ) : ℂ) = φ h := fun h => by
    have := (wC_values (c := cn ν)).1 (b * ν * Real.exp h) (by positivity)
    simp only [φ]
    rw [← Complex.ofReal_exp, ← Complex.ofReal_mul, this, wb, one_mul, cn]
  have e2 : ∀ h : ℝ, φ ((h : ℂ) - ((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = wi (cn ν) (b * ν * Real.exp h) := fun h => by
    simp only [φ, wi]
    congr 1
    rw [Complex.exp_sub, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two,
      Real.sin_pi_div_two, Complex.ofReal_zero, Complex.ofReal_one, zero_add, one_mul, Complex.div_I]
    push_cast; ring
  simp_rw [e1]
  rw [shift]
  simp_rw [e2]
  refine (integral_add_right_eq_self (μ := volume) (fun h : ℝ => gk 16 ((h : ℂ) - ((Real.log s + l : ℝ) : ℂ)) *
    wi (cn ν) (b * ν * Real.exp h)) (Real.log s)).symm.trans ?_
  rw [Gm_integral]
  refine integral_congr_ae (Eventually.of_forall fun κ => ?_)
  simp only
  rw [show (((κ + Real.log s : ℝ) : ℂ) - ((Real.log s + l : ℝ) : ℂ)) = (κ : ℂ) - (l : ℂ) by push_cast; ring, gk_real,
    Real.exp_add, Real.exp_log hs, Wf, Complex.real_smul, show b * ν * (Real.exp κ * s) = b * ν * s * Real.exp κ by ring,
    Complex.ofReal_mul, mul_assoc]

lemma B_eq {ν X : ℝ} (hX : 0 < X) :
    ∫ h : ℝ, gk 16 ((h : ℂ) - ((Real.log X : ℝ) : ℂ)) * ((4 * Real.exp h * ((1 + ν * Real.exp h) ^ 5)⁻¹ : ℝ) : ℂ)
      = ((∫ h, 4 * X * Real.exp h * ((1 + ν * X * Real.exp h) ^ 5)⁻¹ ∂Gm : ℝ) : ℂ) := by
  refine (integral_add_right_eq_self (μ := volume) (fun h : ℝ => gk 16 ((h : ℂ) - ((Real.log X : ℝ) : ℂ)) *
    ((4 * Real.exp h * ((1 + ν * Real.exp h) ^ 5)⁻¹ : ℝ) : ℂ)) (Real.log X)).symm.trans ?_
  rw [Gm_integral, ← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun h => ?_)
  simp only
  have e := gk_real h 0
  rw [Complex.ofReal_zero, sub_zero] at e
  rw [show (((h + Real.log X : ℝ) : ℂ) - ((Real.log X : ℝ) : ℂ)) = (h : ℂ) by push_cast; ring, e,
    Real.exp_add, Real.exp_log hX, ← Complex.ofReal_mul]
  congr 1
  rw [smul_eq_mul, show ν * (Real.exp h * X) = ν * X * Real.exp h by ring,
    show (0 : ℝ) * h / 16 - 0 ^ 2 / 32 = 0 by ring, Real.exp_zero]
  ring

end QGRf

#print axioms QGRf.Fk_int
#print axioms QGRf.avg_HR
#print axioms QGRf.A_eq
#print axioms QGRf.B_eq
