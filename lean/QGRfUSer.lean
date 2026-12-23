import QGRfURep

/-! # The power series in `z = x²` at `n = ∞` -/

open MeasureTheory Filter Topology Set

namespace QGRf

noncomputable def lz (z : ℝ) : ℝ := Real.log ((3 + z) / 4) / 2
noncomputable def al (s z ν h : ℝ) : ℝ :=
  Real.exp h * ((3 + z) ^ 4 * (((3 + ν * s * Real.exp h) - (ν * s * Real.exp h - 1) * z) ^ 5)⁻¹)
noncomputable def cl (b s z : ℝ) (ω : (ℝ × ℝ) × ℝ) : ℂ :=
  ((al s z ω.1.1 ω.1.2 : ℝ) : ℂ) * (((Real.exp (lz z * ω.2 / 16 - lz z ^ 2 / 32) : ℝ) : ℂ) * Wf b s ω.1.1 ω.2)

lemma cl_sum {b s z ν : ℝ} (h0 : 0 ≤ z) (h1 : z < 1) (hs : 0 < s) (hν : 0 < ν) (h κ : ℝ) :
    HasSum (fun k => Fk b s k ((ν, h), κ) * (z : ℂ) ^ k) (cl b s z ((ν, h), κ)) := by
  have hp : 0 < ν * s * Real.exp h := by positivity
  have a := psi_hasSum hp κ (z := z) (by rw [abs_of_nonneg h0]; exact h1)
  have a2 := (Complex.ofRealCLM.hasSum (a.mul_left (Real.exp h))).mul_right (Wf b s ν κ)
  have e : ((3 + z) / 4) ^ (κ / 32) * Real.exp (-(Real.log ((3 + z) / 4) / 2) ^ 2 / 32) =
      Real.exp (lz z * κ / 16 - lz z ^ 2 / 32) := by
    rw [Real.rpow_def_of_pos (by linarith), ← Real.exp_add]; congr 1; unfold lz; ring
  have ef : (fun k => Fk b s k ((ν, h), κ) * (z : ℂ) ^ k) = fun k => Complex.ofRealCLM
      (Real.exp h * (Ps (ν * s * Real.exp h) κ k * z ^ k)) * Wf b s ν κ := by
    funext k; simp only [Fk, Complex.ofRealCLM_apply]; push_cast; ring
  rw [ef]
  have ev : cl b s z ((ν, h), κ) = Complex.ofRealCLM (Real.exp h * ((3 + z) ^ 4 *
      (((3 + ν * s * Real.exp h) - (ν * s * Real.exp h - 1) * z) ^ 5)⁻¹ * ((3 + z) / 4) ^ (κ / 32) *
      Real.exp (-(Real.log ((3 + z) / 4) / 2) ^ 2 / 32))) * Wf b s ν κ := by
    rw [mul_assoc ((3 + z) ^ 4 * _) (((3 + z) / 4) ^ (κ / 32)) _, e]
    simp only [cl, al, Complex.ofRealCLM_apply]; push_cast; ring
  rw [ev]; exact a2

lemma lz_abs {z : ℝ} (h0 : 0 ≤ z) (h1 : z < 1) : |lz z| ≤ 1 := by
  have a := Real.log_nonpos (x := (3 + z) / 4) (by linarith) (by linarith)
  have b := Real.one_sub_inv_le_log_of_pos (x := (3 + z) / 4) (by linarith)
  have c : ((3 + z) / 4)⁻¹ ≤ 4 / 3 := by
    rw [inv_div]; exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  rw [lz, abs_le]; constructor <;> linarith

lemma cl_int {N b s z : ℝ} (hN : 6 ≤ N) (hb : 0 < b) (hs : 0 < s) (h0 : 0 ≤ z) (h1 : z < 1) :
    Integrable (cl b s z) (Om N) := by
  have hN0 : 0 < N := by linarith
  have m : Measurable (cl b s z) := by
    have m1 : Measurable fun ω : (ℝ × ℝ) × ℝ => al s z ω.1.1 ω.1.2 := by unfold al; fun_prop
    have m2 : Measurable fun ω : (ℝ × ℝ) × ℝ => Real.exp (lz z * ω.2 / 16 - lz z ^ 2 / 32) := by fun_prop
    exact (Complex.measurable_ofReal.comp m1).mul ((Complex.measurable_ofReal.comp m2).mul (Wf_meas3 b s))
  have hz : 0 < 1 - z := by linarith
  refine (dom1 (E := ℂ) (F := cl b s z) hN0 m.aestronglyMeasurable (A := 256 * ((1 - z) ^ 5)⁻¹ * (10 / 9)) (a := s)
    (by positivity) hs (fun ν h κ hν => ?_)).1
  have hν0 : 0 < ν := by linarith
  have a2 := Wf_le hN hν hb hs κ
  have a3 := shrink (x := s * ν) (h := h) (by positivity)
  obtain ⟨p, hp⟩ : ∃ p, p = ν * s * Real.exp h := ⟨_, rfl⟩
  have p0 : 0 < p := by rw [hp]; positivity
  have hd : (1 - z) * (1 + p) ≤ (3 + p) - (p - 1) * z := by nlinarith
  have b0 : (((3 + p) - (p - 1) * z) ^ 5)⁻¹ ≤ ((1 - z) ^ 5)⁻¹ * ((1 + p) ^ 2)⁻¹ := by
    rw [← mul_inv]
    refine inv_anti₀ (by positivity) ?_
    calc (1 - z) ^ 5 * (1 + p) ^ 2 ≤ (1 - z) ^ 5 * (1 + p) ^ 5 := by
          gcongr; · linarith
          · norm_num
      _ = ((1 - z) * (1 + p)) ^ 5 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hd 5
  have b1 : (3 + z) ^ 4 ≤ 256 := by
    calc _ ≤ (4 : ℝ) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
      _ = _ := by norm_num
  have dpos : 0 < (3 + p) - (p - 1) * z := lt_of_lt_of_le (by positivity) hd
  have b2 : Real.exp (lz z * κ / 16 - lz z ^ 2 / 32) ≤ ea κ := by
    rw [ea]; apply Real.exp_le_exp.2
    have : lz z * κ ≤ |κ| := by
      calc _ ≤ |lz z * κ| := le_abs_self _
        _ = |lz z| * |κ| := abs_mul _ _
        _ ≤ 1 * |κ| := by gcongr; exact lz_abs h0 h1
        _ = _ := one_mul _
    nlinarith [sq_nonneg (lz z), abs_nonneg κ]
  have b3 := eh_le h (m := 2) (by norm_num)
  have e4 : (1 + p) = 1 + s * ν * Real.exp h := by rw [hp]; ring
  show ‖((al s z ν h : ℝ) : ℂ) * (((Real.exp (lz z * κ / 16 - lz z ^ 2 / 32) : ℝ) : ℂ) * Wf b s ν κ)‖ ≤ _
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have a0 : ‖al s z ν h‖ ≤ Real.exp h * (256 * (((1 - z) ^ 5)⁻¹ * (Real.exp (2 * |h|) * ((1 + s * ν) ^ 2)⁻¹))) := by
    rw [al, ← hp, Real.norm_of_nonneg (by positivity)]
    gcongr
    refine b0.trans ?_
    rw [e4]; gcongr
  calc _ ≤ Real.exp h * (256 * (((1 - z) ^ 5)⁻¹ * (Real.exp (2 * |h|) * ((1 + s * ν) ^ 2)⁻¹))) * (ea κ * (10 / 9)) := by
        gcongr
        exact (ea_pos κ).le
    _ = 256 * ((1 - z) ^ 5)⁻¹ * (10 / 9) * ((1 + s * ν) ^ 2)⁻¹ * ((Real.exp h * Real.exp (2 * |h|)) * ea κ) := by ring
    _ ≤ _ := by
        have := (ea_pos κ).le
        gcongr

/-- **Representation at `n = ∞`.** -/
theorem rep {N b s x : ℝ} (hN : 6 ≤ N) (hb : 0 < b) (hs : 0 < s) (hx : |x| < 1) :
    HasSum (fun k => Dk N b s k * (x : ℂ) ^ (2 * k))
      (avg 16 (HR N 1 b) (((Real.log (s * √(1 - √(1 - x ^ 2) ^ 2 / 4)) : ℝ) : ℂ) - ((Real.pi / 2 : ℝ) : ℂ) * Complex.I)
        ((Real.log (s * √(1 - x ^ 2) ^ 2 / (4 - √(1 - x ^ 2) ^ 2)) : ℝ) : ℂ) / ((s ^ 3 * (1 - x ^ 2) / 4 : ℝ) : ℂ)) := by
  have hN0 : 0 < N := by linarith
  obtain ⟨z, hz⟩ : ∃ z, z = x ^ 2 := ⟨_, rfl⟩
  have h0 : 0 ≤ z := by rw [hz]; positivity
  have h1 : z < 1 := by rw [hz]; exact (sq_lt_one_iff_abs_lt_one x).2 hx
  have h2 : 0 < 1 - z := by linarith
  have h3 : 0 < 3 + z := by linarith
  have r2 : √(1 - x ^ 2) ^ 2 = 1 - z := by rw [← hz, Real.sq_sqrt h2.le]
  have l1 : Real.log (s * √(1 - (1 - z) / 4)) = Real.log s + lz z := by
    have : 0 < 1 - (1 - z) / 4 := by linarith
    rw [Real.log_mul hs.ne' (Real.sqrt_pos.2 this).ne', Real.log_sqrt this.le, lz]; congr 3; ring
  obtain ⟨X, hX⟩ : ∃ X, X = s * (1 - z) / (3 + z) := ⟨_, rfl⟩
  have X0 : 0 < X := by rw [hX]; positivity
  have l2 : s * (1 - z) / (4 - (1 - z)) = X := by rw [hX]; congr 1; ring
  obtain ⟨C, hC, hF⟩ := Fk_int
  -- the series
  have S1 : HasSum (fun k => (∫ ω, Fk b s k ω ∂(Om N)) * (z : ℂ) ^ k) (∫ ω, cl b s z ω ∂(Om N)) := by
    have hsum : Summable fun k => ∫ ω, ‖Fk b s k ω * (z : ℂ) ^ k‖ ∂(Om N) := by
      refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun ω => norm_nonneg _) (fun k => ?_)
        ((summable_geometric_of_lt_one h0 h1).mul_left (C / s))
      simp_rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg h0]
      rw [integral_mul_const]
      exact mul_le_mul_of_nonneg_right (hF N b s hN hb hs k).2 (by positivity)
    have hI := hasSum_integral_of_summable_integral_norm (F := fun k ω => Fk b s k ω * (z : ℂ) ^ k)
      (fun k => (hF N b s hN hb hs k).1.mul_const _) hsum
    simp_rw [integral_mul_const] at hI
    have : ∫ ω, ∑' k, Fk b s k ω * (z : ℂ) ^ k ∂(Om N) = ∫ ω, cl b s z ω ∂(Om N) := by
      refine integral_congr_ae ?_
      filter_upwards [Om_ae hN0] with ω hω
      exact (cl_sum h0 h1 hs (by linarith) ω.1.2 ω.2).tsum_eq
    rw [this] at hI; exact hI
  -- iterated integral
  have S2 : ∫ ω, cl b s z ω ∂(Om N) = ∫ ν, ((∫ h, al s z ν h ∂Gm : ℝ) : ℂ) *
      (∫ κ, ((Real.exp (lz z * κ / 16 - lz z ^ 2 / 32) : ℝ) : ℂ) * Wf b s ν κ ∂Gm) ∂(muN N) := by
    have i := cl_int hN hb hs h0 h1
    unfold Om at i ⊢
    rw [integral_prod _ i, integral_prod _ i.integral_prod_left]
    refine integral_congr_ae (Eventually.of_forall fun ν => ?_)
    have a1 : ∀ h : ℝ, ∫ κ, cl b s z ((ν, h), κ) ∂Gm = ((al s z ν h : ℝ) : ℂ) *
        ∫ κ, ((Real.exp (lz z * κ / 16 - lz z ^ 2 / 32) : ℝ) : ℂ) * Wf b s ν κ ∂Gm := fun h => by
      simp only [cl]; exact integral_const_mul _ _
    simp only [a1]
    rw [integral_mul_const, integral_complex_ofReal]
  have P0 : 0 < s ^ 3 * (1 - z) / 4 := by positivity
  -- the average
  have S3 : avg 16 (HR N 1 b) (((Real.log s + lz z : ℝ) : ℂ) - ((Real.pi / 2 : ℝ) : ℂ) * Complex.I)
      ((Real.log X : ℝ) : ℂ) = ((s ^ 3 * (1 - z) / 4 * (16 / s ^ 2) : ℝ) : ℂ) * ∫ ω, cl b s z ω ∂(Om N) := by
    rw [avg_HR hN hb, S2, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [muN_ae hN0] with ν hν
    have hν0 : 0 < ν := by linarith
    rw [A_eq hN hν hb hs, B_eq X0]
    have : ∫ h, 4 * X * Real.exp h * ((1 + ν * X * Real.exp h) ^ 5)⁻¹ ∂Gm =
        s ^ 3 * (1 - z) / 4 * (16 / s ^ 2) * ∫ h, al s z ν h ∂Gm := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun h => ?_)
      have e0 := Real.exp_pos h
      simp only [al]
      obtain ⟨e, he⟩ : ∃ e, e = Real.exp h := ⟨_, rfl⟩
      rw [← he] at e0 ⊢
      have dp : 0 < (3 + ν * s * e) - (ν * s * e - 1) * z := by nlinarith [mul_pos (mul_pos hν0 hs) e0]
      obtain ⟨d, hd⟩ : ∃ d, d = (3 + ν * s * e) - (ν * s * e - 1) * z := ⟨_, rfl⟩
      rw [← hd] at dp ⊢
      have e1 : 1 + ν * X * e = d / (3 + z) := by rw [hX, hd]; field_simp; ring
      rw [e1, hX]; field_simp; ring
    rw [this]; push_cast; ring
  rw [r2, l1, l2, S3, ← hz]
  have S4 := S1.mul_left (((16 / s ^ 2 : ℝ) : ℂ))
  have ef : (fun k => Dk N b s k * (x : ℂ) ^ (2 * k)) = fun k => ((16 / s ^ 2 : ℝ) : ℂ) *
      ((∫ ω, Fk b s k ω ∂(Om N)) * (z : ℂ) ^ k) := by
    funext k; rw [Dk, pow_mul, hz]; push_cast; ring
  have hPc : ((s ^ 3 * (1 - z) / 4 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast P0.ne'
  rw [ef, Complex.ofReal_mul, mul_assoc, mul_div_cancel_left₀ _ hPc]; exact S4

end QGRf

#print axioms QGRf.cl_int
#print axioms QGRf.rep
