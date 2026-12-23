import QGRfHPhi

/-! # The measure, and explicit amplitudes with (A1), (A2), (A3) and `0 < α < ε`

`μ_N = (3N/4) δ_{N/3} + (N/4) δ_N + 1_{ν>N} dν`: the two points are the Radau rule on `[0,N]`. -/

open MeasureTheory Filter Topology Set

namespace QGRf

noncomputable def muN (N : ℝ) : Measure ℝ :=
  ENNReal.ofReal (3 * N / 4) • Measure.dirac (N / 3) + ENNReal.ofReal (N / 4) • Measure.dirac N
    + volume.restrict (Ioi N)

instance (N : ℝ) : SFinite (muN N) := by unfold muN; infer_instance

lemma muN_int {N : ℝ} (hN : 0 < N) {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi N)) :
    Integrable f (muN N) ∧
    ∫ ν, f ν ∂(muN N) = 3 * N / 4 * f (N / 3) + N / 4 * f N + ∫ ν in Ioi N, f ν := by
  have i1 : ∀ a c : ℝ, Integrable f (ENNReal.ofReal c • Measure.dirac a) := fun a c =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have i2 := (i1 (N / 3) (3 * N / 4)).add_measure (i1 N (N / 4))
  refine ⟨i2.add_measure hf, ?_⟩
  unfold muN
  rw [integral_add_measure i2 hf, integral_add_measure (i1 _ _) (i1 _ _), integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul, smul_eq_mul]

lemma nonneg_of_deriv {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x) (h0 : f 0 = 0)
    (h : ∀ x, 0 ≤ x → 0 ≤ f' x) : ∀ x, 0 ≤ x → 0 ≤ f x := by
  intro x hx
  have hm : MonotoneOn f (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun y _ => (hf y).continuousAt.continuousWithinAt)
    (fun y _ => (hf y).differentiableAt.differentiableWithinAt) (fun y hy => by
      rw [interior_Ici] at hy; rw [(hf y).deriv]; exact h y (le_of_lt hy))
  have := hm (mem_Ici.2 le_rfl) (mem_Ici.2 hx) hx
  rwa [h0] at this

/-- the Radau rule: `1 - w⁴ ≤ w (¾ e^{-w/3} + ¼ e^{-w}) + e^{-w} ≤ 1` -/
lemma radau {w : ℝ} (hw : 0 ≤ w) :
    w * (3 / 4 * Real.exp (-(w / 3)) + 1 / 4 * Real.exp (-w)) + Real.exp (-w) ≤ 1 ∧
    1 - w ^ 4 ≤ w * (3 / 4 * Real.exp (-(w / 3)) + 1 / 4 * Real.exp (-w)) + Real.exp (-w) := by
  have dE : ∀ x : ℝ, HasDerivAt (fun x : ℝ => Real.exp (2 * x / 3)) (Real.exp (2 * x / 3) * (2 / 3)) x := by
    intro x
    have h : HasDerivAt (fun x : ℝ => 2 * x / 3) (2 / 3) x := by
      simpa using ((hasDerivAt_id x).const_mul 2).div_const 3
    exact h.exp
  set F2 : ℝ → ℝ := fun x => Real.exp x - Real.exp (2 * x / 3) - 1 / 3 * (x * Real.exp (2 * x / 3)) with hF2
  set F1 : ℝ → ℝ := fun x => Real.exp x - 3 / 4 * Real.exp (2 * x / 3)
    - 1 / 2 * (x * Real.exp (2 * x / 3)) - 1 / 4 with hF1
  set F0 : ℝ → ℝ := fun x => Real.exp x - 1 - 3 / 4 * (x * Real.exp (2 * x / 3)) - 1 / 4 * x with hF0
  have d1 : ∀ x, HasDerivAt F1 (F2 x) x := by
    intro x
    have h := (((Real.hasDerivAt_exp x).sub ((dE x).const_mul (3 / 4))).sub
      (((hasDerivAt_id x).mul (dE x)).const_mul (1 / 2))).sub_const (1 / 4)
    refine h.congr_deriv ?_; simp only [hF2, id]; ring
  have d0 : ∀ x, HasDerivAt F0 (F1 x) x := by
    intro x
    have h := (((Real.hasDerivAt_exp x).sub_const 1).sub
      (((hasDerivAt_id x).mul (dE x)).const_mul (3 / 4))).sub ((hasDerivAt_id x).const_mul (1 / 4))
    refine h.congr_deriv ?_; simp only [hF1, id]; ring
  have f2 : ∀ x, F2 x = Real.exp (2 * x / 3) * (Real.exp (x / 3) - 1 - x / 3) := by
    intro x
    have : Real.exp x = Real.exp (2 * x / 3) * Real.exp (x / 3) := by rw [← Real.exp_add]; congr 1; ring
    simp only [hF2]; rw [this]; ring
  have p2 : ∀ x, 0 ≤ x → 0 ≤ F2 x := by
    intro x _; rw [f2]
    exact mul_nonneg (Real.exp_pos _).le (by linarith [Real.add_one_le_exp (x / 3)])
  have p1 := nonneg_of_deriv d1 (by simp [hF1]; norm_num) p2
  have p0 := nonneg_of_deriv d0 (by simp [hF0]) p1
  have u2 : ∀ x, 0 ≤ x → F2 x ≤ x ^ 2 * Real.exp x := by
    intro x hx
    set y := x / 3 with hy
    have hy0 : 0 ≤ y := by positivity
    have e1 : Real.exp y - 1 ≤ y * Real.exp y := by
      have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-y)) (Real.exp_pos y).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h; linarith
    have e2 : Real.exp y - 1 - y ≤ x ^ 2 * Real.exp y := by
      have h : Real.exp y - 1 - y ≤ y * (y * Real.exp y) := by nlinarith
      have : y * (y * Real.exp y) ≤ x ^ 2 * Real.exp y := by
        have : y * y ≤ x ^ 2 := by rw [hy]; nlinarith
        nlinarith [Real.exp_pos y]
      linarith
    have : Real.exp x = Real.exp (2 * x / 3) * Real.exp y := by rw [← Real.exp_add]; congr 1; rw [hy]; ring
    rw [f2, this]
    calc _ ≤ Real.exp (2 * x / 3) * (x ^ 2 * Real.exp y) := by gcongr
      _ = _ := by ring
  have dq : ∀ (n : ℕ) (x : ℝ), HasDerivAt (fun x : ℝ => x ^ (n + 1) * Real.exp x)
      (((n : ℝ) + 1) * x ^ n * Real.exp x + x ^ (n + 1) * Real.exp x) x := by
    intro n x
    have h := (hasDerivAt_pow (n + 1) x).mul (Real.hasDerivAt_exp x)
    refine h.congr_deriv ?_; push_cast; simp
  have q1 := nonneg_of_deriv (f := fun x => 4 * (x ^ 3 * Real.exp x) + x ^ 4 * Real.exp x - F1 x)
    (f' := fun x => 4 * (3 * x ^ 2 * Real.exp x + x ^ 3 * Real.exp x)
      + (4 * x ^ 3 * Real.exp x + x ^ 4 * Real.exp x) - F2 x)
    (fun x => by
      have h := (((dq 2 x).const_mul 4).add (dq 3 x)).sub (d1 x)
      refine h.congr_deriv ?_; push_cast; ring)
    (by simp [hF1]; norm_num) (fun x hx => by
      have := u2 x hx
      have h3 : 0 ≤ x ^ 3 * Real.exp x := by positivity
      have h4 : 0 ≤ x ^ 4 * Real.exp x := by positivity
      have h2 : 0 ≤ x ^ 2 * Real.exp x := by positivity
      linarith)
  have q0 := nonneg_of_deriv (f := fun x => x ^ 4 * Real.exp x - F0 x)
    (f' := fun x => 4 * (x ^ 3 * Real.exp x) + x ^ 4 * Real.exp x - F1 x)
    (fun x => by
      have h := (dq 3 x).sub (d0 x)
      refine h.congr_deriv ?_; push_cast; ring)
    (by simp [hF0]) q1
  have key : w * (3 / 4 * Real.exp (-(w / 3)) + 1 / 4 * Real.exp (-w)) + Real.exp (-w)
      = 1 - F0 w * Real.exp (-w) := by
    have a1 : Real.exp w * Real.exp (-w) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have a2 : Real.exp (2 * w / 3) * Real.exp (-w) = Real.exp (-(w / 3)) := by
      rw [← Real.exp_add]; congr 1; ring
    simp only [hF0]; rw [← a2]; linear_combination a1
  have hp := Real.exp_pos (-w)
  have a1 : Real.exp w * Real.exp (-w) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have r0 := p0 w hw
  have r1 : 0 ≤ w ^ 4 * Real.exp w - F0 w := q0 w hw
  rw [key]
  constructor
  · have := mul_nonneg r0 hp.le; linarith
  · have h := mul_nonneg r1 hp.le
    have e : (w ^ 4 * Real.exp w - F0 w) * Real.exp (-w) = w ^ 4 - F0 w * Real.exp (-w) := by
      linear_combination w ^ 4 * a1
    rw [e] at h; linarith

lemma flat_muN {N : ℝ} (hN : 0 < N) : Flat (muN N) (N / 3) := by
  have hexp : ∀ X : ℝ, 0 < X → Integrable (fun ν => Real.exp (-(ν * X))) (muN N) ∧
      X * ∫ ν, Real.exp (-(ν * X)) ∂(muN N) = N * X * (3 / 4 * Real.exp (-(N * X / 3))
        + 1 / 4 * Real.exp (-(N * X))) + Real.exp (-(N * X)) := by
    intro X hX
    have e : (fun ν : ℝ => Real.exp (-(ν * X))) = fun ν => Real.exp (-X * ν) := by
      funext ν; congr 1; ring
    have h := integrableOn_exp_mul_Ioi (neg_lt_zero.2 hX) N
    rw [← e] at h
    obtain ⟨i, v⟩ := muN_int hN h
    refine ⟨i, ?_⟩
    have h2 := integral_exp_mul_Ioi (neg_lt_zero.2 hX) N
    rw [v, e, h2]
    have e1 : -X * (N / 3) = -(N * X / 3) := by ring
    have e2 : -X * N = -(N * X) := by ring
    simp only [e1, e2]; field_simp
  refine ⟨inferInstance, by positivity, ?_, ?_, fun X hX => (hexp X hX).1, fun X hX => ?_,
    ⟨N ^ 4, by positivity, fun X hX => ?_⟩⟩
  · unfold muN
    have m : MeasurableSet {ν : ℝ | N / 3 ≤ ν} := measurableSet_Ici
    rw [ae_add_measure_iff, ae_add_measure_iff]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact Measure.ae_smul_measure ((ae_dirac_iff m).2 le_rfl) _
    · exact Measure.ae_smul_measure ((ae_dirac_iff m).2 (by linarith)) _
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ν hν
      have : N < ν := hν
      linarith
  · exact (muN_int hN (integrableOn_Ioi_rpow_of_lt (by norm_num) hN)).1
  · rw [(hexp X hX).2]; exact (radau (by positivity)).1
  · rw [(hexp X hX).2, ← mul_pow]; exact (radau (by positivity)).2

/-- the size of `α`: it goes to zero like `N^{-1/2}` -/
lemma alpha_muN {N : ℝ} (hN : 0 < N) : 0 < ∫ ν, ν ^ (-(3 / 2) : ℝ) ∂(muN N) ∧
    ∫ ν, ν ^ (-(3 / 2) : ℝ) ∂(muN N) ≤ 5 * (N / 3) ^ (-(1 / 2) : ℝ) := by
  have h32 : (-(3 / 2) : ℝ) < -1 := by norm_num
  rw [(muN_int hN (integrableOn_Ioi_rpow_of_lt h32 hN)).2, integral_Ioi_rpow_of_lt h32 hN]
  have e1 : (-(3 / 2) + 1 : ℝ) = -(1 / 2) := by norm_num
  rw [e1]
  have hx : ∀ x : ℝ, 0 < x → x * x ^ (-(3 / 2) : ℝ) = x ^ (-(1 / 2) : ℝ) := by
    intro x h; nth_rewrite 1 [← Real.rpow_one x]; rw [← Real.rpow_add h]; norm_num
  have h1 := hx (N / 3) (by positivity)
  have h2 := hx N hN
  have h3 : N ^ (-(1 / 2) : ℝ) ≤ (N / 3) ^ (-(1 / 2) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
  have p1 : 0 < N ^ (-(1 / 2) : ℝ) := by positivity
  have p2 : 0 < (N / 3) ^ (-(1 / 2) : ℝ) := by positivity
  have e2 : 3 * N / 4 * (N / 3) ^ (-(3 / 2) : ℝ) + N / 4 * N ^ (-(3 / 2) : ℝ)
      + -N ^ (-(1 / 2) : ℝ) / -(1 / 2)
      = 9 / 4 * (N / 3) ^ (-(1 / 2) : ℝ) + 9 / 4 * N ^ (-(1 / 2) : ℝ) := by
    rw [← h1, ← h2]; ring
  rw [e2]
  constructor
  · positivity
  · linarith

/-- **Explicit amplitudes with (A1), (A2) and (A3), the growth bound on the whole cut domain included, and
with an arbitrarily small `R⁴` coefficient.**  Unitarity is NOT part of this statement. -/
theorem exists_growth_R4 {v g b : ℝ} (hv : 0 < v) (hg : 0 < g) (hb : 0 < b) (ε : ℝ) (hε : 0 < ε) :
    ∃ N0 : ℝ, 0 < N0 ∧ ∀ N, N0 ≤ N → ∃ α : ℝ, 0 < α ∧ α < ε ∧ ∀ n : ℕ,
      GrowthAmplitude (dampAmp n v (HPhi (muN N) g b)) (dampPhys n v (HPhi (muN N) g b)) α := by
  set c := g * b ^ 2 / 2 * 5 * Real.exp (5 * v / 2) with hc
  have t1 : Tendsto (fun x : ℝ => c * x ^ (-(1 / 2) : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).const_mul c
  have t2 : Tendsto (fun x : ℝ => g * x ^ (-(7 / 2) : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (show (0 : ℝ) < 7 / 2 by norm_num)).const_mul g
  obtain ⟨x0, hx0⟩ := eventually_atTop.1 ((t1.eventually_lt_const hε).and
    ((t2.eventually_lt_const one_pos).and (eventually_gt_atTop 0)))
  refine ⟨3 * max x0 1, by positivity, fun N hN => ?_⟩
  have hN3 : x0 ≤ N / 3 := by have := le_max_left x0 1; linarith
  have hN0 : 0 < N := by have := le_max_right x0 1; linarith
  obtain ⟨a1, a2, -⟩ := hx0 _ hN3
  obtain ⟨i1, i2⟩ := alpha_muN hN0
  refine ⟨g * b ^ 2 / 2 * (∫ ν, ν ^ (-(3 / 2) : ℝ) ∂(muN N)) * Real.exp (5 * v / 2), by positivity, ?_,
    fun n => damped_A123 (profile_HPhi (flat_muN hN0) hg hb a2.le) hv n⟩
  refine lt_of_le_of_lt ?_ a1
  calc _ ≤ g * b ^ 2 / 2 * (5 * (N / 3) ^ (-(1 / 2) : ℝ)) * Real.exp (5 * v / 2) := by gcongr
    _ = _ := by rw [hc]; ring

end QGRf

#print axioms QGRf.radau
#print axioms QGRf.flat_muN
#print axioms QGRf.exists_growth_R4
