import QGRfProf

/-! # The explicit damping function has the three properties -/

open MeasureTheory Filter Topology Set

namespace QGRf

variable {g b : ℝ} {μ : Measure ℝ} {ν1 : ℝ}

lemma Flat.rpow_int (hμ : Flat μ ν1) {r : ℝ} (hr : r ≤ -(5 / 4)) :
    Integrable (fun ν : ℝ => ν ^ r) μ := by
  refine (hμ.int.const_mul (ν1 ^ (r + 5 / 4))).mono' (by fun_prop) ?_
  filter_upwards [hμ.supp] with ν hν
  have h0 : 0 < ν := hμ.pos.trans_le hν
  rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos h0 r)]
  have e : ν ^ r = ν ^ (r + 5 / 4) * ν ^ (-(5 / 4) : ℝ) := by rw [← Real.rpow_add h0]; congr 1; ring
  rw [e]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hμ.pos hν (by linarith)) (by positivity)

lemma Flat.good (hμ : Flat μ ν1) (hg : 0 < g) (hG : g * ν1 ^ (-(7 / 2) : ℝ) ≤ 1) :
    ∀ᵐ ν ∂μ, ν1 ≤ ν ∧ 0 < ν ∧ g * ν ^ (-(7 / 2) : ℝ) ≤ 1 := by
  filter_upwards [hμ.supp] with ν hν
  refine ⟨hν, hμ.pos.trans_le hν, le_trans ?_ hG⟩
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hμ.pos hν (by norm_num)) hg.le

lemma meas_joint (g b : ℝ) : Measurable fun p : (ℝ × ℝ) × ℝ =>
    Real.exp p.1.2 * Real.exp (-(p.2 * Real.exp p.1.2)) * wb g b p.2 (Real.exp p.1.1) := by
  unfold wb; fun_prop

lemma block_int (hμ : Flat μ ν1) (hg : 0 < g) (hb : 0 < b) (hG : g * ν1 ^ (-(7 / 2) : ℝ) ≤ 1)
    {E X : ℝ} (hE : 0 < E) (hX : 0 < X) :
    Integrable (fun ν => X * Real.exp (-(ν * X)) * wb g b ν E) μ := by
  refine ((hμ.expint X hX).const_mul X).mono' ?_ ?_
  · apply Measurable.aestronglyMeasurable; unfold wb; fun_prop
  · filter_upwards [hμ.good hg hG] with ν h
    obtain ⟨w0, w1, -⟩ := wb_bounds hg hb h.2.1 hE h.2.2
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) w1

/-- **The explicit damping function `HPhi` is a `Profile`.** -/
theorem profile_HPhi (hμ : Flat μ ν1) (hg : 0 < g) (hb : 0 < b) (hG : g * ν1 ^ (-(7 / 2) : ℝ) ≤ 1) :
    Profile (HPhi μ g b) (g * b ^ 2 / 2 * ∫ ν, ν ^ (-(3 / 2) : ℝ) ∂μ) := by
  haveI := hμ.sf
  have good := hμ.good hg hG
  have nonneg : ∀ h, 0 ≤ HPhi μ g b h := by
    intro h
    refine integral_nonneg_of_ae ?_
    filter_upwards [good] with ν hν
    obtain ⟨w0, -⟩ := wb_bounds hg hb hν.2.1 (Real.exp_pos h.1) hν.2.2
    have : 0 ≤ Real.exp h.2 * Real.exp (-(ν * Real.exp h.2)) * wb g b ν (Real.exp h.1) := by positivity
    exact this
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ((meas_joint g b).stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
  · intro h
    rw [abs_of_nonneg (nonneg h)]
    refine le_trans ?_ (hμ.le_one (Real.exp h.2) (Real.exp_pos _))
    rw [← integral_const_mul]
    refine integral_mono_ae (block_int hμ hg hb hG (Real.exp_pos _) (Real.exp_pos _))
      ((hμ.expint _ (Real.exp_pos _)).const_mul _) ?_
    filter_upwards [good] with ν hν
    obtain ⟨w0, w1, -⟩ := wb_bounds hg hb hν.2.1 (Real.exp_pos h.1) hν.2.2
    exact mul_le_of_le_one_right (by positivity) w1
  · set C := 48 * ν1 ^ (-(1 / 2) : ℝ) / (g * b) with hC
    have hC0 : 0 ≤ C := by have := hμ.pos; positivity
    refine ⟨2 * C, 3, by positivity, by norm_num, fun h => ?_⟩
    rw [abs_of_nonneg (nonneg h)]
    set E := Real.exp h.1 with hE
    set X := Real.exp h.2 with hX
    have hE0 : 0 < E := Real.exp_pos _
    have hX0 : 0 < X := Real.exp_pos _
    have h1 : HPhi μ g b h ≤ ∫ ν, C * (E⁻¹ * (X ^ 3)⁻¹) * (X * Real.exp (-(ν * (X / 2)))) ∂μ := by
      refine integral_mono_ae (block_int hμ hg hb hG hE0 hX0)
        (((hμ.expint (X / 2) (by positivity)).const_mul X).const_mul _) ?_
      filter_upwards [good] with ν hν
      exact block_high hg hb hμ.pos hν.1 hE0 hX0 hν.2.2
    have h2 := hμ.le_one (X / 2) (by positivity)
    have h3 : HPhi μ g b h ≤ C * (E⁻¹ * (X ^ 3)⁻¹) * 2 := by
      refine h1.trans ?_
      rw [integral_const_mul, integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith
    have e1 : Real.exp (-1 * h.1 + -3 * h.2) = E⁻¹ * (X ^ 3)⁻¹ := by
      rw [Real.exp_add, hE, hX, ← Real.exp_neg, ← Real.exp_nat_mul, ← Real.exp_neg]
      congr 2 <;> push_cast <;> ring
    rw [e1]
    have h4 : 0 ≤ 2 * C * Real.exp (-1 * h.1 + 0 * h.2) := by positivity
    linarith
  · obtain ⟨K4, hK4, hflat⟩ := hμ.flat
    set I1 := ∫ ν, ν ^ (-(5 / 4) : ℝ) ∂μ with hI1
    set I3 := ∫ ν, ν ^ (-3 : ℝ) ∂μ with hI3
    have pI : ∀ r : ℝ, 0 ≤ ∫ ν, ν ^ r ∂μ := fun r => by
      refine integral_nonneg_of_ae ?_
      filter_upwards [good] with ν hν
      exact (Real.rpow_pos_of_pos hν.2.1 r).le
    have pI1 := pI (-(5 / 4)); have pI3 := pI (-3)
    set k1 := I1 * (g * b ^ (9 / 4 : ℝ) / 2) with hk1
    set k2 := I3 * (g * b ^ 2 / 2) ^ 2 with hk2
    set k3 := I1 * (g * b ^ 2 / 2) with hk3
    have p1 : 0 ≤ k1 := by positivity
    have p2 : 0 ≤ k2 := by positivity
    have p3 : 0 ≤ k3 := by positivity
    refine ⟨{(9 / 4, 1), (4, 1), (2, 5 / 4), (0, 4)}, k1 + k2 + k3 + K4, by positivity, ?_, fun h => ?_⟩
    · intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl <;> norm_num
    rw [Finset.sum_insert (by norm_num), Finset.sum_insert (by norm_num),
      Finset.sum_insert (by norm_num), Finset.sum_singleton]
    set E := Real.exp h.1 with hE
    set X := Real.exp h.2 with hX
    have hE0 : 0 < E := Real.exp_pos _
    have hX0 : 0 < X := Real.exp_pos _
    have x1 : Real.exp (9 / 4 * h.1 + 1 * h.2) = E ^ (9 / 4 : ℝ) * X := by
      rw [Real.exp_add, hE, hX, ← Real.exp_mul]; congr 2 <;> ring
    have x2 : Real.exp (4 * h.1 + 1 * h.2) = E ^ 4 * X := by
      rw [Real.exp_add, hE, hX, ← Real.exp_nat_mul]; congr 2 <;> push_cast <;> ring
    have x3 : Real.exp (2 * h.1 + 5 / 4 * h.2) = E ^ 2 * X ^ (5 / 4 : ℝ) := by
      rw [Real.exp_add, hE, hX, ← Real.exp_nat_mul, ← Real.exp_mul]; congr 2 <;> push_cast <;> ring
    have x4 : Real.exp (0 * h.1 + 4 * h.2) = X ^ 4 := by
      rw [hX, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    have x5 : Real.exp (2 * h.1 + 1 * h.2) = E ^ 2 * X := by
      rw [Real.exp_add, hE, hX, ← Real.exp_nat_mul]; congr 2 <;> push_cast <;> ring
    simp only [x1, x2, x3, x4, x5]
    have iF := block_int hμ hg hb hG hE0 hX0
    have ie := (hμ.expint X hX0).const_mul X
    have i32 := ((hμ.rpow_int (r := -(3 / 2)) (by norm_num)).const_mul (g * b ^ 2 / 2)).mul_const (E ^ 2 * X)
    have i54 := hμ.int
    have i3 := hμ.rpow_int (r := -3) (by norm_num)
    have split : HPhi μ g b h - 1 + g * b ^ 2 / 2 * (∫ ν, ν ^ (-(3 / 2) : ℝ) ∂μ) * (E ^ 2 * X)
        = (∫ ν, (X * Real.exp (-(ν * X)) * wb g b ν E - X * Real.exp (-(ν * X))
            + g * b ^ 2 / 2 * ν ^ (-(3 / 2) : ℝ) * (E ^ 2 * X)) ∂μ)
          + (X * (∫ ν, Real.exp (-(ν * X)) ∂μ) - 1) := by
      have s1 := integral_add (iF.sub ie) i32
      have s2 := integral_sub iF ie
      simp only [Pi.sub_apply] at s1
      rw [s1, s2, integral_mul_const, integral_const_mul, integral_const_mul]
      unfold HPhi; ring
    rw [split]
    have b1 := (i54.mul_const (g * b ^ (9 / 4 : ℝ) / 2 * (E ^ (9 / 4 : ℝ) * X)))
    have b2 := (i3.mul_const ((g * b ^ 2 / 2) ^ 2 * (E ^ 4 * X)))
    have b3 := (i54.mul_const (g * b ^ 2 / 2 * (E ^ 2 * X ^ (5 / 4 : ℝ))))
    have hA : |∫ ν, (X * Real.exp (-(ν * X)) * wb g b ν E - X * Real.exp (-(ν * X))
            + g * b ^ 2 / 2 * ν ^ (-(3 / 2) : ℝ) * (E ^ 2 * X)) ∂μ|
        ≤ k1 * (E ^ (9 / 4 : ℝ) * X) + k2 * (E ^ 4 * X) + k3 * (E ^ 2 * X ^ (5 / 4 : ℝ)) := by
      have hn := norm_integral_le_of_norm_le ((b1.add b2).add b3) (μ := μ)
        (f := fun ν => X * Real.exp (-(ν * X)) * wb g b ν E - X * Real.exp (-(ν * X))
            + g * b ^ 2 / 2 * ν ^ (-(3 / 2) : ℝ) * (E ^ 2 * X)) (by
          filter_upwards [good] with ν hν
          exact block_low hg hb hν.2.1 hE0 hX0 hν.2.2)
      have v1 := integral_add (b1.add b2) b3
      have v2 := integral_add b1 b2
      simp only [Pi.add_apply] at v1 v2 hn
      rw [v1, v2, integral_mul_const, integral_mul_const, integral_mul_const, Real.norm_eq_abs] at hn
      refine hn.trans (le_of_eq ?_)
      rw [hk1, hk2, hk3]; ring
    have hB : |X * (∫ ν, Real.exp (-(ν * X)) ∂μ) - 1| ≤ K4 * X ^ 4 := by
      rw [abs_le]
      constructor
      · linarith [hflat X hX0]
      · have := hμ.le_one X hX0
        have : 0 ≤ K4 * X ^ 4 := by positivity
        linarith
    refine (abs_add_le _ _).trans ((add_le_add hA hB).trans ?_)
    have q1 : 0 ≤ E ^ (9 / 4 : ℝ) * X := by positivity
    have q2 : 0 ≤ E ^ 4 * X := by positivity
    have q3 : 0 ≤ E ^ 2 * X ^ (5 / 4 : ℝ) := by positivity
    have q4 : 0 ≤ X ^ 4 := by positivity
    have r1 : k1 * (E ^ (9 / 4 : ℝ) * X) ≤ (k1 + k2 + k3 + K4) * (E ^ (9 / 4 : ℝ) * X) := by
      gcongr; linarith
    have r2 : k2 * (E ^ 4 * X) ≤ (k1 + k2 + k3 + K4) * (E ^ 4 * X) := by gcongr; linarith
    have r3 : k3 * (E ^ 2 * X ^ (5 / 4 : ℝ)) ≤ (k1 + k2 + k3 + K4) * (E ^ 2 * X ^ (5 / 4 : ℝ)) := by
      gcongr; linarith
    have r4 : K4 * X ^ 4 ≤ (k1 + k2 + k3 + K4) * X ^ 4 := by gcongr; linarith
    linarith

end QGRf

#print axioms QGRf.profile_HPhi
