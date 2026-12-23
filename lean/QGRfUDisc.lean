import QGRfUGeom

/-! # A slightly larger disc (PROOF.md, Lemma 5, compactness) -/

open Set Filter Topology

namespace QGRf

/-- the root `q = √(1+ρ)` -/
noncomputable def qr (ρ : ℂ) : ℂ := (1 + ρ) ^ (1 / 2 : ℂ)

lemma qr_sq (ρ : ℂ) : qr ρ ^ 2 = 1 + ρ := by
  unfold qr
  rw [← Complex.cpow_nat_mul]; norm_num

lemma qr_cont : ContinuousOn qr {ρ : ℂ | 0 ≤ ρ.re} := by
  intro ρ hρ
  have h : (1 + ρ) ∈ Complex.slitPlane := Or.inl (by
    have : (0 : ℝ) ≤ ρ.re := hρ
    simp; linarith)
  have h1 : ContinuousAt (fun z : ℂ => 1 + z) ρ := by fun_prop
  exact (h1.cpow continuousAt_const h).continuousWithinAt

/-- **There are `d > 0` and `q₀ < 1` with `|8J| ≤ q₀` for all `|z| ≤ 1 + d`**; here `1 - ρ² = z` and
`|8J|² = 16 |ρ|² / |q - i|⁶`. -/
theorem disc : ∃ d q0 : ℝ, 0 < d ∧ d ≤ 1 / 4 ∧ 0 < q0 ∧ q0 < 1 ∧ ∀ ρ : ℂ, 0 ≤ ρ.re → ‖1 - ρ ^ 2‖ ≤ 1 + d →
    1 / 2 ≤ ‖qr ρ - Complex.I‖ ^ 2 ∧ 16 * ‖ρ‖ ^ 2 ≤ q0 ^ 2 * (‖qr ρ - Complex.I‖ ^ 2) ^ 3 := by
  have hcl : IsClosed {ρ : ℂ | 0 ≤ ρ.re} := isClosed_le continuous_const Complex.continuous_re
  have Kc : ∀ d : ℝ, IsCompact ({ρ : ℂ | 0 ≤ ρ.re} ∩ {ρ | ‖1 - ρ ^ 2‖ ≤ 1 + d}) := by
    intro d
    refine Metric.isCompact_of_isClosed_isBounded
      (hcl.inter (isClosed_le (by fun_prop) continuous_const)) ?_
    refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 2 + |d| + 1)).subset fun ρ hρ => ?_
    have h1 : ‖ρ ^ 2‖ ≤ 1 + ‖1 - ρ ^ 2‖ := by
      have := norm_sub_le (1 : ℂ) (1 - ρ ^ 2)
      simpa using this
    have h2 : ‖ρ‖ ^ 2 ≤ 2 + |d| := by
      rw [← norm_pow]; have := hρ.2; simp only [mem_setOf_eq] at this; linarith [le_abs_self d]
    rw [mem_closedBall_zero_iff]
    nlinarith [norm_nonneg ρ, abs_nonneg d]
  set N : ℂ → ℝ := fun ρ => ‖qr ρ - Complex.I‖ ^ 2 with hN
  have Nc : ContinuousOn N {ρ : ℂ | 0 ≤ ρ.re} := ((qr_cont.sub continuousOn_const).norm).pow 2
  set f : ℂ → ℝ := fun ρ => min (N ρ - 1 / 2) (N ρ ^ 3 - 16 * ‖ρ‖ ^ 2) with hf
  have fc : ContinuousOn f {ρ : ℂ | 0 ≤ ρ.re} :=
    continuous_min.comp_continuousOn ((Nc.sub continuousOn_const).prodMk ((Nc.pow 3).sub (by fun_prop)))
  have f0 : ∀ ρ : ℂ, 0 ≤ ρ.re → ‖1 - ρ ^ 2‖ ≤ 1 → 0 < f ρ := fun ρ h0 h1 => by
    obtain ⟨g1, g2⟩ := geom (qr_sq ρ) h0 h1
    exact lt_min (by simp only [hN]; linarith) (by simp only [hN]; linarith)
  obtain ⟨d, d0, d1, hd⟩ : ∃ d : ℝ, 0 < d ∧ d ≤ 1 / 4 ∧ ∀ ρ : ℂ, 0 ≤ ρ.re → ‖1 - ρ ^ 2‖ ≤ 1 + d → 0 < f ρ := by
    set B := ({ρ : ℂ | 0 ≤ ρ.re} ∩ {ρ | ‖1 - ρ ^ 2‖ ≤ 1 + 1}) ∩ f ⁻¹' Iic 0 with hB
    have Bc : IsCompact B := by
      refine (Kc 1).of_isClosed_subset ?_ inter_subset_left
      exact (fc.mono inter_subset_left).preimage_isClosed_of_isClosed (Kc 1).isClosed isClosed_Iic
    rcases B.eq_empty_or_nonempty with he | hne
    · refine ⟨1 / 4, by norm_num, le_rfl, fun ρ h0 h1 => ?_⟩
      by_contra hc
      have : ρ ∈ B := ⟨⟨h0, by simp only [mem_setOf_eq]; linarith⟩, not_lt.1 hc⟩
      rw [he] at this; exact this
    · obtain ⟨ρ0, h0, hmin⟩ := Bc.exists_isMinOn hne (f := fun ρ : ℂ => ‖1 - ρ ^ 2‖) (by fun_prop)
      have m1 : 1 < ‖1 - ρ0 ^ 2‖ := by
        by_contra hc
        exact absurd (f0 ρ0 h0.1.1 (not_lt.1 hc)) (not_lt.2 h0.2)
      refine ⟨min (1 / 4) ((‖1 - ρ0 ^ 2‖ - 1) / 2), lt_min (by norm_num) (by linarith), min_le_left _ _,
        fun ρ h2 h3 => ?_⟩
      by_contra hc
      have e1 := min_le_left (1 / 4 : ℝ) ((‖1 - ρ0 ^ 2‖ - 1) / 2)
      have e2 := min_le_right (1 / 4 : ℝ) ((‖1 - ρ0 ^ 2‖ - 1) / 2)
      have hm : ρ ∈ B := ⟨⟨h2, by simp only [mem_setOf_eq]; linarith⟩, not_lt.1 hc⟩
      have := hmin hm
      simp only [mem_setOf_eq] at this
      linarith
  have pos : ∀ ρ : ℂ, 0 ≤ ρ.re → ‖1 - ρ ^ 2‖ ≤ 1 + d → 1 / 2 < N ρ ∧ 16 * ‖ρ‖ ^ 2 < N ρ ^ 3 := fun ρ h0 h1 => by
    have := lt_min_iff.1 (hd ρ h0 h1); exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have hr : ContinuousOn (fun ρ : ℂ => 16 * ‖ρ‖ ^ 2 / N ρ ^ 3)
      ({ρ : ℂ | 0 ≤ ρ.re} ∩ {ρ | ‖1 - ρ ^ 2‖ ≤ 1 + d}) :=
    ContinuousOn.div (by fun_prop) ((Nc.mono inter_subset_left).pow 3) fun ρ h => by
      have := (pos ρ h.1 h.2).1; positivity
  obtain ⟨ρ1, k1, hmax⟩ := (Kc d).exists_isMaxOn ⟨0, by simp, by simp; linarith⟩ hr
  set m := max (1 / 4) (16 * ‖ρ1‖ ^ 2 / N ρ1 ^ 3) with hm
  have m1 : m < 1 := by
    have h1 := pos ρ1 k1.1 k1.2
    exact max_lt (by norm_num) ((div_lt_one (by have := h1.1; positivity)).2 h1.2)
  have m0 : 0 < m := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨d, √m, d0, d1, Real.sqrt_pos.2 m0, (Real.sqrt_lt' one_pos).2 (by simpa using m1), fun ρ h0 h1 => ?_⟩
  have h2 := pos ρ h0 h1
  have h3 : 16 * ‖ρ‖ ^ 2 / N ρ ^ 3 ≤ m := (hmax ⟨h0, h1⟩).trans (le_max_right _ _)
  refine ⟨h2.1.le, ?_⟩
  rw [Real.sq_sqrt m0.le]
  exact (div_le_iff₀ (by have := h2.1; positivity)).1 h3

end QGRf

#print axioms QGRf.disc
