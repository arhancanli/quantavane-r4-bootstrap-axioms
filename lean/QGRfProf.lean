import QGRfA123

/-! # An explicit damping function

`H(E,X) = X ∫ e^{-νX} w_ν(E) dμ(ν)`, `w_ν(E) = 1/(1 + g ν^{-7/2} (√(1+(bνE)²) - 1))`, with a positive
measure `μ` on `ν ≥ ν₁` that reproduces `1/X` up to `O(X³)`.  It has the three properties of `Profile`. -/

open MeasureTheory Filter Topology Set

namespace QGRf

/-- the energy factor of one block -/
noncomputable def wb (g b ν E : ℝ) : ℝ := 1 / (1 + g * ν ^ (-(7 / 2) : ℝ) * (√(1 + (b * ν * E) ^ 2) - 1))

/-- the damping function in the variables `h = (ln E, ln X)` -/
noncomputable def HPhi (μ : Measure ℝ) (g b : ℝ) (h : ℝ × ℝ) : ℝ :=
  ∫ ν, Real.exp h.2 * Real.exp (-(ν * Real.exp h.2)) * wb g b ν (Real.exp h.1) ∂μ

/-- a positive measure on `[ν₁, ∞)` that behaves like `dν` on `(0,∞)` for small `X` -/
structure Flat (μ : Measure ℝ) (ν1 : ℝ) : Prop where
  sf : SFinite μ
  pos : 0 < ν1
  supp : ∀ᵐ ν ∂μ, ν1 ≤ ν
  int : Integrable (fun ν : ℝ => ν ^ (-(5 / 4) : ℝ)) μ
  expint : ∀ X : ℝ, 0 < X → Integrable (fun ν => Real.exp (-(ν * X))) μ
  le_one : ∀ X : ℝ, 0 < X → X * ∫ ν, Real.exp (-(ν * X)) ∂μ ≤ 1
  flat : ∃ K : ℝ, 0 ≤ K ∧ ∀ X : ℝ, 0 < X → 1 - K * X ^ 4 ≤ X * ∫ ν, Real.exp (-(ν * X)) ∂μ

lemma sqrt_sub_one {z : ℝ} (hz : 0 ≤ z) : 0 ≤ √(1 + z ^ 2) - 1 ∧ √(1 + z ^ 2) - 1 ≤ z ∧
    z - 1 ≤ √(1 + z ^ 2) - 1 ∧ (√(1 + z ^ 2) - 1) ^ 2 = z ^ 2 - 2 * (√(1 + z ^ 2) - 1) := by
  have h1 : √(1 + z ^ 2) ^ 2 = 1 + z ^ 2 := Real.sq_sqrt (by positivity)
  have h0 : 0 ≤ √(1 + z ^ 2) := Real.sqrt_nonneg _
  have h2 : 1 ≤ √(1 + z ^ 2) := by nlinarith [sq_nonneg z]
  have h3 : z ≤ √(1 + z ^ 2) := by nlinarith
  refine ⟨by linarith, by nlinarith, by linarith, by nlinarith⟩

lemma sqrt_sub_sq_le {z : ℝ} (hz : 0 < z) : (√(1 + z ^ 2) - 1) ^ 2 ≤ z ^ (9 / 4 : ℝ) := by
  obtain ⟨m0, m1, -, m3⟩ := sqrt_sub_one hz.le
  have e2 : z ^ (2 : ℝ) = z ^ 2 := Real.rpow_two z
  have e4 : z ^ (4 : ℝ) = z ^ 4 := by exact_mod_cast Real.rpow_natCast z 4
  rcases le_total z 1 with h | h
  · have m2 : √(1 + z ^ 2) - 1 ≤ z ^ 2 := by nlinarith [sq_nonneg (√(1 + z ^ 2) - 1)]
    calc (√(1 + z ^ 2) - 1) ^ 2 ≤ (z ^ 2) ^ 2 := by gcongr
      _ = z ^ (4 : ℝ) := by rw [e4]; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hz h (by norm_num)
  · calc (√(1 + z ^ 2) - 1) ^ 2 ≤ z ^ 2 := by gcongr
      _ = z ^ (2 : ℝ) := e2.symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h (by norm_num)

lemma one_sub_exp_le {y : ℝ} (hy : 0 < y) : 1 - Real.exp (-y) ≤ y ^ (1 / 4 : ℝ) := by
  rcases le_total y 1 with h | h
  · calc 1 - Real.exp (-y) ≤ y := by linarith [Real.add_one_le_exp (-y)]
      _ = y ^ (1 : ℝ) := (Real.rpow_one y).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hy h (by norm_num)
  · have := Real.one_le_rpow h (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    linarith [Real.exp_pos (-y)]

variable {g b ν E X : ℝ}

/-- the elementary bounds on one block -/
lemma wb_bounds (hg : 0 < g) (hb : 0 < b) (hν : 0 < ν) (hE : 0 < E) (hG : g * ν ^ (-(7 / 2) : ℝ) ≤ 1) :
    0 < wb g b ν E ∧ wb g b ν E ≤ 1 ∧ wb g b ν E ≤ ν ^ (5 / 2 : ℝ) / (g * b * E) ∧
    1 - wb g b ν E ≤ g * b ^ 2 / 2 * ν ^ (-(3 / 2) : ℝ) * E ^ 2 ∧
    |wb g b ν E - 1 + g * b ^ 2 / 2 * ν ^ (-(3 / 2) : ℝ) * E ^ 2| ≤
      g * b ^ (9 / 4 : ℝ) / 2 * ν ^ (-(5 / 4) : ℝ) * E ^ (9 / 4 : ℝ)
        + (g * b ^ 2 / 2) ^ 2 * ν ^ (-3 : ℝ) * E ^ 4 := by
  set z := b * ν * E with hz
  have hz0 : 0 < z := by positivity
  set γ := g * ν ^ (-(7 / 2) : ℝ) with hγ
  have hγ0 : 0 < γ := by positivity
  obtain ⟨m0, m1, m2, m3⟩ := sqrt_sub_one hz0.le
  have m4 := sqrt_sub_sq_le hz0
  set m := √(1 + z ^ 2) - 1 with hm
  have hw : wb g b ν E = 1 / (1 + γ * m) := rfl
  have hd : 0 < 1 + γ * m := by positivity
  have ez : γ * z ^ 2 / 2 = g * b ^ 2 / 2 * ν ^ (-(3 / 2) : ℝ) * E ^ 2 := by
    have : ν ^ (-(3 / 2) : ℝ) = ν ^ (-(7 / 2) : ℝ) * ν ^ 2 := by
      rw [← Real.rpow_two, ← Real.rpow_add hν]; norm_num
    rw [this, hγ, hz]; ring
  have e1 : wb g b ν E - 1 + γ * z ^ 2 / 2 = γ * m ^ 2 / 2 + (γ * m) ^ 2 / (1 + γ * m) := by
    rw [hw, m3]; field_simp; ring
  have hm2 : m ≤ z ^ 2 / 2 := by nlinarith [sq_nonneg m]
  refine ⟨by rw [hw]; positivity, ?_, ?_, ?_, ?_⟩
  · rw [hw, div_le_one hd]; nlinarith [mul_nonneg hγ0.le m0]
  · have h1 : γ * z ≤ 1 + γ * m := by nlinarith
    have h2 : γ * z = g * b * E / ν ^ (5 / 2 : ℝ) := by
      have : ν ^ (-(7 / 2) : ℝ) * ν = (ν ^ (5 / 2 : ℝ))⁻¹ := by
        rw [← Real.rpow_neg hν.le]; nth_rewrite 2 [← Real.rpow_one ν]
        rw [← Real.rpow_add hν]; norm_num
      have hp : 0 < ν ^ (5 / 2 : ℝ) := by positivity
      have t : ν ^ (-(7 / 2) : ℝ) * ν * ν ^ (5 / 2 : ℝ) = 1 := by rw [this, inv_mul_cancel₀ hp.ne']
      rw [eq_div_iff hp.ne', hγ, hz]; linear_combination (g * b * E) * t
    rw [hw]
    calc 1 / (1 + γ * m) ≤ 1 / (γ * z) := one_div_le_one_div_of_le (by positivity) h1
      _ = _ := by rw [h2, one_div_div]
  · rw [← ez]
    have h1 : 0 ≤ γ * m ^ 2 / 2 + (γ * m) ^ 2 / (1 + γ * m) := by positivity
    rw [← e1] at h1; linarith
  · rw [← ez, e1, abs_of_nonneg (by positivity)]
    refine add_le_add ?_ ?_
    · have e : g * b ^ (9 / 4 : ℝ) / 2 * ν ^ (-(5 / 4) : ℝ) * E ^ (9 / 4 : ℝ) = γ * z ^ (9 / 4 : ℝ) / 2 := by
        have : ν ^ (-(5 / 4) : ℝ) = ν ^ (-(7 / 2) : ℝ) * ν ^ (9 / 4 : ℝ) := by
          rw [← Real.rpow_add hν]; norm_num
        rw [this, hγ, hz, Real.mul_rpow (by positivity) hE.le, Real.mul_rpow hb.le hν.le]; ring
      rw [e]; gcongr
    · have e : (g * b ^ 2 / 2) ^ 2 * ν ^ (-3 : ℝ) * E ^ 4 = (γ * (z ^ 2 / 2)) ^ 2 := by
        have : ν ^ (-3 : ℝ) = (ν ^ (-(7 / 2) : ℝ)) ^ 2 * ν ^ 4 := by
          rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hν.le, ← Real.rpow_add hν]
          norm_num
        rw [this, hγ, hz]; ring
      rw [e]
      calc (γ * m) ^ 2 / (1 + γ * m) ≤ (γ * m) ^ 2 :=
            div_le_self (by positivity) (by nlinarith [mul_nonneg hγ0.le m0])
        _ ≤ _ := by gcongr

/-- one block against its first two terms -/
lemma block_low (hg : 0 < g) (hb : 0 < b) (hν : 0 < ν) (hE : 0 < E) (hX : 0 < X)
    (hG : g * ν ^ (-(7 / 2) : ℝ) ≤ 1) :
    |X * Real.exp (-(ν * X)) * wb g b ν E - X * Real.exp (-(ν * X))
        + g * b ^ 2 / 2 * ν ^ (-(3 / 2) : ℝ) * (E ^ 2 * X)| ≤
      ν ^ (-(5 / 4) : ℝ) * (g * b ^ (9 / 4 : ℝ) / 2 * (E ^ (9 / 4 : ℝ) * X))
        + ν ^ (-3 : ℝ) * ((g * b ^ 2 / 2) ^ 2 * (E ^ 4 * X))
        + ν ^ (-(5 / 4) : ℝ) * (g * b ^ 2 / 2 * (E ^ 2 * X ^ (5 / 4 : ℝ))) := by
  obtain ⟨w0, w1, -, w3, w4⟩ := wb_bounds hg hb hν hE hG
  set w := wb g b ν E
  set c := g * b ^ 2 / 2 * ν ^ (-(3 / 2) : ℝ) * E ^ 2 with hc
  set e := Real.exp (-(ν * X)) with he
  have e0 : 0 < e := Real.exp_pos _
  have e1 : 0 ≤ 1 - e := by
    have : e ≤ 1 := Real.exp_le_one_iff.2 (by have := mul_pos hν hX; linarith)
    linarith
  have e2 : 1 - e ≤ (ν * X) ^ (1 / 4 : ℝ) := one_sub_exp_le (mul_pos hν hX)
  have hs : X * e * w - X * e + g * b ^ 2 / 2 * ν ^ (-(3 / 2) : ℝ) * (E ^ 2 * X)
      = X * ((w - 1 + c) + (1 - e) * (1 - w)) := by rw [hc]; ring
  have hc0 : 0 ≤ c := by positivity
  rw [hs, abs_mul, abs_of_pos hX]
  have h1 : |(w - 1 + c) + (1 - e) * (1 - w)| ≤ |w - 1 + c| + (ν * X) ^ (1 / 4 : ℝ) * c := by
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_of_nonneg (mul_nonneg e1 (by linarith))]
    exact mul_le_mul e2 w3 (by linarith) (by positivity)
  refine (mul_le_mul_of_nonneg_left (h1.trans (add_le_add w4 le_rfl)) hX.le).trans (le_of_eq ?_)
  have p1 : ν ^ (-(5 / 4) : ℝ) = ν ^ (1 / 4 : ℝ) * ν ^ (-(3 / 2) : ℝ) := by
    rw [← Real.rpow_add hν]; norm_num
  have p2 : X ^ (5 / 4 : ℝ) = X * X ^ (1 / 4 : ℝ) := by
    nth_rewrite 2 [← Real.rpow_one X]; rw [← Real.rpow_add hX]; norm_num
  rw [Real.mul_rpow hν.le hX.le, hc, p2]
  linear_combination (- X * X ^ (1 / 4 : ℝ) * (g * b ^ 2 / 2 * E ^ 2)) * p1

/-- one block at high energy -/
lemma block_high (hg : 0 < g) (hb : 0 < b) {ν1 : ℝ} (h1 : 0 < ν1) (hν : ν1 ≤ ν) (hE : 0 < E) (hX : 0 < X)
    (hG : g * ν ^ (-(7 / 2) : ℝ) ≤ 1) :
    X * Real.exp (-(ν * X)) * wb g b ν E ≤
      48 * ν1 ^ (-(1 / 2) : ℝ) / (g * b) * (E⁻¹ * (X ^ 3)⁻¹) * (X * Real.exp (-(ν * (X / 2)))) := by
  have hν0 : 0 < ν := h1.trans_le hν
  obtain ⟨w0, -, w2, -, -⟩ := wb_bounds hg hb hν0 hE hG
  have a1 : ν ^ (5 / 2 : ℝ) ≤ ν1 ^ (-(1 / 2) : ℝ) * ν ^ 3 := by
    have : ν ^ (5 / 2 : ℝ) = ν ^ (-(1 / 2) : ℝ) * ν ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hν0]; norm_num
    rw [this]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos h1 hν (by norm_num)) (by positivity)
  have a2 : ν ^ 3 * Real.exp (-(ν * X)) ≤ 48 * (X ^ 3)⁻¹ * Real.exp (-(ν * (X / 2))) := by
    have h := cube_exp_le (t := ν * (X / 2)) (by positivity)
    have e : Real.exp (-(ν * X)) = Real.exp (-(ν * (X / 2))) * Real.exp (-(ν * (X / 2))) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 := mul_le_mul_of_nonneg_right h (Real.exp_pos (-(ν * (X / 2)))).le
    have h3 : ν ^ 3 * Real.exp (-(ν * X)) = 8 * (X ^ 3)⁻¹ *
        ((ν * (X / 2)) ^ 3 * Real.exp (-(ν * (X / 2))) * Real.exp (-(ν * (X / 2)))) := by
      rw [e]; field_simp; ring
    rw [h3]
    calc _ ≤ 8 * (X ^ 3)⁻¹ * (6 * Real.exp (-(ν * (X / 2)))) := by gcongr
      _ = _ := by ring
  calc X * Real.exp (-(ν * X)) * wb g b ν E
      ≤ X * Real.exp (-(ν * X)) * (ν1 ^ (-(1 / 2) : ℝ) * ν ^ 3 / (g * b * E)) := by
        gcongr; exact w2.trans (by gcongr)
    _ = X * ν1 ^ (-(1 / 2) : ℝ) / (g * b * E) * (ν ^ 3 * Real.exp (-(ν * X))) := by ring
    _ ≤ X * ν1 ^ (-(1 / 2) : ℝ) / (g * b * E) * (48 * (X ^ 3)⁻¹ * Real.exp (-(ν * (X / 2)))) := by
        gcongr
    _ = _ := by field_simp

end QGRf
