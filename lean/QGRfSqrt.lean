import QGRfCone

/-! # The absorber and the graviton pole in partial waves

`D x = 1 - √(1-x²)` has positive Taylor coefficients of size `k^{-3/2}`; it is the slowest falling part
of the absorber `1/((1+m√(1-x))(1+m√(1+x)))`.  Cauchy-Schwarz bounds the square of the graviton pole
`1/(1-x²)` by it, in every partial wave. -/

open Set MeasureTheory Filter Topology Polynomial

namespace QGRf

/-- Taylor coefficients of `1 - √(1-z)`. -/
noncomputable def d : ℕ → ℝ
  | 0 => 0
  | 1 => 1 / 2
  | (k + 2) => d (k + 1) * (((k : ℝ) + 1 / 2) / (k + 2))

lemma d_nonneg : ∀ k, 0 ≤ d k
  | 0 => by simp [d]
  | 1 => by simp [d]
  | (k + 2) => by rw [d]; have := d_nonneg (k + 1); positivity

lemma d_le : ∀ k, d k ≤ 1 / 2
  | 0 => by simp [d]
  | 1 => by simp [d]
  | (k + 2) => by
      rw [d]
      have h1 := d_nonneg (k + 1)
      have h2 : ((k : ℝ) + 1 / 2) / (k + 2) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      nlinarith [d_le (k + 1), mul_le_mul_of_nonneg_left h2 h1]

lemma d_lower : ∀ k : ℕ, 1 ≤ 2 * ((k : ℝ) + 1) ^ 2 * d (k + 1)
  | 0 => by simp [d]
  | (k + 1) => by
      have h := d_lower k
      have h1 := d_nonneg (k + 1)
      have e : 2 * (((k + 1 : ℕ) : ℝ) + 1) ^ 2 * d (k + 1 + 1)
          = 2 * ((k : ℝ) + 2) * (k + 1 / 2) * d (k + 1) := by
        rw [d]; push_cast; field_simp; ring
      rw [e]
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith [mul_nonneg hk h1]

lemma choose_rec (r : ℝ) (k : ℕ) :
    ((k : ℝ) + 1) * Ring.choose r (k + 1) = (r - k) * Ring.choose r k := by
  have h1 := Ring.descPochhammer_eq_factorial_smul_choose r (k + 1)
  have h0 := Ring.descPochhammer_eq_factorial_smul_choose r k
  rw [descPochhammer_succ_right, Polynomial.smeval_mul, h0, Polynomial.smeval_sub,
    Polynomial.smeval_X, Polynomial.smeval_natCast] at h1
  simp only [nsmul_eq_mul, Nat.factorial_succ, Nat.cast_mul, npow_one, npow_zero, mul_one, pow_one,
    pow_zero, Nat.cast_add, Nat.cast_one] at h1
  have hk : (k.factorial : ℝ) ≠ 0 := by positivity
  apply mul_left_cancel₀ hk
  linear_combination -h1

lemma choose_half : ∀ k : ℕ, (-1 : ℝ) ^ (k + 1) * Ring.choose (1 / 2 : ℝ) (k + 1) = -d (k + 1)
  | 0 => by simp [d]
  | (k + 1) => by
      have ih := choose_half k
      have hr := choose_rec (1 / 2 : ℝ) (k + 1)
      have h2 : ((k : ℝ) + 2) ≠ 0 := by positivity
      apply mul_left_cancel₀ h2
      have e : ((k : ℝ) + 2) * -d (k + 1 + 1) = -((k : ℝ) + 1 / 2) * d (k + 1) := by
        rw [d]; field_simp
      rw [e]
      push_cast at hr
      linear_combination (-1 : ℝ) ^ (k + 1 + 1) * hr + ((k : ℝ) + 1 / 2) * ih

lemma hasSum_sqrt {z : ℝ} (hz : |z| < 1) : HasSum (fun k => d k * z ^ k) (1 - √(1 - z)) := by
  have hy : (-z) ∈ Metric.eball (0 : ℝ) 1 := by
    rw [mem_eball_zero_iff, enorm_neg, ← ofReal_norm_eq_enorm, Real.norm_eq_abs]
    exact ENNReal.ofReal_lt_one.2 hz
  have h := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := 1 / 2)).hasSum hy
  simp only [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul, zero_add,
    ← sub_eq_add_neg, ← Real.sqrt_eq_rpow] at h
  have h0 : HasSum (fun k : ℕ => if k = 0 then (1 : ℝ) else 0) 1 := by
    simpa using hasSum_ite_eq (0 : ℕ) (1 : ℝ)
  convert h0.sub h using 1
  · funext k
    cases k with
    | zero => simp [d]
    | succ k =>
      rw [if_neg (Nat.succ_ne_zero k), neg_pow]
      linear_combination (z ^ (k + 1)) * choose_half k
  · rw [show (1 : ℝ) + (0 - z) = 1 - z by ring]

noncomputable def D (x : ℝ) : ℝ := 1 - √(1 - x ^ 2)
noncomputable def D2 (x : ℝ) : ℝ := 1 - √(1 - 1 / 2 * D x)

lemma sq_lt_one' {x : ℝ} (hx : |x| < 1) : |x ^ 2| < 1 := by
  rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg x) hx two_ne_zero

lemma hasSum_D {x : ℝ} (hx : |x| < 1) : HasSum (fun k => d k * x ^ (2 * k)) (D x) := by
  have h := hasSum_sqrt (sq_lt_one' hx)
  simpa only [D, pow_mul] using h

lemma D_nonneg {x : ℝ} : 0 ≤ D x := by
  have : √(1 - x ^ 2) ≤ 1 := Real.sqrt_le_one.2 (by nlinarith [sq_nonneg x])
  rw [D]; linarith

lemma D_le_one {x : ℝ} : D x ≤ 1 := by
  have := Real.sqrt_nonneg (1 - x ^ 2); rw [D]; linarith

lemma pos_D : Pos D := ⟨_, appr_of_hasSum d_nonneg fun _ hx => hasSum_D hx⟩

lemma pos_D2 : Pos D2 := by
  have h := ((Pos.const (c := 1 / 2) (by norm_num)).mul pos_D).series (a := d) (A := 1 / 2)
    (fun x _ _ => by have := D_le_one (x := x); linarith) d_nonneg d_le
  refine h.congr fun x _ => ?_
  have h1 := D_le_one (x := x)
  have h2 := D_nonneg (x := x)
  exact (hasSum_sqrt (abs_lt.2 ⟨by linarith, by linarith⟩)).tsum_eq

/-- The graviton pole in spin `l` against the absorber, uniformly in `l`. -/
theorem pole_sq_le (l : ℕ) {q : ℝ} (hq : 0 ≤ q) :
    W l q (fun x => 1 / (1 - x ^ 2)) ^ 2
      ≤ W l q (fun x => 4 / (1 - x ^ 2) ^ 3) * W l q (fun x => 1 + D x) := by
  refine W_cs hq (c := fun _ => 1) (u := fun k => 4 * ((k + 2).choose 2 : ℝ))
    (v := fun k => (if k = 0 then 1 else 0) + d k) (Bf := 1) (Bg := 4) (Bh := 2)
    (fun _ => zero_le_one) (fun k => by positivity)
    (fun k => add_nonneg (by split_ifs <;> norm_num) (d_nonneg k)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro k
    cases k with
    | zero => simp [d]
    | succ k =>
      have h := d_lower k
      have h1 := d_nonneg (k + 1)
      rw [if_neg (Nat.succ_ne_zero k), Nat.cast_choose_two]
      push_cast
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith [mul_nonneg hk h1]
  · intro x hx
    have := hasSum_geometric_of_abs_lt_one (sq_lt_one' hx)
    simpa only [one_mul, pow_mul, one_div] using this
  · intro x hx
    have h := (hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 2 (r := x ^ 2)
      (by rw [Real.norm_eq_abs]; exact sq_lt_one' hx)).mul_left 4
    convert h using 1
    · funext k; rw [pow_mul]; ring
    · ring
  · intro x hx
    have h0 : HasSum (fun k : ℕ => (if k = 0 then (1 : ℝ) else 0) * x ^ (2 * k)) 1 := by
      have := hasSum_ite_eq (0 : ℕ) (1 : ℝ)
      convert this using 1
      funext k; by_cases hk : k = 0 <;> simp [hk]
    convert h0.add (hasSum_D hx) using 1
    funext k; ring
  · intro x h0 h1
    have h2 : 0 < 1 - x ^ 2 := by nlinarith
    have e : (1 - x ^ 2) ^ 3 * (1 / (1 - x ^ 2)) = (1 - x ^ 2) ^ 2 := by field_simp
    rw [e]; exact pow_le_one₀ h2.le (by nlinarith)
  · intro x h0 h1
    have h2 : 0 < 1 - x ^ 2 := by nlinarith
    have e : (1 - x ^ 2) ^ 3 * (4 / (1 - x ^ 2) ^ 3) = 4 := by field_simp
    exact e.le
  · intro x h0 h1
    have h2 : 0 ≤ 1 - x ^ 2 := by nlinarith
    have h3 : (1 - x ^ 2) ^ 3 ≤ 1 := pow_le_one₀ h2 (by nlinarith)
    show (1 - x ^ 2) ^ 3 * (1 + D x) ≤ 2
    nlinarith [D_le_one (x := x), D_nonneg (x := x), pow_nonneg h2 3]

/-- The absorber at fixed energy; `m = μ√(s/2)`. -/
noncomputable def Ab (m x : ℝ) : ℝ := 1 / ((1 + m * √(1 - x)) * (1 + m * √(1 + x)))

lemma Ab_mem {m : ℝ} (hm : 0 ≤ m) (x : ℝ) : 0 ≤ Ab m x ∧ Ab m x ≤ 1 := by
  have h1 : 1 ≤ 1 + m * √(1 - x) := by have := Real.sqrt_nonneg (1 - x); nlinarith [mul_nonneg hm this]
  have h2 : 1 ≤ 1 + m * √(1 + x) := by have := Real.sqrt_nonneg (1 + x); nlinarith [mul_nonneg hm this]
  constructor
  · unfold Ab; positivity
  · unfold Ab; rw [div_le_one (by positivity)]; nlinarith

noncomputable def kap (m : ℝ) : ℝ := m * (m + 1 / 2) / (1 + m) ^ 4

/-- **Lower bound for the absorption in every spin.** -/
theorem absorber_lower (l : ℕ) {q m : ℝ} (hq : 0 ≤ q) (hm : 0 < m) :
    kap m * W l q (fun x => 1 + D x) ≤ W l q (Ab m) ∧ Pos (Ab m) := by
  let Y : ℝ → ℝ := fun x => 2 * m / (1 + m) ^ 2 * D2 x + m ^ 2 / (1 + m) ^ 2 * D x
  have pY : Pos Y := ((Pos.const (by positivity)).mul pos_D2).add ((Pos.const (by positivity)).mul pos_D)
  -- all square roots in terms of r1, r2
  have facts : ∀ x, |x| < 1 → D2 x = 1 - (√(1 - x) + √(1 + x)) / 2 ∧ D x = 1 - √(1 - x) * √(1 + x) ∧
      √(1 - x) ^ 2 + √(1 + x) ^ 2 = 2 := by
    intro x hx
    have ⟨a1, a2⟩ := abs_lt.1 hx
    have s1 := Real.sq_sqrt (show 0 ≤ 1 - x by linarith)
    have s2 := Real.sq_sqrt (show 0 ≤ 1 + x by linarith)
    have hD : D x = 1 - √(1 - x) * √(1 + x) := by
      rw [D, ← Real.sqrt_mul (by linarith)]; congr 2; ring
    refine ⟨?_, hD, by rw [s1, s2]; ring⟩
    rw [D2, hD]
    have : 1 - 1 / 2 * (1 - √(1 - x) * √(1 + x)) = ((√(1 - x) + √(1 + x)) / 2) ^ 2 := by
      nlinarith
    rw [this, Real.sqrt_sq (by positivity)]
  have hY : ∀ x, |x| < 1 → (1 + m) ^ 2 * (1 - Y x) = (1 + m * √(1 - x)) * (1 + m * √(1 + x)) := by
    intro x hx
    obtain ⟨e1, e2, -⟩ := facts x hx
    simp only [Y, e1, e2]; field_simp; ring
  have hden : ∀ x, 1 ≤ (1 + m * √(1 - x)) * (1 + m * √(1 + x)) := by
    intro x
    have h1 : 0 ≤ m * √(1 - x) := by positivity
    have h2 : 0 ≤ m * √(1 + x) := by positivity
    nlinarith [mul_nonneg h1 h2]
  have hY1 : ∀ x, |x| < 1 → Y x < 1 := by
    intro x hx
    have h1 := hY x hx
    have h2 := hden x
    by_contra h; push Not at h
    nlinarith [mul_nonneg (sq_nonneg (1 + m)) (sub_nonneg.2 h)]
  have pG : Pos fun x => 1 / (1 - Y x) := by
    have h := pY.series (a := fun _ => 1) (A := 1)
      (fun x h0 h1 => hY1 x (by rwa [abs_of_nonneg h0])) (fun _ => zero_le_one) (fun _ => le_rfl)
    refine h.congr fun x hx => ?_
    simp only [one_mul, one_div]
    apply tsum_geometric_of_abs_lt_one
    exact lt_of_le_of_lt (pY.abs_le hx) (hY1 _ (by rwa [abs_abs]))
  have hAb : ∀ x, |x| < 1 → 1 / (1 + m) ^ 2 * (1 / (1 - Y x)) = Ab m x := by
    intro x hx
    rw [Ab, ← hY x hx, one_div_mul_one_div]
  have pAb : Pos (Ab m) := ((Pos.const (by positivity)).mul pG).congr hAb
  refine ⟨?_, pAb⟩
  have hk0 : 0 < kap m := by unfold kap; positivity
  have hk1 : 0 ≤ 1 / (1 + m) ^ 2 - kap m := by
    have : 1 / (1 + m) ^ 2 - kap m = (1 + 3 / 2 * m) / (1 + m) ^ 4 := by
      unfold kap; field_simp; ring
    rw [this]; positivity
  let R : ℝ → ℝ := fun x => (1 / (1 + m) ^ 2 - kap m) + 1 / (1 + m) ^ 2 *
    (m / (1 + m) ^ 2 * (D2 x * D2 x) + (Y x * Y x) * (1 / (1 - Y x)))
  have pR : Pos R := (Pos.const hk1).add ((Pos.const (by positivity)).mul
    (((Pos.const (by positivity)).mul (pos_D2.mul pos_D2)).add ((pY.mul pY).mul pG)))
  have hsplit : ∀ x, |x| < 1 → Ab m x = kap m * (1 + D x) + R x := by
    intro x hx
    have h1 : 1 - Y x ≠ 0 := by have := hY1 x hx; linarith
    obtain ⟨e1, e2, e3⟩ := facts x hx
    have hYe : Y x = m * (m + 1 / 2) / (1 + m) ^ 2 * D x + m / (1 + m) ^ 2 * (D2 x * D2 x) := by
      simp only [Y, e1, e2]; field_simp; linear_combination (-1) * e3
    have hg : 1 / (1 - Y x) = 1 + Y x + Y x * Y x * (1 / (1 - Y x)) := by field_simp; ring
    rw [← hAb x hx, hg]
    simp only [R]
    have hk : kap m = 1 / (1 + m) ^ 2 * (m * (m + 1 / 2) / (1 + m) ^ 2) := by
      unfold kap; field_simp
    rw [hk]
    linear_combination 1 / (1 + m) ^ 2 * hYe
  have pD1 : Pos fun x => kap m * (1 + D x) :=
    (Pos.const hk0.le).mul ((Pos.const zero_le_one).add pos_D)
  have cube : ∀ x : ℝ, 0 ≤ x → x < 1 → 0 ≤ (1 - x ^ 2) ^ 3 ∧ (1 - x ^ 2) ^ 3 ≤ 1 := by
    intro x h0 h1
    have h2 : 0 ≤ 1 - x ^ 2 := by nlinarith
    exact ⟨by positivity, pow_le_one₀ h2 (by nlinarith)⟩
  have bAll : ∀ x, 0 ≤ x → x < 1 → 0 ≤ kap m * (1 + D x) ∧ 0 ≤ R x ∧
      kap m * (1 + D x) + R x ≤ 1 := by
    intro x h0 h1
    refine ⟨pD1.nonneg h0 h1, pR.nonneg h0 h1, ?_⟩
    rw [← hsplit x (by rwa [abs_of_nonneg h0])]; exact (Ab_mem hm.le x).2
  have b1 : Bdd (fun x => kap m * (1 + D x)) 1 := by
    intro x h0 h1
    obtain ⟨c1, c2⟩ := cube x h0 h1; obtain ⟨a1, a2, a3⟩ := bAll x h0 h1
    exact mul_le_one₀ c2 a1 (by linarith)
  have b2 : Bdd R 1 := by
    intro x h0 h1
    obtain ⟨c1, c2⟩ := cube x h0 h1; obtain ⟨a1, a2, a3⟩ := bAll x h0 h1
    exact mul_le_one₀ c2 a2 (by linarith)
  rw [W_congr hsplit, W_add hq pD1 b1 pR b2, W_smul]
  linarith [W_nonneg (l := l) hq pR b2]

end QGRf

#print axioms QGRf.pole_sq_le
#print axioms QGRf.absorber_lower
