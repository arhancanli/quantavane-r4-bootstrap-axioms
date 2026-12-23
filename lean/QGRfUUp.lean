import QGRfUPsi

/-! # Upper bounds for the Taylor coefficients of one block (PROOF.md, Lemma 2 (b), (c)), `v = 16` -/

open Finset PowerSeries

namespace QGRf

/-- coefficients of `(1-z)^{-b}` -/
noncomputable def dd (b : ℝ) (j : ℕ) : ℝ := (-1) ^ j * cc (-b) j

lemma dd_succ (b : ℝ) (j : ℕ) : dd b (j + 1) = dd b j * ((b + j) / (j + 1)) := by
  have : (j : ℝ) + 1 ≠ 0 := by positivity
  rw [dd, dd, cc, pow_succ]; field_simp; ring

lemma dd_nonneg {b : ℝ} (hb : 0 ≤ b) : ∀ j, 0 ≤ dd b j
  | 0 => by simp [dd, cc]
  | j + 1 => by rw [dd_succ]; exact mul_nonneg (dd_nonneg hb j) (by positivity)

lemma cc_abs (a : ℝ) : ∀ j, |cc a j| ≤ dd |a| j
  | 0 => by simp [dd, cc]
  | j + 1 => by
      have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      rw [dd_succ, cc, abs_mul, abs_div, abs_of_pos hj]
      refine mul_le_mul (cc_abs a j) ?_ (by positivity) (dd_nonneg (abs_nonneg a) j)
      gcongr
      have := abs_sub a (j : ℝ)
      rwa [abs_of_nonneg (Nat.cast_nonneg j : (0 : ℝ) ≤ (j : ℝ))] at this

lemma dd_hasSum {b y : ℝ} (h0 : 0 ≤ y) (h1 : y < 1) : HasSum (fun j => dd b j * y ^ j) ((1 - y)⁻¹ ^ b) := by
  have h := (cc_hasSum (-b) (w := -y) (by rw [abs_neg, abs_of_nonneg h0]; exact h1)).2
  have e : (1 + -y) ^ (-b) = (1 - y)⁻¹ ^ b := by
    rw [← sub_eq_add_neg, Real.rpow_neg (by linarith), Real.inv_rpow (by linarith)]
  rw [e] at h
  refine HasSum.congr_fun h fun j => ?_
  rw [dd, neg_pow y]; ring

lemma dom_mul {f g F H : PowerSeries ℝ} (hf : ∀ k, |coeff k f| ≤ coeff k F) (hg : ∀ k, |coeff k g| ≤ coeff k H) (k : ℕ) :
    |coeff k (f * g)| ≤ coeff k (F * H) := by
  rw [coeff_mul, coeff_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => ?_)
  rw [abs_mul]
  exact mul_le_mul (hf _) (hg _) (abs_nonneg _) ((abs_nonneg _).trans (hf _))

lemma nn_abs {f : PowerSeries ℝ} (hf : NN f) (k : ℕ) : |coeff k f| ≤ coeff k f := (abs_of_nonneg (hf k)).le

lemma geo_step {f : PowerSeries ℝ} (hf : NN f) (r : ℝ) (k : ℕ) : r * coeff k (f * geo r) ≤ coeff (k + 1) (f * geo r) := by
  have h := hf (k + 1)
  have e : f = f * geo r - C r * (f * geo r * X) := by
    calc f = f * (geo r * (1 - C r * X)) := by rw [geo_mul, mul_one]
      _ = _ := by ring
  rw [e, map_sub, coeff_C_mul, coeff_succ_mul_X] at h
  linarith

/-- the majorant of the binomial factor against a geometric series -/
lemma bser_dom {r : ℝ} (a : ℝ) (hr : 3 / 4 ≤ r) (k : ℕ) :
    |coeff k (bser a * geo r)| ≤ coeff k (C ((9 / 5 : ℝ) ^ |a|) * geo r) := by
  have hr0 : 0 < r := by linarith
  have hy : 1 / (3 * r) ≤ 4 / 9 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  rw [coeff_C_mul, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [bser, geo, coeff_mk]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have b1 : ∀ j ∈ range k.succ, |cc a j * (1 / 3) ^ j * r ^ (k - j)| ≤ r ^ k * (dd |a| j * (1 / (3 * r)) ^ j) := by
    intro j hj
    have hj' : j ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hj)
    have e : r ^ k = r ^ (k - j) * r ^ j := by rw [← pow_add, Nat.sub_add_cancel hj']
    rw [abs_mul, abs_mul, abs_of_pos (pow_pos hr0 _), abs_of_pos (by positivity : (0 : ℝ) < (1 / 3) ^ j)]
    calc |cc a j| * (1 / 3) ^ j * r ^ (k - j) ≤ dd |a| j * (1 / 3) ^ j * r ^ (k - j) := by gcongr; exact cc_abs a j
      _ = _ := by rw [e, one_div, one_div, mul_inv, mul_pow, inv_pow r]; field_simp
  refine (sum_le_sum b1).trans ?_
  rw [← mul_sum, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (pow_pos hr0 k).le
  have hs := dd_hasSum (b := |a|) (y := 1 / (3 * r)) (by positivity) (by linarith)
  refine (sum_le_hasSum _ (fun j _ => mul_nonneg (dd_nonneg (abs_nonneg a) j) (by positivity)) hs).trans ?_
  refine Real.rpow_le_rpow (by have : 0 < 1 - 1 / (3 * r) := by linarith
                               positivity) ?_ (abs_nonneg a)
  rw [inv_le_comm₀ (by linarith) (by norm_num)]; norm_num at hy ⊢; linarith

/-- the constant in front, in terms of `e^{|θ|}` -/
lemma front {θ q K : ℝ} (hq : 1 ≤ q) (hq2 : 4 / 3 * q ≤ K) (hK : K ≤ 27 / 10) :
    (1 / 4 : ℝ) ^ θ * 3 ^ (4 + θ) * q ^ |4 + θ| ≤ 81 * q ^ 4 * Real.exp |θ| := by
  have q0 : 0 < q := by linarith
  have e1 : (1 / 4 : ℝ) ^ θ * 3 ^ (4 + θ) = 81 * (3 / 4) ^ θ := by
    rw [Real.rpow_add (by norm_num), show (3 / 4 : ℝ) = 1 / 4 * 3 by norm_num, Real.mul_rpow (by norm_num) (by norm_num)]
    norm_num; ring
  have e2 : (3 / 4 : ℝ) ^ θ ≤ (4 / 3) ^ |θ| := by
    rw [show (3 / 4 : ℝ) = (4 / 3)⁻¹ by norm_num, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_abs θ)
  have e3 : q ^ |4 + θ| ≤ q ^ 4 * q ^ |θ| := by
    rw [← Real.rpow_natCast, ← Real.rpow_add q0]
    refine Real.rpow_le_rpow_of_exponent_le hq ((abs_add_le _ _).trans (by norm_num))
  have e4 : (4 / 3 : ℝ) ^ |θ| * q ^ |θ| ≤ Real.exp |θ| := by
    rw [← Real.mul_rpow (by norm_num) q0.le, ← Real.exp_one_rpow]
    exact Real.rpow_le_rpow (by positivity) (by have := Real.exp_one_gt_d9; linarith) (abs_nonneg θ)
  rw [e1]
  calc 81 * (3 / 4 : ℝ) ^ θ * q ^ |4 + θ| ≤ 81 * (4 / 3) ^ |θ| * (q ^ 4 * q ^ |θ|) := by gcongr
    _ = 81 * q ^ 4 * ((4 / 3 : ℝ) ^ |θ| * q ^ |θ|) := by ring
    _ ≤ _ := by gcongr

/-- **Lemma 2 (b)**: `p ≥ 13`, every `κ`. -/
theorem psi_upper {p : ℝ} (hp : 13 ≤ p) (κ : ℝ) (k : ℕ) :
    |Ps p κ k| ≤ 1701 * Real.exp |κ / 32| * (((p + 3) ^ 5)⁻¹ * coeff k (geo ((p - 1) / (p + 3)) ^ 5)) := by
  have h3 : 0 < p + 3 := by linarith
  set r := (p - 1) / (p + 3) with hr'
  have hr : 3 / 4 ≤ r := by rw [hr', le_div_iff₀ h3]; linarith
  set a := 4 + κ / 32 with ha
  set c := (9 / 5 : ℝ) ^ |a| with hc
  have c0 : 0 < c := by positivity
  have g := geo_nn (by linarith : 0 ≤ r)
  have T0 : NN (geo r ^ 5) := g.pow 5
  have U : ∀ k, |coeff k (bser a * geo r ^ 5)| ≤ coeff k (C c * geo r ^ 5) := fun k => by
    have := dom_mul (bser_dom a hr) (nn_abs (g.pow 4)) k
    rwa [show bser a * geo r * geo r ^ 4 = bser a * geo r ^ 5 by ring,
      show C c * geo r * geo r ^ 4 = C c * geo r ^ 5 by ring] at this
  set ea : PowerSeries ℝ := PowerSeries.mk fun j => |coeff j eser| with hea
  have E : ∀ j, |coeff j eser| ≤ coeff j ea := fun j => by simp [hea]
  have h1 := dom_mul E U k
  have st : ∀ k, r * coeff k (geo r ^ 5) ≤ coeff (k + 1) (geo r ^ 5) := fun k => by
    rw [show geo r ^ 5 = geo r ^ 4 * geo r by ring]; exact geo_step (g.pow 4) r k
  have h2 := abs_le.1 (perturb (V := geo r ^ 5) (e := ea) hr (by norm_num : (0 : ℝ) ≤ 1 / 7) T0 st
    (fun j hj => by rw [hea, coeff_mk, abs_abs]; exact eser_coeff.2 j hj) k)
  have h3' : coeff 0 ea ≤ 8 / 7 := by
    rw [hea, coeff_mk, abs_le]; have := abs_le.1 eser_coeff.1; constructor <;> linarith
  have h4 : coeff k (ea * (C c * geo r ^ 5)) ≤ 2 * c * coeff k (geo r ^ 5) := by
    rw [show ea * (C c * geo r ^ 5) = C c * (ea * geo r ^ 5) by ring, coeff_C_mul]
    have := mul_le_mul_of_nonneg_right h3' (T0 k)
    nlinarith [h2.2, T0 k, mul_le_mul_of_nonneg_left (by nlinarith [h2.2, T0 k] :
      coeff k (ea * geo r ^ 5) ≤ 2 * coeff k (geo r ^ 5)) c0.le]
  have hf := front (θ := κ / 32) (q := 9 / 5) (K := 12 / 5) (by norm_num) (by norm_num) (by norm_num)
  have hP : 0 < ((p + 3) ^ 5)⁻¹ := by positivity
  unfold Ps
  rw [abs_mul, abs_of_pos (by positivity)]
  calc _ ≤ (1 / 4 : ℝ) ^ (κ / 32) * 3 ^ a * ((p + 3) ^ 5)⁻¹ * (2 * c * coeff k (geo r ^ 5)) := by
        gcongr; exact h1.trans h4
    _ = 2 * ((1 / 4 : ℝ) ^ (κ / 32) * 3 ^ a * c) * (((p + 3) ^ 5)⁻¹ * coeff k (geo r ^ 5)) := by ring
    _ ≤ 2 * (81 * (9 / 5) ^ 4 * Real.exp |κ / 32|) * (((p + 3) ^ 5)⁻¹ * coeff k (geo r ^ 5)) := by
        have := mul_nonneg hP.le (T0 k)
        gcongr
    _ ≤ _ := by
        have := mul_nonneg hP.le (T0 k)
        have h5 := mul_nonneg (Real.exp_pos |κ / 32|).le this
        nlinarith

/-- `∑ |f_k| ρ^k ≤ B` -/
def Mb (f : PowerSeries ℝ) (ρ B : ℝ) : Prop := ∃ S, S ≤ B ∧ HasSum (fun k => |coeff k f| * ρ ^ k) S

lemma Mb.mul {f g : PowerSeries ℝ} {ρ A B : ℝ} (hρ : 0 ≤ ρ) (hf : Mb f ρ A) (hg : Mb g ρ B) : Mb (f * g) ρ (A * B) := by
  obtain ⟨S, h1, s1⟩ := hf
  obtain ⟨T, h2, s2⟩ := hg
  set fa : PowerSeries ℝ := PowerSeries.mk fun j => |coeff j f|
  set ga : PowerSeries ℝ := PowerSeries.mk fun j => |coeff j g|
  have p1 : ∀ k, 0 ≤ |coeff k f| * ρ ^ k := fun k => by positivity
  have p2 : ∀ k, 0 ≤ |coeff k g| * ρ ^ k := fun k => by positivity
  have e1 : Ev fa ρ S := ⟨by simpa [fa, abs_of_nonneg hρ] using s1.summable, by simpa [fa] using s1⟩
  have e2 : Ev ga ρ T := ⟨by simpa [ga, abs_of_nonneg hρ] using s2.summable, by simpa [ga] using s2⟩
  have e3 := (e1.mul e2).2
  have d := dom_mul (f := f) (g := g) (F := fa) (H := ga) (fun k => by simp [fa]) (fun k => by simp [ga])
  have sm : Summable fun k => |coeff k (f * g)| * ρ ^ k :=
    Summable.of_nonneg_of_le (fun k => by positivity) (fun k => mul_le_mul_of_nonneg_right (d k) (by positivity)) e3.summable
  refine ⟨_, ?_, sm.hasSum⟩
  have S0 : 0 ≤ S := s1.nonneg p1
  have T0 : 0 ≤ T := s2.nonneg p2
  exact (hasSum_le (fun k => mul_le_mul_of_nonneg_right (d k) (by positivity)) sm.hasSum e3).trans
    (mul_le_mul h1 h2 T0 (S0.trans h1))

lemma Mb.coeff_le {f : PowerSeries ℝ} {ρ B : ℝ} (hρ : 0 < ρ) (h : Mb f ρ B) (k : ℕ) : |coeff k f| ≤ B * ρ⁻¹ ^ k := by
  obtain ⟨S, h1, s1⟩ := h
  have := (le_hasSum s1 k fun j _ => by positivity).trans h1
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]; exact this

/-- **Lemma 2 (c)**: `0 < p < 13`, every `κ`. -/
theorem psi_low {p : ℝ} (h0 : 0 < p) (hp : p ≤ 13) (κ : ℝ) (k : ℕ) :
    |Ps p κ k| ≤ 10 ^ 7 * Real.exp |κ / 32| * (4 / 5) ^ k := by
  have h3 : 0 < p + 3 := by linarith
  set r := (p - 1) / (p + 3) with hr'
  have hr : |r| ≤ 3 / 4 := by
    rw [hr', abs_div, abs_of_pos h3, div_le_iff₀ h3, abs_le]; constructor <;> linarith
  set a := 4 + κ / 32 with ha
  have m1 : Mb (geo r) (5 / 4) 16 := by
    have e : ∀ k, |coeff k (geo r)| * (5 / 4) ^ k = (|r| * (5 / 4)) ^ k := fun k => by simp [geo, mul_pow]
    unfold Mb; simp only [e]
    refine ⟨_, ?_, hasSum_geometric_of_lt_one (by positivity) (by linarith)⟩
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have m2 : Mb (bser a) (5 / 4) ((12 / 7) ^ |a|) := by
    have hs := dd_hasSum (b := |a|) (y := 5 / 12) (by norm_num) (by norm_num)
    have d : ∀ k, |coeff k (bser a)| * (5 / 4) ^ k ≤ dd |a| k * (5 / 12) ^ k := fun k => by
      simp only [bser, coeff_mk]
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (1 / 3) ^ k), mul_assoc, ← mul_pow]
      norm_num
      exact cc_abs a k
    have sm := Summable.of_nonneg_of_le (fun k => by positivity) d hs.summable
    refine ⟨_, (hasSum_le d sm.hasSum hs).trans (le_of_eq (by norm_num)), sm.hasSum⟩
  have m3 : Mb eser (5 / 4) 2 := by
    have d : ∀ k, |coeff k eser| * (5 / 4) ^ k ≤ 1 / 7 * (5 / 8) ^ k + if k = 0 then 1 else 0 := fun k => by
      rcases Nat.eq_zero_or_pos k with h | h
      · subst h; have := abs_le.1 eser_coeff.1; simp only [pow_zero, mul_one, if_true]
        rw [abs_le]; constructor <;> linarith
      · rw [if_neg (by omega), add_zero]
        calc |coeff k eser| * (5 / 4) ^ k ≤ 1 / 7 * (1 / 2) ^ k * (5 / 4) ^ k :=
              mul_le_mul_of_nonneg_right (eser_coeff.2 k h) (by positivity)
          _ = 1 / 7 * (5 / 8) ^ k := by rw [mul_assoc, ← mul_pow]; norm_num
    have hs := ((hasSum_geometric_of_lt_one (by norm_num) (by norm_num : (5 / 8 : ℝ) < 1)).mul_left (1 / 7)).add
      (hasSum_ite_eq 0 (1 : ℝ))
    have sm := Summable.of_nonneg_of_le (fun k => by positivity) d hs.summable
    exact ⟨_, (hasSum_le d sm.hasSum hs).trans (by norm_num), sm.hasSum⟩
  have hρ : (0 : ℝ) ≤ 5 / 4 := by norm_num
  have m4 := m1.mul hρ (m1.mul hρ (m1.mul hρ (m1.mul hρ m1)))
  have m5 := (m3.mul hρ (m2.mul hρ m4)).coeff_le (by norm_num) k
  rw [show geo r * (geo r * (geo r * (geo r * geo r))) = geo r ^ 5 by ring] at m5
  have hf := front (θ := κ / 32) (q := 12 / 7) (K := 16 / 7) (by norm_num) (by norm_num) (by norm_num)
  have hP : ((p + 3) ^ 5)⁻¹ ≤ 1 / 243 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) (by linarith : 3 ≤ p + 3) 5
    norm_num at this ⊢; linarith
  have hP0 : 0 < ((p + 3) ^ 5)⁻¹ := by positivity
  unfold Ps
  rw [abs_mul, abs_of_pos (by positivity)]
  calc _ ≤ (1 / 4 : ℝ) ^ (κ / 32) * 3 ^ a * ((p + 3) ^ 5)⁻¹ *
        (2 * ((12 / 7) ^ |a| * (16 * (16 * (16 * (16 * 16))))) * (5 / 4)⁻¹ ^ k) := by gcongr
    _ = ((1 / 4 : ℝ) ^ (κ / 32) * 3 ^ a * (12 / 7) ^ |a|) * ((p + 3) ^ 5)⁻¹ * (2 * 16 ^ 5) * (4 / 5) ^ k := by
        rw [show (5 / 4 : ℝ)⁻¹ = 4 / 5 by norm_num]; ring
    _ ≤ (81 * (12 / 7) ^ 4 * Real.exp |κ / 32|) * (1 / 243) * (2 * 16 ^ 5) * (4 / 5) ^ k := by gcongr
    _ ≤ _ := by
        have : 0 ≤ Real.exp |κ / 32| * (4 / 5) ^ k := by positivity
        nlinarith

end QGRf

#print axioms QGRf.psi_upper
#print axioms QGRf.psi_low
