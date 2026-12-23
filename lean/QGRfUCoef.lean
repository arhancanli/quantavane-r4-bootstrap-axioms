import QGRfPhys
import Mathlib.RingTheory.PowerSeries.Basic

/-! # Positivity of the Taylor coefficients of one block (PROOF.md, Lemma 2, algebraic part) -/

open Finset PowerSeries

namespace QGRf

/-- coefficients of `(1+z)^a` -/
noncomputable def cc (a : ℝ) : ℕ → ℝ
  | 0 => 1
  | j + 1 => cc a j * ((a - j) / (j + 1))

lemma alt_sum : ∀ (k : ℕ) (c θ : ℕ → ℝ), (∀ i, 0 ≤ θ i ∧ θ i ≤ 1) → (∀ i, c (i + 1) = -θ i * c i) → 0 ≤ c 0 →
    0 ≤ ∑ i ∈ range (k + 1), c i ∧ ∑ i ∈ range (k + 1), c i ≤ c 0
  | 0, c, θ, _, _, h0 => by simpa using h0
  | k + 1, c, θ, hθ, hc, h0 => by
      have h1 : c 1 = -θ 0 * c 0 := hc 0
      obtain ⟨i1, i2⟩ := alt_sum k (fun i => -c (i + 1)) (fun i => θ (i + 1)) (fun i => hθ (i + 1))
        (fun i => by rw [hc (i + 1)]; ring)
        (by simp only [zero_add]; rw [h1]; nlinarith [mul_nonneg (hθ 0).1 h0])
      rw [sum_range_succ']
      simp only [zero_add, sum_neg_distrib] at i1 i2
      have := mul_le_mul_of_nonneg_right (hθ 0).2 h0
      constructor <;> nlinarith

/-- **the partial sums of the binomial series of `(1+y)^a`, `a ≥ 0`, `0 ≤ y ≤ 1`, are at least `1`** -/
theorem binom_partial {a y : ℝ} (ha : 0 ≤ a) (h0 : 0 ≤ y) (h1 : y ≤ 1) (k : ℕ) :
    1 ≤ ∑ j ∈ range (k + 1), cc a j * y ^ j := by
  set m := max 1 ⌈a⌉₊ with hm
  have m1 : 1 ≤ m := le_max_left _ _
  have ma : a ≤ m := (Nat.le_ceil a).trans (by exact_mod_cast le_max_right 1 ⌈a⌉₊)
  have pos : ∀ j, j ≤ m → 0 ≤ cc a j := by
    intro j
    induction j with
    | zero => intro _; simp [cc]
    | succ j ih =>
      intro hj
      have hja : (j : ℝ) ≤ a := by
        rcases Nat.eq_zero_or_pos j with h | h
        · simpa [h] using ha
        · have : j < ⌈a⌉₊ := by
            rcases le_max_iff.1 (le_refl m) with h' | h' <;> omega
          exact (Nat.lt_ceil.1 this).le
      have := ih (by omega)
      rw [cc]
      exact mul_nonneg this (div_nonneg (by linarith) (by positivity))
  have first : ∀ n, 1 ≤ n → n ≤ m + 1 → 1 ≤ ∑ j ∈ range n, cc a j * y ^ j := by
    intro n hn hnm
    have := single_le_sum (f := fun j => cc a j * y ^ j) (s := range n)
      (fun j hj => mul_nonneg (pos j (by have := mem_range.1 hj; omega)) (pow_nonneg h0 j)) (mem_range.2 hn)
    simpa [cc] using this
  rcases Nat.lt_or_ge k m with hk | hk
  · exact first (k + 1) (by omega) (by omega)
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [add_assoc, sum_range_add]
    have h2 := (alt_sum i (fun j => cc a (m + j) * y ^ (m + j)) (fun j => ((m + j : ℕ) - a) / ((m + j : ℕ) + 1) * y)
      (fun j => ?_) (fun j => ?_) (mul_nonneg (pos _ le_rfl) (pow_nonneg h0 _))).1
    · linarith [first m m1 (by omega)]
    · have hj : a ≤ ((m + j : ℕ) : ℝ) := ma.trans (by exact_mod_cast Nat.le_add_right m j)
      have hd : (0 : ℝ) < ((m + j : ℕ) : ℝ) + 1 := by positivity
      have q0 : 0 ≤ (((m + j : ℕ) : ℝ) - a) / (((m + j : ℕ) : ℝ) + 1) := div_nonneg (by linarith) hd.le
      have q1 : (((m + j : ℕ) : ℝ) - a) / (((m + j : ℕ) : ℝ) + 1) ≤ 1 := (div_le_one hd).2 (by linarith)
      exact ⟨mul_nonneg q0 h0, mul_le_one₀ q1 h0 h1⟩
    · simp only [← add_assoc]
      rw [cc, pow_succ]
      have hd : ((m + j : ℕ) : ℝ) + 1 ≠ 0 := by positivity
      field_simp; ring

/-- non-negative coefficients -/
def NN (f : PowerSeries ℝ) : Prop := ∀ k, 0 ≤ coeff k f

lemma NN.mul {f g : PowerSeries ℝ} (hf : NN f) (hg : NN g) : NN (f * g) := fun k => by
  rw [coeff_mul]; exact sum_nonneg fun p _ => mul_nonneg (hf _) (hg _)

lemma NN.pow {f : PowerSeries ℝ} (hf : NN f) : ∀ n : ℕ, NN (f ^ n)
  | 0 => fun k => by rw [pow_zero, coeff_one]; split_ifs <;> norm_num
  | n + 1 => by rw [pow_succ]; exact (hf.pow n).mul hf

/-- the geometric series `1/(1 - r z)` -/
noncomputable def geo (r : ℝ) : PowerSeries ℝ := PowerSeries.mk fun k => r ^ k
/-- `(1 + z/3)^a` -/
noncomputable def bser (a : ℝ) : PowerSeries ℝ := PowerSeries.mk fun j => cc a j * (1 / 3) ^ j

lemma geo_nn {r : ℝ} (hr : 0 ≤ r) : NN (geo r) := fun k => by simp only [geo, coeff_mk]; positivity

lemma geo_mul (r : ℝ) : geo r * (1 - C r * X) = 1 := by
  ext k
  rw [mul_sub, mul_one, ← mul_assoc, map_sub]
  rcases k with - | k
  · simp [geo]
  · rw [coeff_succ_mul_X, mul_comm (geo r), coeff_C_mul, coeff_one]
    simp [geo, pow_succ, mul_comm]

lemma bser_geo {a r : ℝ} (ha : 0 ≤ a) (hr : 1 / 3 ≤ r) : NN (bser a * geo r - geo r) := by
  intro k
  have hr0 : 0 < r := by linarith
  rw [map_sub, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [bser, geo, coeff_mk]
  have h := binom_partial (y := 1 / (3 * r)) ha (by positivity) ((div_le_one (by positivity)).2 (by linarith)) k
  have e : ∑ j ∈ range k.succ, cc a j * (1 / 3) ^ j * r ^ (k - j)
      = r ^ k * ∑ j ∈ range (k + 1), cc a j * (1 / (3 * r)) ^ j := by
    rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hj' : j ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hj)
    have : r ^ k = r ^ (k - j) * r ^ j := by rw [← pow_add, Nat.sub_add_cancel hj']
    rw [this, one_div, one_div, mul_inv, mul_pow, inv_pow r]
    field_simp
  rw [e]
  nlinarith [pow_pos hr0 k]

/-- **Lemma 2, Step 1**: `V = (1+z/3)^a (1-rz)⁻⁵`, `a ≥ 0`: the coefficients are at least those of
`(1-rz)⁻⁵`, and `V_{k+1} ≥ r V_k`. -/
theorem block_pos {a r : ℝ} (ha : 0 ≤ a) (hr : 1 / 3 ≤ r) :
    (∀ k, coeff k (geo r ^ 5) ≤ coeff k (bser a * geo r ^ 5)) ∧ NN (bser a * geo r ^ 5) ∧
    ∀ k, r * coeff k (bser a * geo r ^ 5) ≤ coeff (k + 1) (bser a * geo r ^ 5) := by
  have hr0 : 0 ≤ r := by linarith
  have g0 := geo_nn hr0
  have h1 := bser_geo ha hr
  have h2 : NN (bser a * geo r) := fun k => by
    have h := h1 k; have h' := g0 k; rw [map_sub] at h; linarith
  have key : ∀ k, coeff k (geo r ^ 5) ≤ coeff k (bser a * geo r ^ 5) := fun k => by
    have h := (h1.mul (g0.pow 4)) k
    rw [show (bser a * geo r - geo r) * geo r ^ 4 = bser a * geo r ^ 5 - geo r ^ 5 by ring, map_sub] at h
    linarith
  refine ⟨key, fun k => ((g0.pow 5) k).trans (key k), fun k => ?_⟩
  have h := (h2.mul (g0.pow 3)) (k + 1)
  have e : bser a * geo r * geo r ^ 3 = bser a * geo r ^ 5 - C r * (bser a * geo r ^ 5 * X) := by
    calc bser a * geo r * geo r ^ 3 = bser a * geo r ^ 4 * 1 := by ring
      _ = bser a * geo r ^ 4 * (geo r * (1 - C r * X)) := by rw [geo_mul]
      _ = _ := by ring
  rw [e, map_sub, coeff_C_mul, coeff_succ_mul_X] at h
  linarith

/-- **Lemma 2, Step 3**: a factor `e(z)` with `|e_j| ≤ δ 2^{-j}` changes positive slowly varying coefficients little. -/
theorem perturb {V e : PowerSeries ℝ} {r δ : ℝ} (hr : 3 / 4 ≤ r) (hδ : 0 ≤ δ) (hV : NN V)
    (hs : ∀ k, r * coeff k V ≤ coeff (k + 1) V) (he : ∀ j, 1 ≤ j → |coeff j e| ≤ δ * (1 / 2) ^ j) (k : ℕ) :
    |coeff k (e * V) - coeff 0 e * coeff k V| ≤ 2 * δ * coeff k V := by
  have hr0 : 0 < r := by linarith
  have it : ∀ j k, coeff k V * r ^ j ≤ coeff (k + j) V := by
    intro j
    induction j with
    | zero => intro k; simp
    | succ j ih =>
      intro k
      calc coeff k V * r ^ (j + 1) = r * (coeff k V * r ^ j) := by ring
        _ ≤ r * coeff (k + j) V := by gcongr; exact ih k
        _ ≤ _ := hs (k + j)
  have it2 : ∀ j, j ≤ k → coeff (k - j) V ≤ (4 / 3) ^ j * coeff k V := by
    intro j hj
    have h := it j (k - j)
    rw [Nat.sub_add_cancel hj] at h
    have h2 : (3 / 4 : ℝ) ^ j ≤ r ^ j := pow_le_pow_left₀ (by norm_num) hr j
    have h3 : coeff (k - j) V * (3 / 4) ^ j ≤ coeff k V := (mul_le_mul_of_nonneg_left h2 (hV _)).trans h
    calc coeff (k - j) V = (4 / 3) ^ j * (coeff (k - j) V * (3 / 4) ^ j) := by
          rw [mul_left_comm, ← mul_pow]; norm_num
      _ ≤ _ := by gcongr
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ']
  simp only [Nat.sub_zero, add_sub_cancel_right]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hb : ∀ j ∈ range k, |coeff (j + 1) e * coeff (k - (j + 1)) V| ≤ δ * coeff k V * (2 / 3) * (2 / 3) ^ j := by
    intro j hj
    have hj' : j + 1 ≤ k := mem_range.1 hj
    rw [abs_mul, abs_of_nonneg (hV _)]
    calc |coeff (j + 1) e| * coeff (k - (j + 1)) V
        ≤ δ * (1 / 2) ^ (j + 1) * ((4 / 3) ^ (j + 1) * coeff k V) :=
          mul_le_mul (he _ (by omega)) (it2 _ hj') (hV _) (by positivity)
      _ = δ * coeff k V * ((1 / 2 * (4 / 3)) ^ (j + 1)) := by rw [mul_pow]; ring
      _ = _ := by norm_num [pow_succ]; ring
  refine (sum_le_sum hb).trans ?_
  rw [← mul_sum]
  have hg : ∑ j ∈ range k, (2 / 3 : ℝ) ^ j ≤ 3 := by
    have h0 : (0 : ℝ) ≤ (2 / 3) ^ k := by positivity
    rw [geom_sum_eq (by norm_num), show (2 / 3 : ℝ) - 1 = -(1 / 3) by norm_num, div_le_iff_of_neg (by norm_num)]
    linarith
  have := mul_le_mul_of_nonneg_left hg (by have := hV k; positivity : 0 ≤ δ * coeff k V * (2 / 3))
  linarith

end QGRf

#print axioms QGRf.binom_partial
#print axioms QGRf.block_pos
#print axioms QGRf.perturb
