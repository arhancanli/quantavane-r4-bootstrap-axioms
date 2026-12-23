import QGRfUUp
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Uniform bounds for the coefficients of one block (PROOF.md, Lemma 2 and the bounds on `τ_k`) -/

open Finset PowerSeries MeasureTheory Filter Topology

namespace QGRf

lemma geo5 (r : ℝ) (k : ℕ) : coeff k (geo r ^ 5) = ((k : ℝ) + 1) * (k + 2) * (k + 3) * (k + 4) / 24 * r ^ k := by
  have h : geo r = rescale r (PowerSeries.mk 1) := by ext n; simp [geo, coeff_rescale]
  have h2 := mk_one_pow_eq_mk_choose_add (S := ℝ) (d := 4)
  rw [h, ← map_pow, coeff_rescale, h2, coeff_mk]
  have h3 := Nat.descFactorial_eq_factorial_mul_choose (4 + k) 4
  have h4 : (4 + k).descFactorial 4 = (k + 1) * (k + 2) * (k + 3) * (k + 4) := by
    simp only [Nat.descFactorial]
    rw [show 4 + k - 3 = k + 1 by omega, show 4 + k - 2 = k + 2 by omega, show 4 + k - 1 = k + 3 by omega,
      show 4 + k - 0 = k + 4 by omega]; ring
  have h5 : (((k + 1) * (k + 2) * (k + 3) * (k + 4) : ℕ) : ℝ) = ((24 * (4 + k).choose 4 : ℕ) : ℝ) := by
    rw [← h4, h3]; rfl
  push_cast at h5
  rw [h5]; ring

noncomputable def tau (p : ℝ) (k : ℕ) : ℝ := ((p + 3) ^ 5)⁻¹ * coeff k (geo ((p - 1) / (p + 3)) ^ 5)

lemma tau_nonneg {p : ℝ} (hp : 13 ≤ p) (k : ℕ) : 0 ≤ tau p k := by
  have : 0 ≤ (p - 1) / (p + 3) := div_nonneg (by linarith) (by linarith)
  rw [tau, geo5]; positivity

/-- `τ_k(p) ≤ 4 K⁴/(K+p)⁵`, `K = k+1` -/
lemma tau_up {p : ℝ} (hp : 13 ≤ p) (k : ℕ) : tau p k ≤ 4 * ((k : ℝ) + 1) ^ 4 / ((k : ℝ) + 1 + p) ^ 5 := by
  have hp3 : 0 < p + 3 := by linarith
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  set y : ℝ := k / (p + 3) with hy
  have hy0 : 0 ≤ y := by positivity
  have h1 : ((p - 1) / (p + 3)) ^ k ≤ Real.exp (-(4 * y)) := by
    have : (p - 1) / (p + 3) ≤ Real.exp (-(4 / (p + 3))) := by
      have := Real.add_one_le_exp (-(4 / (p + 3)))
      have e : (p - 1) / (p + 3) = -(4 / (p + 3)) + 1 := by field_simp; ring
      rw [e]; exact this
    calc _ ≤ Real.exp (-(4 / (p + 3))) ^ k := pow_le_pow_left₀ (div_nonneg (by linarith) hp3.le) this k
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; rw [hy]; ring
  have h2 : ((k : ℝ) + 1 + p) ^ 5 ≤ 4 * (p + 3) ^ 5 * Real.exp (4 * y) := by
    have a1 : (k : ℝ) + 1 + p ≤ 5 / 4 * (p + 3) * Real.exp (4 * y / 5) := by
      have b1 := Real.add_one_le_exp (4 * y / 5)
      have b2 : (k : ℝ) = y * (p + 3) := by rw [hy]; field_simp
      have b3 := mul_le_mul_of_nonneg_left b1 (by linarith : 0 ≤ 5 / 4 * (p + 3))
      nlinarith
    calc _ ≤ (5 / 4 * (p + 3) * Real.exp (4 * y / 5)) ^ 5 := pow_le_pow_left₀ (by linarith) a1 5
      _ = (5 / 4) ^ 5 * (p + 3) ^ 5 * Real.exp (4 * y) := by
        rw [mul_pow, mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
      _ ≤ _ := by gcongr; norm_num
  have hK : 0 < ((k : ℝ) + 1 + p) ^ 5 := by positivity
  rw [tau, geo5, le_div_iff₀ hK]
  have h3 : ((k : ℝ) + 1) * (k + 2) * (k + 3) * (k + 4) / 24 ≤ ((k : ℝ) + 1) ^ 4 := by
    have : ((k : ℝ) + 2) * (k + 3) * (k + 4) ≤ 24 * ((k : ℝ) + 1) ^ 3 := by nlinarith [mul_nonneg hk hk, mul_nonneg (mul_nonneg hk hk) hk]
    nlinarith [mul_le_mul_of_nonneg_left this (by linarith : (0 : ℝ) ≤ k + 1)]
  have h4 : ((p - 1) / (p + 3)) ^ k * ((k : ℝ) + 1 + p) ^ 5 ≤ 4 * (p + 3) ^ 5 := by
    calc _ ≤ Real.exp (-(4 * y)) * (4 * (p + 3) ^ 5 * Real.exp (4 * y)) :=
          mul_le_mul h1 h2 hK.le (Real.exp_pos _).le
      _ = 4 * (p + 3) ^ 5 * (Real.exp (-(4 * y)) * Real.exp (4 * y)) := by ring
      _ = _ := by rw [← Real.exp_add]; simp
  have r0 : 0 ≤ ((p - 1) / (p + 3)) ^ k := pow_nonneg (div_nonneg (by linarith) hp3.le) k
  calc _ = ((p + 3) ^ 5)⁻¹ * (((k : ℝ) + 1) * (k + 2) * (k + 3) * (k + 4) / 24) *
        (((p - 1) / (p + 3)) ^ k * ((k : ℝ) + 1 + p) ^ 5) := by ring
    _ ≤ ((p + 3) ^ 5)⁻¹ * ((k : ℝ) + 1) ^ 4 * (4 * (p + 3) ^ 5) := by gcongr
    _ = _ := by field_simp

/-- lower bound for `p ≥ k+1` -/
lemma tau_low {p : ℝ} (hp : 13 ≤ p) {k : ℕ} (hk : (k : ℝ) + 1 ≤ p) :
    ((k : ℝ) + 1) ^ 4 / (768 * Real.exp 4 * p ^ 5) ≤ tau p k := by
  have hp0 : 0 < p := by linarith
  have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
  have h1 : Real.exp (-4) ≤ ((p - 1) / (p + 3)) ^ k := by
    have a : (p + 3) / (p - 1) ≤ Real.exp (4 / (p - 1)) := by
      have := Real.add_one_le_exp (4 / (p - 1))
      have hp1 : p - 1 ≠ 0 := by linarith
      have e : (p + 3) / (p - 1) = 4 / (p - 1) + 1 := by field_simp; ring
      rw [e]; exact this
    have b : ((p + 3) / (p - 1)) ^ k ≤ Real.exp 4 := by
      calc _ ≤ Real.exp (4 / (p - 1)) ^ k := pow_le_pow_left₀ (div_nonneg (by linarith) (by linarith)) a k
        _ = Real.exp (k * (4 / (p - 1))) := by rw [← Real.exp_nat_mul]
        _ ≤ _ := by
          apply Real.exp_le_exp.2
          rw [← mul_div_assoc, div_le_iff₀ (by linarith)]; linarith
    rw [Real.exp_neg, show (p - 1) / (p + 3) = ((p + 3) / (p - 1))⁻¹ by rw [inv_div], inv_pow]
    exact inv_anti₀ (pow_pos (div_pos (by linarith) (by linarith)) k) b
  have h2 : (p + 3) ^ 5 ≤ 32 * p ^ 5 := by
    calc _ ≤ (2 * p) ^ 5 := pow_le_pow_left₀ (by linarith) (by linarith) 5
      _ = _ := by ring
  have h3 : ((k : ℝ) + 1) ^ 4 / 24 ≤ ((k : ℝ) + 1) * (k + 2) * (k + 3) * (k + 4) / 24 := by
    have : ((k : ℝ) + 1) ^ 3 ≤ ((k : ℝ) + 2) * (k + 3) * (k + 4) := by nlinarith [mul_nonneg hk0 hk0]
    nlinarith [mul_le_mul_of_nonneg_left this (by linarith : (0 : ℝ) ≤ k + 1)]
  have h4 : (32 * p ^ 5)⁻¹ ≤ ((p + 3) ^ 5)⁻¹ := inv_anti₀ (by positivity) h2
  rw [tau, geo5]
  calc _ = (32 * p ^ 5)⁻¹ * (((k : ℝ) + 1) ^ 4 / 24 * Real.exp (-4)) := by
        rw [Real.exp_neg]; field_simp; ring
    _ ≤ _ := by gcongr

lemma front_eq (θ : ℝ) : (1 / 4 : ℝ) ^ θ * 3 ^ (4 + θ) = 81 * (3 / 4 : ℝ) ^ θ := by
  rw [Real.rpow_add (by norm_num), show (3 / 4 : ℝ) = 1 / 4 * 3 by norm_num, Real.mul_rpow (by norm_num) (by norm_num),
    show (3 : ℝ) ^ (4 : ℝ) = 81 by rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num]
  ring

lemma ps_pos {p κ : ℝ} (hp : 13 ≤ p) (hκ : -128 ≤ κ) (k : ℕ) : 0 ≤ Ps p κ k := by
  refine le_trans ?_ (psi_pos hp hκ k)
  have := tau_nonneg hp k
  rw [tau] at this
  calc (0 : ℝ) ≤ 1 / 2 * ((1 / 4 : ℝ) ^ (κ / 32) * 3 ^ (4 + κ / 32)) *
      (((p + 3) ^ 5)⁻¹ * coeff k (geo ((p - 1) / (p + 3)) ^ 5)) := by positivity
    _ = _ := by ring

lemma ps_30 {p κ : ℝ} (hp : 13 ≤ p) (h0 : 0 ≤ κ) (h1 : κ ≤ 1) (k : ℕ) : 30 * tau p k ≤ Ps p κ k := by
  refine le_trans ?_ (psi_pos hp (by linarith) k)
  have ht := tau_nonneg hp k
  have h : (3 / 4 : ℝ) ≤ (3 / 4 : ℝ) ^ (κ / 32) := by
    calc (3 / 4 : ℝ) = (3 / 4 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
  calc 30 * tau p k ≤ 1 / 2 * (81 * (3 / 4 : ℝ) ^ (κ / 32)) * tau p k := by gcongr; nlinarith
    _ = _ := by rw [← front_eq, tau]; ring

lemma ps_up {p : ℝ} (hp : 13 ≤ p) (κ : ℝ) (k : ℕ) : |Ps p κ k| ≤ 1701 * Real.exp |κ / 32| * tau p k := psi_upper hp κ k

/-- `(4/5)^k` against powers -/
lemma pow_dec (m : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, (4 / 5 : ℝ) ^ k * ((k : ℝ) + 1) ^ m ≤ C := by
  have h := (tendsto_pow_const_mul_const_pow_of_abs_lt_one m (r := (4 / 5 : ℝ)) (by rw [abs_of_pos] <;> norm_num)).bddAbove_range
  obtain ⟨C, hC⟩ := h
  refine ⟨5 / 4 * |C| + 1, by positivity, fun k => ?_⟩
  have h1 := hC ⟨k + 1, rfl⟩
  simp only at h1
  push_cast at h1
  rw [pow_succ (4 / 5 : ℝ) k] at h1
  nlinarith [le_abs_self C]

/-- one bound for all `p > 0` -/
theorem ps_all : ∃ C : ℝ, 0 < C ∧ ∀ p : ℝ, 0 < p → ∀ (κ : ℝ) (k : ℕ),
    |Ps p κ k| ≤ C * Real.exp |κ / 32| * (((k : ℝ) + 1) ^ 4 / ((k : ℝ) + 1 + p) ^ 5) := by
  obtain ⟨C, hC, h⟩ := pow_dec 1
  refine ⟨1701 * 4 + 10 ^ 7 * 14 ^ 5 * C, by positivity, fun p hp κ k => ?_⟩
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  have hE := Real.exp_pos |κ / 32|
  set Q := ((k : ℝ) + 1) ^ 4 / ((k : ℝ) + 1 + p) ^ 5 with hQ
  have hQ0 : 0 < Q := by positivity
  rcases le_total 13 p with h13 | h13
  · calc _ ≤ 1701 * Real.exp |κ / 32| * tau p k := ps_up h13 κ k
      _ ≤ 1701 * Real.exp |κ / 32| * (4 * Q) := by
        have := tau_up h13 k; rw [mul_div_assoc] at this; gcongr
      _ = 1701 * 4 * Real.exp |κ / 32| * Q := by ring
      _ ≤ _ := by gcongr; linarith [show (0 : ℝ) < 10 ^ 7 * 14 ^ 5 * C by positivity]
  · have h1 : (4 / 5 : ℝ) ^ k ≤ 14 ^ 5 * C * Q := by
      have a : ((k : ℝ) + 1 + p) ^ 5 ≤ 14 ^ 5 * ((k : ℝ) + 1) ^ 5 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (by linarith) 5
      have b : (14 ^ 5 * ((k : ℝ) + 1))⁻¹ ≤ Q := by
        rw [hQ, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        calc _ ≤ 14 ^ 5 * ((k : ℝ) + 1) ^ 5 := by linarith
          _ = _ := by ring
      have c := h k; rw [pow_one] at c
      calc (4 / 5 : ℝ) ^ k ≤ C / (k + 1) := by rw [le_div_iff₀ (by linarith)]; exact c
        _ = 14 ^ 5 * C * (14 ^ 5 * ((k : ℝ) + 1))⁻¹ := by field_simp
        _ ≤ _ := by gcongr
    calc _ ≤ 10 ^ 7 * Real.exp |κ / 32| * (4 / 5) ^ k := psi_low hp h13 κ k
      _ ≤ 10 ^ 7 * Real.exp |κ / 32| * (14 ^ 5 * C * Q) := by gcongr
      _ = 10 ^ 7 * 14 ^ 5 * C * Real.exp |κ / 32| * Q := by ring
      _ ≤ _ := by gcongr; linarith

lemma cc_meas : ∀ j : ℕ, Measurable fun a : ℝ => cc a j
  | 0 => measurable_const
  | j + 1 => (cc_meas j).mul (by fun_prop)

lemma coeff_meas {F H : ℝ × ℝ → PowerSeries ℝ} (hF : ∀ j, Measurable fun q => coeff j (F q))
    (hH : ∀ j, Measurable fun q => coeff j (H q)) (k : ℕ) : Measurable fun q => coeff k (F q * H q) := by
  simp only [coeff_mul]
  exact Finset.measurable_fun_sum _ fun i _ => (hF _).mul (hH _)

lemma ps_meas (k : ℕ) : Measurable fun q : ℝ × ℝ => Ps q.1 q.2 k := by
  have m1 : ∀ j, Measurable fun q : ℝ × ℝ => coeff j (bser (4 + q.2 / 32)) := fun j => by
    simp only [bser, coeff_mk]
    exact ((cc_meas j).comp (by fun_prop : Measurable fun q : ℝ × ℝ => 4 + q.2 / 32)).mul_const _
  have m2 : ∀ j, Measurable fun q : ℝ × ℝ => coeff j (geo ((q.1 - 1) / (q.1 + 3)) ^ 5) := fun j => by
    simp only [geo5]; fun_prop
  have m3 := coeff_meas (F := fun _ => eser) (fun j => measurable_const) (coeff_meas m1 m2) k
  have m4 : Measurable fun q : ℝ × ℝ => (1 / 4 : ℝ) ^ (q.2 / 32) * 3 ^ (4 + q.2 / 32) * ((q.1 + 3) ^ 5)⁻¹ := by
    fun_prop
  exact m4.mul m3

end QGRf

#print axioms QGRf.tau_low
#print axioms QGRf.ps_30
#print axioms QGRf.ps_all
#print axioms QGRf.ps_meas
