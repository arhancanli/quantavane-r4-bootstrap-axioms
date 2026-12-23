import QGRfUCoef
import QGRfUEser
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! # The Taylor series of one block with its Gaussian factor (PROOF.md, Lemma 2 (a)), `v = 16` -/

open Finset PowerSeries

namespace QGRf

/-- the power series `f` converges absolutely at `z` with value `y` -/
def Ev (f : PowerSeries ℝ) (z y : ℝ) : Prop :=
  Summable (fun k => ‖coeff k f * z ^ k‖) ∧ HasSum (fun k => coeff k f * z ^ k) y

lemma Ev.mul {f g : PowerSeries ℝ} {z a b : ℝ} (hf : Ev f z a) (hg : Ev g z b) : Ev (f * g) z (a * b) := by
  have e : ∀ k, coeff k (f * g) * z ^ k = ∑ p ∈ antidiagonal k, coeff p.1 f * z ^ p.1 * (coeff p.2 g * z ^ p.2) := by
    intro k
    rw [coeff_mul, sum_mul]
    refine sum_congr rfl fun p hp => ?_
    rw [← mem_antidiagonal.1 hp, pow_add]; ring
  have h1 := summable_norm_sum_mul_antidiagonal_of_summable_norm hf.1 hg.1
  have h2 := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf.1 hg.1
  simp only [← e] at h1 h2
  refine ⟨h1, ?_⟩
  rw [hf.2.tsum_eq, hg.2.tsum_eq] at h2
  rw [h2]; exact h1.of_norm.hasSum

lemma Ev.pow {f : PowerSeries ℝ} {z a : ℝ} (hf : Ev f z a) : ∀ n : ℕ, Ev (f ^ (n + 1)) z (a ^ (n + 1))
  | 0 => by simpa using hf
  | n + 1 => by rw [pow_succ f, pow_succ a]; exact (hf.pow n).mul hf

lemma ev_geo {r z : ℝ} (h : |r * z| < 1) : Ev (geo r) z (1 - r * z)⁻¹ := by
  have e : ∀ k, coeff k (geo r) * z ^ k = (r * z) ^ k := fun k => by simp [geo, mul_pow]
  unfold Ev
  simp only [e]
  exact ⟨summable_norm_geometric_of_norm_lt_one h, hasSum_geometric_of_norm_lt_one h⟩

lemma cc_eq (a : ℝ) (j : ℕ) : cc a j = Ring.choose a j := by
  rw [Ring.choose_eq_smul]
  induction j with
  | zero => simp [cc]
  | succ j ih =>
    rw [cc, ih, descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub, Polynomial.smeval_X,
      Polynomial.smeval_natCast, Nat.factorial_succ]
    have h1 : ((j : ℝ) + 1) ≠ 0 := by positivity
    have h2 : (j.factorial : ℝ) ≠ 0 := by positivity
    simp only [smul_eq_mul, pow_zero, pow_one, nsmul_eq_mul, mul_one]
    push_cast; field_simp

lemma cc_hasSum (a : ℝ) {w : ℝ} (hw : |w| < 1) :
    Summable (fun j => ‖cc a j * w ^ j‖) ∧ HasSum (fun j => cc a j * w ^ j) ((1 + w) ^ a) := by
  have hb := Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := a)
  have hm : w ∈ Metric.eball (0 : ℝ) 1 := by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal, mem_ball_zero_iff, Real.norm_eq_abs]; exact hw
  have e2 : ∀ j, (binomialSeries ℝ a j fun _ => w) = cc a j * w ^ j := fun j => by
    rw [binomialSeries_apply, cc_eq]; simp
  have hs := hb.hasSum hm
  have hn := (binomialSeries ℝ a).summable_norm_apply (x := w) (Metric.eball_subset_eball hb.r_le hm)
  simp only [e2, zero_add] at hs hn
  exact ⟨hn, hs⟩

lemma ev_bser (a : ℝ) {z : ℝ} (hz : |z| < 1) : Ev (bser a) z ((1 + z / 3) ^ a) := by
  have e : ∀ j, coeff j (bser a) * z ^ j = cc a j * (z / 3) ^ j := fun j => by
    simp only [bser, coeff_mk]; rw [div_pow, div_pow, one_pow]; ring
  unfold Ev
  simp only [e]
  exact cc_hasSum a (by rw [abs_div]; norm_num; linarith)

noncomputable def ec : ℕ → ℝ := eser_exists.choose
/-- the Taylor series of `exp(-ℓ²/32)` -/
noncomputable def eser : PowerSeries ℝ := 1 + PowerSeries.mk ec

lemma eser_coeff : |coeff 0 eser - 1| ≤ 1 / 7 ∧ ∀ j, 1 ≤ j → |coeff j eser| ≤ 1 / 7 * (1 / 2) ^ j := by
  have h : ∀ j, |ec j| ≤ 1 / 7 * (1 / 2) ^ j := eser_exists.choose_spec.1
  refine ⟨by simpa [eser] using h 0, fun j hj => ?_⟩
  have : coeff j eser = ec j := by simp [eser, coeff_one, show j ≠ 0 by omega]
  rw [this]; exact h j

lemma ev_eser {z : ℝ} (hz : |z| < 1) : Ev eser z (Real.exp (-(Real.log ((3 + z) / 4) / 2) ^ 2 / 32)) := by
  have h1 : ∀ j, |ec j| ≤ 1 / 7 * (1 / 2) ^ j := eser_exists.choose_spec.1
  have h2 : ∀ x : ℝ, |x| < 1 → HasSum (fun j => ec j * x ^ j)
      (Real.exp (-(Real.log ((3 + x) / 4) / 2) ^ 2 / 32) - 1) := eser_exists.choose_spec.2
  have a : Ev (PowerSeries.mk ec) z (Real.exp (-(Real.log ((3 + z) / 4) / 2) ^ 2 / 32) - 1) := by
    refine ⟨?_, by simpa only [coeff_mk] using h2 z hz⟩
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (1 / 7))
    rw [coeff_mk, Real.norm_eq_abs, abs_mul, abs_pow]
    exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg z) hz.le)).trans (h1 k)
  have o : ∀ k, coeff k (1 : PowerSeries ℝ) * z ^ k = if k = 0 then 1 else 0 := fun k => by
    rw [coeff_one]; split_ifs with h <;> simp [h]
  have b : Ev 1 z 1 := by
    unfold Ev; simp only [o]
    refine ⟨summable_of_ne_finset_zero (s := {0}) fun k hk => ?_, hasSum_ite_eq 0 1⟩
    rw [if_neg (by simpa using hk), norm_zero]
  have c : ∀ k, coeff k eser * z ^ k = coeff k 1 * z ^ k + coeff k (PowerSeries.mk ec) * z ^ k := fun k => by
    rw [eser, map_add, add_mul]
  unfold Ev; simp only [c]
  refine ⟨Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => norm_add_le _ _) (b.1.add a.1), ?_⟩
  have := b.2.add a.2
  rwa [add_sub_cancel] at this

/-- `[z^k]` of `Ψ_{p,κ}`, an explicit function of `(p, κ)`; `θ = κ/32` -/
noncomputable def Ps (p κ : ℝ) (k : ℕ) : ℝ :=
  (1 / 4 : ℝ) ^ (κ / 32) * 3 ^ (4 + κ / 32) * ((p + 3) ^ 5)⁻¹ *
    coeff k (eser * (bser (4 + κ / 32) * geo ((p - 1) / (p + 3)) ^ 5))

/-- `Ψ_{p,κ}(z) = (3+z)⁴ ((3+p)-(p-1)z)⁻⁵ ((3+z)/4)^{κ/32} exp(-ℓ(z)²/32)` is the sum of its series -/
theorem psi_hasSum {p : ℝ} (hp : 0 < p) (κ : ℝ) {z : ℝ} (hz : |z| < 1) :
    HasSum (fun k => Ps p κ k * z ^ k) ((3 + z) ^ 4 * (((3 + p) - (p - 1) * z) ^ 5)⁻¹ * ((3 + z) / 4) ^ (κ / 32) *
      Real.exp (-(Real.log ((3 + z) / 4) / 2) ^ 2 / 32)) := by
  have hz' := abs_lt.1 hz
  have h3 : 0 < p + 3 := by linarith
  have hr : |(p - 1) / (p + 3) * z| < 1 := by
    rw [abs_mul]
    have h1 : |(p - 1) / (p + 3)| < 1 := by rw [abs_div, abs_of_pos h3, div_lt_one h3, abs_lt]; constructor <;> linarith
    nlinarith [abs_nonneg ((p - 1) / (p + 3)), abs_nonneg z]
  have h := ((ev_eser hz).mul ((ev_bser (4 + κ / 32) hz).mul ((ev_geo hr).pow 4))).2.mul_left
    ((1 / 4 : ℝ) ^ (κ / 32) * 3 ^ (4 + κ / 32) * ((p + 3) ^ 5)⁻¹)
  simp only [Nat.reduceAdd] at h
  have q : 0 < 3 + z := by linarith
  have e1 : (3 : ℝ) ^ (4 + κ / 32) * (1 + z / 3) ^ (4 + κ / 32) = (3 + z) ^ 4 * (3 + z) ^ (κ / 32) := by
    rw [← Real.mul_rpow (by norm_num) (by linarith), show (3 : ℝ) * (1 + z / 3) = 3 + z by ring, Real.rpow_add q]
    norm_num
  have e2 : ((3 + z) / 4) ^ (κ / 32) = (1 / 4 : ℝ) ^ (κ / 32) * (3 + z) ^ (κ / 32) := by
    rw [← Real.mul_rpow (by norm_num) q.le]; congr 1; ring
  have e3 : ((3 + p) - (p - 1) * z) = (p + 3) * (1 - (p - 1) / (p + 3) * z) := by field_simp; ring
  refine HasSum.congr_fun (Eq.subst (motive := fun y => HasSum _ y) ?_ h) fun k => by unfold Ps; ring
  rw [e2, e3, mul_pow, mul_inv, inv_pow]
  linear_combination (1 / 4 : ℝ) ^ (κ / 32) * ((p + 3) ^ 5)⁻¹ * ((1 - (p - 1) / (p + 3) * z) ^ 5)⁻¹ *
    Real.exp (-(Real.log ((3 + z) / 4) / 2) ^ 2 / 32) * e1

/-- **Lemma 2 (a)**: for `p ≥ 13`, `κ ≥ -8v = -128` every coefficient is positive, at least half of an explicit one. -/
theorem psi_pos {p κ : ℝ} (hp : 13 ≤ p) (hκ : -128 ≤ κ) (k : ℕ) :
    1 / 2 * ((1 / 4 : ℝ) ^ (κ / 32) * 3 ^ (4 + κ / 32) * ((p + 3) ^ 5)⁻¹) * coeff k (geo ((p - 1) / (p + 3)) ^ 5)
      ≤ Ps p κ k := by
  have h3 : 0 < p + 3 := by linarith
  have hr : 3 / 4 ≤ (p - 1) / (p + 3) := by rw [le_div_iff₀ h3]; linarith
  obtain ⟨b1, b2, b3⟩ := block_pos (a := 4 + κ / 32) (by linarith) (by linarith : 1 / 3 ≤ (p - 1) / (p + 3))
  have h := abs_le.1 (perturb hr (by norm_num) b2 b3 eser_coeff.2 k)
  have h0 := abs_le.1 eser_coeff.1
  have hV := b2 k
  unfold Ps
  set A := (1 / 4 : ℝ) ^ (κ / 32) * 3 ^ (4 + κ / 32) * ((p + 3) ^ 5)⁻¹
  have hA : 0 < A := by positivity
  have key : 1 / 2 * coeff k (geo ((p - 1) / (p + 3)) ^ 5) ≤
      coeff k (eser * (bser (4 + κ / 32) * geo ((p - 1) / (p + 3)) ^ 5)) := by
    nlinarith [h.1, b1 k, mul_le_mul_of_nonneg_right h0.1 hV]
  nlinarith [mul_le_mul_of_nonneg_left key hA.le]

end QGRf

#print axioms QGRf.psi_hasSum
#print axioms QGRf.psi_pos
