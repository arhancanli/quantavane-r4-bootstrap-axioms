import QGRfUDisc
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.Liouville

/-! # Taylor coefficients of a function on the slit disc (PROOF.md, after (6.1)) -/

open Metric Set Filter Topology

namespace QGRf

/-- the disc of radius `1+d` without the slit `[1, 1+d)` -/
def Ud (d : ℝ) : Set ℂ := {z | ‖z‖ < 1 + d ∧ z - 1 ∈ CutPlane}

lemma cut_slit (z : ℂ) : z ∈ CutPlane ↔ -z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff, Complex.neg_re, Complex.neg_im]
  show ¬(0 ≤ z.re ∧ z.im = 0) ↔ _
  rw [not_and_or, not_le, neg_ne_zero]; constructor <;> rintro (h | h)
  · left; linarith
  · right; exact h
  · left; linarith
  · right; exact h

lemma Ud_open (d : ℝ) : IsOpen (Ud d) := by
  have h : Ud d = {z | ‖z‖ < 1 + d} ∩ (fun z => -(z - 1)) ⁻¹' Complex.slitPlane := by
    ext z; exact and_congr Iff.rfl (cut_slit _)
  rw [h]
  exact (isOpen_lt continuous_norm continuous_const).inter (Complex.isOpen_slitPlane.preimage (by fun_prop))

lemma ball_Ud {d : ℝ} (hd : 0 < d) {z : ℂ} (hz : ‖z‖ < 1) : z ∈ Ud d := by
  refine ⟨by linarith, fun h => ?_⟩
  have h1 : 0 ≤ (z - 1).re := h.1
  rw [Complex.sub_re, Complex.one_re] at h1
  linarith [Complex.re_le_norm z]

lemma near_Ud {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1 / 4) {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w - z‖ ≤ d / 3 * ‖1 - z‖) : w ∈ Ud d := by
  have h2 : ‖1 - z‖ < 2 := by
    calc _ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_sub_le _ _
      _ < _ := by rw [norm_one]; linarith
  have zr : z.re < 1 := (Complex.re_le_norm z).trans_lt hz
  have h0 : 0 < ‖1 - z‖ := norm_pos_iff.2 fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  refine ⟨?_, fun h => ?_⟩
  · calc ‖w‖ = ‖(w - z) + z‖ := by rw [sub_add_cancel]
      _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
      _ < _ := by nlinarith
  · have h1 : 0 ≤ (w - 1).re := h.1
    have h3 : (w - 1).im = 0 := h.2
    rw [Complex.sub_re, Complex.one_re] at h1
    rw [Complex.sub_im, Complex.one_im, sub_zero] at h3
    have : ‖1 - z‖ ^ 2 ≤ ‖w - z‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, h3]
      nlinarith
    have := le_of_sq_le_sq this (norm_nonneg _)
    nlinarith

lemma cauchy_unit {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1)) {B : ℝ} (hB : ∀ z ∈ ball (0 : ℂ) 1, ‖h z‖ ≤ B) (j : ℕ) :
    ‖iteratedDeriv j h 0‖ ≤ j.factorial * B := by
  have t : Tendsto (fun R : ℝ => (j.factorial : ℝ) * B / R ^ j) (𝓝[<] 1) (𝓝 ((j.factorial : ℝ) * B / 1 ^ j)) :=
    ((continuousAt_const.div (continuousAt_id.pow j) (by simp)).tendsto).mono_left nhdsWithin_le_nhds
  have := ge_of_tendsto t (by
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with R hR
    refine Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hR.1
      (hh.diffContOnCl_ball (closedBall_subset_ball hR.2)) fun z hz => hB z ?_
    rw [mem_sphere_zero_iff_norm] at hz; rw [mem_ball_zero_iff, hz]; exact hR.2)
  simpa using this

theorem coeff3 {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1 / 4) : ∃ C : ℝ, 0 < C ∧ ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (Ud d) →
    ∀ A : ℝ, 0 ≤ A → (∀ z ∈ Ud d, ‖f z‖ ≤ A * ‖1 - z‖ ^ 3) →
    ∃ c : ℕ → ℂ, (∀ k, ‖c k‖ ≤ C * A / ((k : ℝ) + 1) ^ 3) ∧ ∀ z : ℂ, ‖z‖ < 1 → HasSum (fun k => c k * z ^ k) (f z) := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = (1 + d / 3) / (d / 3) := ⟨_, rfl⟩
  have ρ0 : 0 < ρ := by rw [hρ]; positivity
  refine ⟨66 * ρ ^ 3 + 216, by positivity, fun f hf A hA hb => ?_⟩
  have hU : ball (0 : ℂ) 1 ⊆ Ud d := fun z hz => ball_Ud hd (mem_ball_zero_iff.1 hz)
  have hf1 := hf.mono hU
  have n2 : ∀ z ∈ ball (0 : ℂ) 1, ‖1 - z‖ ≤ 2 := fun z hz => by
    calc _ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_sub_le _ _
      _ ≤ _ := by rw [norm_one]; linarith [mem_ball_zero_iff.1 hz]
  have b0 : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ 8 * A := fun z hz => by
    have := pow_le_pow_left₀ (norm_nonneg _) (n2 z hz) 3
    calc _ ≤ A * ‖1 - z‖ ^ 3 := hb z (hU hz)
      _ ≤ A * 2 ^ 3 := by gcongr
      _ = _ := by ring
  have b3 : ∀ z ∈ ball (0 : ℂ) 1, ‖iteratedDeriv 3 f z‖ ≤ 6 * A * ρ ^ 3 := fun z hz => by
    have hz1 := mem_ball_zero_iff.1 hz
    have h0 : 0 < ‖1 - z‖ := norm_pos_iff.2 fun h => by
      have := congrArg Complex.re h; simp at this
      linarith [Complex.re_le_norm z]
    have := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (f := f) (c := z) (R := d / 3 * ‖1 - z‖)
      (C := A * ((1 + d / 3) * ‖1 - z‖) ^ 3) 3 (by positivity)
      (hf.diffContOnCl_ball fun w hw => near_Ud hd hd1 hz1 (by rw [← dist_eq_norm]; exact hw)) (fun w hw => by
        have hw' : ‖w - z‖ = d / 3 * ‖1 - z‖ := by rw [← dist_eq_norm]; exact hw
        have h1 : ‖1 - w‖ ≤ (1 + d / 3) * ‖1 - z‖ := by
          calc ‖1 - w‖ = ‖(1 - z) - (w - z)‖ := by congr 1; ring
            _ ≤ ‖1 - z‖ + ‖w - z‖ := norm_sub_le _ _
            _ = _ := by rw [hw']; ring
        exact (hb w (near_Ud hd hd1 hz1 hw'.le)).trans (by gcongr))
    refine this.trans (le_of_eq ?_)
    rw [hρ, show ((Nat.factorial 3 : ℕ) : ℝ) = 6 by norm_num [Nat.factorial]]; field_simp
  have hg : DifferentiableOn ℂ (iteratedDeriv 3 f) (ball 0 1) := fun z hz => by
    have a := hf.analyticAt ((Ud_open d).mem_nhds (hU hz))
    rw [iteratedDeriv_eq_iterate]
    exact (a.iterated_deriv 3).differentiableAt.differentiableWithinAt
  refine ⟨fun k => ((k.factorial : ℂ))⁻¹ * iteratedDeriv k f 0, fun k => ?_, fun z hz => ?_⟩
  · have fk : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    by_cases hk : k < 3
    · have h1 := cauchy_unit hf1 b0 k
      have h2 : ((k : ℝ) + 1) ^ 3 ≤ 27 := by
        have : (k : ℝ) ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.1 hk
        calc _ ≤ (3 : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
          _ = _ := by norm_num
      rw [inv_mul_le_iff₀ fk]
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ fk.le)
      rw [le_div_iff₀ (by positivity)]
      have : 0 ≤ ρ ^ 3 := by positivity
      calc 8 * A * ((k : ℝ) + 1) ^ 3 ≤ 8 * A * 27 := by gcongr
        _ ≤ _ := by nlinarith [mul_nonneg this hA]
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
      have h1 := cauchy_unit hg b3 j
      have e : iteratedDeriv j (iteratedDeriv 3 f) = iteratedDeriv (j + 3) f := by
        rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, Function.iterate_add_apply]
      rw [e] at h1
      have fj : (0 : ℝ) < j.factorial := by exact_mod_cast j.factorial_pos
      have j0 : (0 : ℝ) ≤ j := j.cast_nonneg
      have ff : (((j + 3).factorial : ℕ) : ℝ) = ((j : ℝ) + 3) * ((j : ℝ) + 2) * ((j : ℝ) + 1) * j.factorial := by
        rw [Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
      rw [inv_mul_le_iff₀ fk]
      refine h1.trans ?_
      rw [ff]
      have h11 : ((j : ℝ) + 4) ^ 3 ≤ 11 * (((j : ℝ) + 3) * ((j : ℝ) + 2) * ((j : ℝ) + 1)) := by nlinarith [mul_nonneg j0 j0, mul_nonneg (mul_nonneg j0 j0) j0]
      have h12 : 1 ≤ 11 * (((j : ℝ) + 3) * ((j : ℝ) + 2) * ((j : ℝ) + 1)) / (((j + 3 : ℕ) : ℝ) + 1) ^ 3 := by
        rw [le_div_iff₀ (by positivity), one_mul]; push_cast
        calc _ = ((j : ℝ) + 4) ^ 3 := by ring
          _ ≤ _ := h11
      have pA : 0 ≤ A * ρ ^ 3 := by positivity
      calc (j.factorial : ℝ) * (6 * A * ρ ^ 3) ≤ (j.factorial : ℝ) * (6 * A * ρ ^ 3) *
            (11 * (((j : ℝ) + 3) * ((j : ℝ) + 2) * ((j : ℝ) + 1)) / (((j + 3 : ℕ) : ℝ) + 1) ^ 3) :=
            le_mul_of_one_le_right (by positivity) h12
        _ = ((j : ℝ) + 3) * ((j : ℝ) + 2) * ((j : ℝ) + 1) * j.factorial * (66 * ρ ^ 3 * A / (((j + 3 : ℕ) : ℝ) + 1) ^ 3) := by ring
        _ ≤ _ := by gcongr; linarith
  · have h := Complex.hasSum_taylorSeries_on_ball (f := f) (c := 0) (r := 1) hf1 (z := z) (mem_ball_zero_iff.2 hz)
    have e : (fun k => ((k.factorial : ℂ))⁻¹ * iteratedDeriv k f 0 * z ^ k) =
        fun n : ℕ => ((n.factorial : ℂ))⁻¹ • (z - 0) ^ n • iteratedDeriv n f 0 := by
      funext k; rw [sub_zero, smul_eq_mul, smul_eq_mul]; ring
    rw [e]; exact h

end QGRf

#print axioms QGRf.coeff3
