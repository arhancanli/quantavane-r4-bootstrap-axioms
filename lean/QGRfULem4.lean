import QGRfUSum
import Mathlib.Analysis.PSeries

/-! # Lemma 4 of PROOF.md, complete: unitarity data at `n = ∞`, uniform in energy and spin -/

open MeasureTheory Filter Topology Set

set_option maxHeartbeats 1000000

namespace QGRf

variable {N b s : ℝ}

lemma amgm {x a c : ℝ} (hx : 0 ≤ x) (ha : 0 < a) (hc : 0 ≤ c) (h : ∀ t : ℝ, 0 < t → x ≤ 1 / 2 * (t * a + t⁻¹ * c)) :
    x ^ 2 ≤ a * c := by
  rcases hx.eq_or_lt with h0 | h0
  · rw [← h0]; have := mul_nonneg ha.le hc; simpa using this
  · have := h (x / a) (by positivity)
    rw [div_mul_cancel₀ _ ha.ne', inv_div] at this
    have h2 : x ≤ a / x * c := by linarith
    have h3 := mul_le_mul_of_nonneg_left h2 h0.le
    calc x ^ 2 = x * x := by ring
      _ ≤ x * (a / x * c) := h3
      _ = _ := by field_simp

/-- **Step 5**, pointwise in `k`: Cauchy-Schwarz on the good region, `T` on the rest. -/
theorem Dk_sq (hN : 6 ≤ N) (hb : 0 < b) (hs : 0 < s) (k : ℕ) (hA : Integrable (ak b s k) (Om N))
    (hJ : 0 < JJ N b s k) :
    ‖Dk N b s k‖ ^ 2 ≤ 8 / s ^ 2 * JJ N b s k * (80 / s ^ 2 * ∫ ω, ak b s k ω ∂(Om N) +
      64 / (s ^ 2 * JJ N b s k) * (∫ ω, ‖(RR b s).indicator (Fk b s k) ω‖ ∂(Om N)) ^ 2) := by
  have hN0 : 0 < N := by linarith
  obtain ⟨C, -, hF⟩ := Fk_int
  have iF := (hF N b s hN hb hs k).1
  have i := fk_int hN hb hs k
  obtain ⟨J, hJe⟩ : ∃ J, J = JJ N b s k := ⟨_, rfl⟩
  obtain ⟨A, hAe⟩ : ∃ A, A = ∫ ω, ak b s k ω ∂(Om N) := ⟨_, rfl⟩
  obtain ⟨T, hTe⟩ : ∃ T, T = ∫ ω, ‖(RR b s).indicator (Fk b s k) ω‖ ∂(Om N) := ⟨_, rfl⟩
  obtain ⟨D1, hD1⟩ : ∃ D, D = ∫ ω, ‖(RR b s)ᶜ.indicator (Fk b s k) ω‖ ∂(Om N) := ⟨_, rfl⟩
  rw [← hJe] at hJ ⊢; rw [← hAe, ← hTe]
  have T0 : 0 ≤ T := by rw [hTe]; exact integral_nonneg fun _ => norm_nonneg _
  have D0 : 0 ≤ D1 := by rw [hD1]; exact integral_nonneg fun _ => norm_nonneg _
  have iR := iF.indicator (RR_m b s)
  have iC := iF.indicator (RR_m b s).compl
  have iG := (i.indicator (GG_m s)).abs
  have iB := (i.indicator (BB_m s)).abs
  have eG : ∫ ω, |(GG s).indicator (fk b s k) ω| ∂(Om N) = J := by
    rw [hJe, JJ]; refine integral_congr_ae ?_
    filter_upwards [Om_ae hN0] with ω hω using abs_of_nonneg (GG_nonneg hN hb hs k hω)
  have key : D1 ^ 2 ≤ (5 / 4 * J) * A := by
    have A0 : 0 ≤ A := by
      rw [hAe]; refine integral_nonneg_of_ae ?_
      filter_upwards [Om_ae hN0] with ω hω
      have hν0 : 0 < ω.1.1 := by linarith
      have : 0 < cn ω.1.1 := Real.rpow_pos_of_pos hν0 _
      show 0 ≤ ak b s k ω
      unfold ak; positivity
    refine amgm D0 (by positivity) A0 fun t ht => ?_
    have le : ∀ᵐ ω ∂(Om N), ‖(RR b s)ᶜ.indicator (Fk b s k) ω‖ ≤
        1 / 2 * (t * (|(GG s).indicator (fk b s k) ω| + |(BB s).indicator (fk b s k) ω|) + t⁻¹ * ak b s k ω) := by
      filter_upwards [Om_ae hN0] with ω hω
      obtain ⟨⟨ν, h⟩, κ⟩ := ω
      have hω' : N / 3 ≤ ν := hω
      have hν0 : 0 < ν := by linarith
      obtain ⟨c0, c1⟩ := cn_facts hN hω'
      have ak0 : 0 ≤ ak b s k ((ν, h), κ) := by unfold ak; positivity
      by_cases hR : ((ν, h), κ) ∈ RR b s
      · rw [indicator_of_notMem (by simpa using hR), norm_zero]; positivity
      rw [indicator_of_mem (show ((ν, h), κ) ∈ (RR b s)ᶜ from hR)]
      have hp : 13 ≤ ν * s * Real.exp h := not_lt.1 fun hh => hR (Or.inl hh)
      have hY : 2 ≤ (b * ν * s * Real.exp κ) ^ 2 := (not_le.1 fun hh => hR (Or.inr hh)).le
      have l : ((ν, h), κ) ∉ LL s := fun hh => absurd hh (not_lt.2 hp)
      have sum : |(GG s).indicator (fk b s k) ((ν, h), κ)| + |(BB s).indicator (fk b s k) ((ν, h), κ)| = |fk b s k ((ν, h), κ)| := by
        by_cases h2 : -128 ≤ κ
        · rw [indicator_of_mem (show ((ν, h), κ) ∈ GG s from ⟨hp, h2⟩),
            indicator_of_notMem (show ((ν, h), κ) ∉ BB s from fun hh => absurd hh.2 (not_lt.2 h2)), abs_zero, add_zero]
        · rw [indicator_of_notMem (show ((ν, h), κ) ∉ GG s from fun hh => h2 hh.2),
            indicator_of_mem (show ((ν, h), κ) ∈ BB s from ⟨hp, not_le.1 h2⟩), abs_zero, zero_add]
      rw [sum]
      have w := (wi_facts c0 c1 (Y := b * ν * s * Real.exp κ) (by positivity)).2.2.1 hY
      have w0 := W_im hN hω' hb hs κ
      show ‖((Real.exp h * Ps (ν * s * Real.exp h) κ k : ℝ) : ℂ) * Wf b s ν κ‖ ≤ 1 / 2 * (t * |Real.exp h * Ps (ν * s * Real.exp h) κ k *
        (Wf b s ν κ).im| + t⁻¹ * (Real.exp h * |Ps (ν * s * Real.exp h) κ k| * (2 / (cn ν * (b * ν * s * Real.exp κ)))))
      change ‖Wf b s ν κ‖ ^ 2 ≤ (Wf b s ν κ).im * _ at w
      obtain ⟨z, hz⟩ : ∃ z, z = 2 / (cn ν * (b * ν * s * Real.exp κ)) := ⟨_, rfl⟩
      have z0 : 0 < z := by rw [hz]; positivity
      rw [← hz] at w ⊢
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos h), abs_of_nonneg w0]
      have am : ‖Wf b s ν κ‖ ≤ 1 / 2 * (t * (Wf b s ν κ).im + t⁻¹ * z) := by
        refine le_of_sq_le_sq (w.trans ?_) (by positivity)
        have e : t * t⁻¹ = 1 := mul_inv_cancel₀ ht.ne'
        nlinarith [sq_nonneg (t * (Wf b s ν κ).im - t⁻¹ * z)]
      calc _ ≤ Real.exp h * |Ps (ν * s * Real.exp h) κ k| * (1 / 2 * (t * (Wf b s ν κ).im + t⁻¹ * z)) := by gcongr
        _ = _ := by ring
    have ir : Integrable (fun ω => 1 / 2 * (t * (|(GG s).indicator (fk b s k) ω| + |(BB s).indicator (fk b s k) ω|) + t⁻¹ * ak b s k ω)) (Om N) :=
      (((iG.add iB).const_mul t).add (hA.const_mul t⁻¹)).const_mul _
    have h1 := integral_mono_ae iC.norm ir le
    rw [← hD1] at h1
    refine h1.trans ?_
    have e : ∫ ω, 1 / 2 * (t * (|(GG s).indicator (fk b s k) ω| + |(BB s).indicator (fk b s k) ω|) + t⁻¹ * ak b s k ω) ∂(Om N) =
        1 / 2 * (t * (J + ∫ ω, |(BB s).indicator (fk b s k) ω| ∂(Om N)) + t⁻¹ * A) := by
      rw [integral_const_mul]
      have a1 := integral_add (μ := Om N) ((iG.add iB).const_mul t) (hA.const_mul t⁻¹)
      have a2 := integral_add (μ := Om N) iG iB
      simp only [Pi.add_apply] at a1
      rw [a1, integral_const_mul, integral_const_mul, a2, eG, hAe]
    rw [e]
    have b1 := B1_le hN hb hs k
    rw [← hJe] at b1
    have : J + ∫ ω, |(BB s).indicator (fk b s k) ω| ∂(Om N) ≤ 5 / 4 * J := by linarith
    gcongr
  have n1 : ‖∫ ω, Fk b s k ω ∂(Om N)‖ ≤ D1 + T := by
    have e : ∫ ω, Fk b s k ω ∂(Om N) = ∫ ω, (RR b s)ᶜ.indicator (Fk b s k) ω ∂(Om N) + ∫ ω, (RR b s).indicator (Fk b s k) ω ∂(Om N) := by
      rw [← integral_add iC iR]
      exact integral_congr_ae (Eventually.of_forall fun ω => (congrFun (indicator_compl_add_self (RR b s) (Fk b s k)) ω).symm)
    rw [e, hD1, hTe]
    exact (norm_add_le _ _).trans (add_le_add (norm_integral_le_integral_norm _) (norm_integral_le_integral_norm _))
  have n2 : ‖∫ ω, Fk b s k ω ∂(Om N)‖ ^ 2 ≤ 2 * (D1 ^ 2 + T ^ 2) :=
    (pow_le_pow_left₀ (norm_nonneg _) n1 2).trans (by nlinarith [sq_nonneg (D1 - T)])
  rw [Dk, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow]
  calc _ ≤ (16 / s ^ 2) ^ 2 * (2 * (5 / 4 * J * A + T ^ 2)) := by gcongr; exact n2.trans (by linarith)
    _ = _ := by field_simp; ring

lemma sum32 : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∑ k ∈ Finset.range n, (((k : ℝ) + 1) * √((k : ℝ) + 1))⁻¹ ≤ C := by
  have h := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_rpow.2 (by norm_num : (1 : ℝ) < 3 / 2))
  have e : (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) = fun k : ℕ => (((k : ℝ) + 1) * √((k : ℝ) + 1))⁻¹ := by
    funext k
    have k0 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [one_div, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num]; push_cast
    rw [Real.rpow_add k0, Real.rpow_one, Real.sqrt_eq_rpow]
  rw [e] at h
  refine ⟨|∑' k : ℕ, (((k : ℝ) + 1) * √((k : ℝ) + 1))⁻¹| + 1, by positivity, fun n => ?_⟩
  have h2 := h.sum_le_tsum (Finset.range n) (fun i _ => by positivity)
  have h3 := le_abs_self (∑' k : ℕ, (((k : ℝ) + 1) * √((k : ℝ) + 1))⁻¹)
  linarith

/-- weight in the lower bound of `Im D_k` -/
noncomputable def lw (N s : ℝ) (k : ℕ) : ℝ :=
  √s * ((((k : ℝ) + 1) ^ 2 * √((k : ℝ) + 1))⁻¹ * ((1 + N * s) ^ 8 * √(1 + N * s))⁻¹)

/-- **Lemma 4.** One `b` for all `N ≥ 6`, all energies `s > 0` and all `k`. -/
theorem lemma4 : ∃ b c C : ℝ, 0 < b ∧ 0 < c ∧ 0 < C ∧ ∀ N s : ℝ, 6 ≤ N → 0 < s → ∃ I E : ℕ → ℝ,
    (∀ k, c * lw N s k ≤ I k) ∧ (∀ k, I k ≤ (Dk N b s k).im) ∧ (∀ k, 0 ≤ E k) ∧
    (∀ k, ‖Dk N b s k‖ ^ 2 ≤ I k * E k) ∧ ∀ n : ℕ, s ^ 7 * ∑ k ∈ Finset.range n, mom (2 * k) 0 * E k ≤ C / √N := by
  obtain ⟨b, c, hb, hb1, hc, hB⟩ := choose_b
  obtain ⟨CA, hCA, hA⟩ := A_sum
  obtain ⟨CT, hCT, hT⟩ := T_le
  obtain ⟨C3, hC3, h3⟩ := sum32
  have rb : 0 < √b := Real.sqrt_pos.2 hb
  refine ⟨b, 8 * c * (b ^ 7 * √b), 96 * 80 * CA / b + 96 * 64 * (CT * (b ^ 7)⁻¹) ^ 2 / (c * (b ^ 7 * √b)) * C3,
    hb, by positivity, by positivity, fun N s hN hs => ?_⟩
  have hN0 : 0 < N := by linarith
  have rs : 0 < √s := Real.sqrt_pos.2 hs
  have rN : 0 < √N := Real.sqrt_pos.2 hN0
  have es : √s ^ 2 = s := Real.sq_sqrt hs.le
  obtain ⟨q, hq⟩ : ∃ q, q = 1 + N * s := ⟨_, rfl⟩
  have q0 : 0 < q := by rw [hq]; positivity
  have rq : 0 < √q := Real.sqrt_pos.2 q0
  have eq2 : √q ^ 2 = q := Real.sq_sqrt q0.le
  have sq : √s / √q ≤ 1 / √N := by
    rw [div_le_div_iff₀ rq rN, one_mul, ← Real.sqrt_mul hs.le]
    exact Real.sqrt_le_sqrt (by rw [hq]; linarith [mul_comm s N])
  have J0 : ∀ k, 0 < JJ N b s k := fun k => lt_of_lt_of_le (mul_pos hc (Lw_pos hN0 hb hs k)) (hB N s hN hs k).1
  obtain ⟨a1, a2⟩ := hA N b s hN hb hs
  have ak0 : ∀ k, 0 ≤ ∫ ω, ak b s k ω ∂(Om N) := fun k => integral_nonneg_of_ae (by
    filter_upwards [Om_ae hN0] with ω hω
    have hν0 : 0 < ω.1.1 := by linarith
    have : 0 < cn ω.1.1 := Real.rpow_pos_of_pos hν0 _
    show 0 ≤ ak b s k ω
    unfold ak; positivity)
  refine ⟨fun k => 8 / s ^ 2 * JJ N b s k, fun k => 80 / s ^ 2 * ∫ ω, ak b s k ω ∂(Om N) +
      64 / (s ^ 2 * JJ N b s k) * (∫ ω, ‖(RR b s).indicator (Fk b s k) ω‖ ∂(Om N)) ^ 2, fun k => ?_,
    fun k => im_Dk hN hb hs k (hB N s hN hs k).2, fun k => ?_, fun k => Dk_sq hN hb hs k (a1 k) (J0 k), fun n => ?_⟩
  · have h1 := (hB N s hN hs k).1
    have e : 8 * c * (b ^ 7 * √b) * lw N s k = 8 / s ^ 2 * (c * Lw N b s k) := by
      rw [lw, Lw, ← hq]
      generalize ((((k : ℝ) + 1) ^ 2 * √((k : ℝ) + 1))⁻¹ * (q ^ 8 * √q)⁻¹) = X
      generalize √s = t at *
      rw [← es]; field_simp
    try simp only
    rw [e]; gcongr
  · have := ak0 k; have := J0 k; positivity
  · -- the sum over `k`
    have t1 : ∀ k : ℕ, mom (2 * k) 0 * (80 / s ^ 2 * ∫ ω, ak b s k ω ∂(Om N) +
        64 / (s ^ 2 * JJ N b s k) * (∫ ω, ‖(RR b s).indicator (Fk b s k) ω‖ ∂(Om N)) ^ 2) ≤
        96 * 80 / s ^ 2 * ((((k : ℝ) + 1) ^ 4)⁻¹ * ∫ ω, ak b s k ω ∂(Om N)) +
        96 * 64 * (CT * (b ^ 7)⁻¹) ^ 2 / (c * (b ^ 7 * √b)) * (√s / √q) / s ^ 7 * (((k : ℝ) + 1) * √((k : ℝ) + 1))⁻¹ := fun k => by
      obtain ⟨K, hK⟩ : ∃ K, K = (k : ℝ) + 1 := ⟨_, rfl⟩
      have K0 : 0 < K := by rw [hK]; positivity
      have rK : 0 < √K := Real.sqrt_pos.2 K0
      have m1 := mom_bd k
      have m0 := mom_nonneg (2 * k) 0
      have T1 := hT N b s hN hb (by linarith) hs k
      have T0 : 0 ≤ ∫ ω, ‖(RR b s).indicator (Fk b s k) ω‖ ∂(Om N) := integral_nonneg fun _ => norm_nonneg _
      have L1 := (hB N s hN hs k).1
      have L0 := Lw_pos hN0 hb hs k
      have A0 := ak0 k
      have JJ0 := J0 k
      rw [← hK] at m1 ⊢; rw [← hq] at T1
      have p2 : 64 / (s ^ 2 * JJ N b s k) * (∫ ω, ‖(RR b s).indicator (Fk b s k) ω‖ ∂(Om N)) ^ 2 ≤
          64 / (s ^ 2 * (c * Lw N b s k)) * (CT * (b ^ 7)⁻¹ * s⁻¹ * (q ^ 4 * √q)⁻¹) ^ 2 := by gcongr
      have e2 : 96 / K ^ 4 * (64 / (s ^ 2 * (c * Lw N b s k)) * (CT * (b ^ 7)⁻¹ * s⁻¹ * (q ^ 4 * √q)⁻¹) ^ 2) =
          96 * 64 * (CT * (b ^ 7)⁻¹) ^ 2 / (c * (b ^ 7 * √b)) * (√s / √q) / s ^ 7 * (K * √K)⁻¹ := by
        rw [Lw, ← hK, ← hq]
        have eK : √K ^ 2 = K := Real.sq_sqrt K0.le
        have hb' : 0 < b ^ 7 * √b := by positivity
        generalize b ^ 7 * √b = β at *
        generalize CT * (b ^ 7)⁻¹ = γ at *
        generalize √s = t at *
        generalize √q = r at *
        generalize √K = y at *
        rw [← es, ← eq2, ← eK]
        field_simp
      calc _ ≤ 96 / K ^ 4 * (80 / s ^ 2 * ∫ ω, ak b s k ω ∂(Om N) +
              64 / (s ^ 2 * (c * Lw N b s k)) * (CT * (b ^ 7)⁻¹ * s⁻¹ * (q ^ 4 * √q)⁻¹) ^ 2) := by gcongr
        _ = 96 * 80 / s ^ 2 * ((K ^ 4)⁻¹ * ∫ ω, ak b s k ω ∂(Om N)) + 96 / K ^ 4 * (64 / (s ^ 2 * (c * Lw N b s k)) * (CT * (b ^ 7)⁻¹ * s⁻¹ * (q ^ 4 * √q)⁻¹) ^ 2) := by
              ring
        _ = _ := by rw [e2]
    calc _ ≤ s ^ 7 * ∑ k ∈ Finset.range n, (96 * 80 / s ^ 2 * ((((k : ℝ) + 1) ^ 4)⁻¹ * ∫ ω, ak b s k ω ∂(Om N)) +
          96 * 64 * (CT * (b ^ 7)⁻¹) ^ 2 / (c * (b ^ 7 * √b)) * (√s / √q) / s ^ 7 * (((k : ℝ) + 1) * √((k : ℝ) + 1))⁻¹) := by
          gcongr with k _; exact t1 k
      _ = s ^ 7 * (96 * 80 / s ^ 2 * ∑ k ∈ Finset.range n, (((k : ℝ) + 1) ^ 4)⁻¹ * ∫ ω, ak b s k ω ∂(Om N)) +
          96 * 64 * (CT * (b ^ 7)⁻¹) ^ 2 / (c * (b ^ 7 * √b)) * (√s / √q) *
            ∑ k ∈ Finset.range n, (((k : ℝ) + 1) * √((k : ℝ) + 1))⁻¹ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; field_simp
      _ ≤ s ^ 7 * (96 * 80 / s ^ 2 * (CA / (b * s ^ 5 * √N))) +
          96 * 64 * (CT * (b ^ 7)⁻¹) ^ 2 / (c * (b ^ 7 * √b)) * (1 / √N) * C3 := by gcongr; exacts [a2 n, h3 n]
      _ = _ := by field_simp

end QGRf

#print axioms QGRf.Dk_sq
#print axioms QGRf.lemma4
