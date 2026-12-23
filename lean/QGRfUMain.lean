import QGRfULem4
import QGRfUFin2
import QGRfA123

/-! # The theorem: a small `R⁴` coefficient with both halves of the growth condition and `|S_ℓ| ≤ 1`

NOT included: condition (A5) of the paper, the one-loop term of the low-energy expansion. -/

open MeasureTheory Filter Topology Set

set_option maxHeartbeats 1000000

namespace QGRf

lemma ii_of_hasSum {D : ℕ → ℂ} {B : ℝ} {F : ℝ → ℂ} (hF : ∀ x : ℝ, |x| < 1 → HasSum (fun k => D k * (x : ℂ) ^ (2 * k)) (F x))
    (hB : ∀ k, ‖D k‖ ≤ B) (l : ℕ) :
    IntervalIntegrable (fun x : ℝ => (((1 - x ^ 2) ^ 3 * G l x : ℝ) : ℂ) * F x) volume (-1) 1 := by
  have B0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
  have hae : ∀ᵐ x : ℝ ∂(volume.restrict (Ioc (-1 : ℝ) 1)), |x| < 1 := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [ae_lt] with x hx h
    exact hx (by rw [uIoc_of_le (by norm_num)]; exact h)
  have hm : AEStronglyMeasurable F (volume.restrict (Ioc (-1 : ℝ) 1)) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun n (x : ℝ) => ∑ k ∈ Finset.range n, D k * (x : ℂ) ^ (2 * k)) (fun n => ?_) ?_
    · exact (by fun_prop : Continuous fun x : ℝ => ∑ k ∈ Finset.range n, D k * (x : ℂ) ^ (2 * k)).aestronglyMeasurable
    · filter_upwards [hae] with x hx using (hF x hx).tendsto_sum_nat
  have hG := continuous_G l
  have hc : Continuous fun x : ℝ => (((1 - x ^ 2) ^ 3 * G l x : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (((continuous_const.sub (continuous_id.pow 2)).pow 3).mul hG)
  show Integrable _ (volume.restrict (Ioc (-1 : ℝ) 1))
  refine Integrable.of_bound (hc.aestronglyMeasurable.mul hm) B ?_
  filter_upwards [hae] with x hx
  have x1 : x ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one x).2 hx
  have h0 : 0 < 1 - x ^ 2 := by linarith
  have g := (hasSum_geometric_of_lt_one (sq_nonneg x) x1).mul_left B
  have n1 : ‖F x‖ ≤ B * (1 - x ^ 2)⁻¹ := by
    rw [← (hF x hx).tsum_eq]
    refine tsum_of_norm_bounded g fun k => ?_
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, pow_mul, sq_abs]
    exact mul_le_mul_of_nonneg_right (hB k) (by positivity)
  have g1 := abs_G_le l hx.le
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos h0 3)]
  calc _ ≤ (1 - x ^ 2) ^ 3 * 1 * (B * (1 - x ^ 2)⁻¹) := by gcongr
    _ = B * (1 - x ^ 2) ^ 2 := by field_simp
    _ ≤ B * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ B0
        exact pow_le_one₀ h0.le (by linarith [sq_nonneg x])
    _ = B := mul_one B

lemma lw_low {N s : ℝ} (hN : 0 < N) (hs : 0 < s) (k : ℕ) :
    ((1 + N) ^ 9)⁻¹ * (mm s / ((k : ℝ) + 1) ^ 3) ≤ lw N s k := by
  obtain ⟨K, hK⟩ : ∃ K, K = (k : ℝ) + 1 := ⟨_, rfl⟩
  have K1 : 1 ≤ K := by rw [hK]; linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
  have K0 : 0 < K := by linarith
  have rK : 0 < √K := Real.sqrt_pos.2 K0
  have rK1 : √K ≤ K := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  have rs : 0 < √s := Real.sqrt_pos.2 hs
  have h1 : (K ^ 3)⁻¹ ≤ (K ^ 2 * √K)⁻¹ := inv_anti₀ (by positivity) (by
    calc K ^ 2 * √K ≤ K ^ 2 * K := by gcongr
      _ = K ^ 3 := by ring)
  obtain ⟨P, hP⟩ : ∃ P, P = 1 + N := ⟨_, rfl⟩
  have P1 : 1 ≤ P := by rw [hP]; linarith
  have rP : √P ≤ P := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  have h2 : (P ^ 9)⁻¹ * mm s ≤ √s * ((1 + N * s) ^ 8 * √(1 + N * s))⁻¹ := by
    have q0 : 0 < 1 + N * s := by positivity
    have rq := Real.sqrt_pos.2 q0
    unfold mm; split_ifs with h
    · have q1 : 1 + N * s ≤ P := by rw [hP]; nlinarith
      have : (1 + N * s) ^ 8 * √(1 + N * s) ≤ P ^ 9 := by
        calc _ ≤ P ^ 8 * P := mul_le_mul (pow_le_pow_left₀ q0.le q1 8) ((Real.sqrt_le_sqrt q1).trans rP) rq.le (by positivity)
          _ = _ := by ring
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) this) rs.le
    · have s1 : 1 < s := not_le.1 h
      have q1 : 1 + N * s ≤ P * s := by rw [hP]; nlinarith
      have h3 : (1 + N * s) ^ 8 * √(1 + N * s) ≤ P ^ 9 * s ^ 8 * √s := by
        calc _ ≤ (P * s) ^ 8 * (√P * √s) := by
              rw [← Real.sqrt_mul (by linarith)]
              exact mul_le_mul (pow_le_pow_left₀ q0.le q1 8) (Real.sqrt_le_sqrt q1) rq.le (by positivity)
          _ ≤ (P * s) ^ 8 * (P * √s) := by gcongr
          _ = _ := by ring
      calc (P ^ 9)⁻¹ * (s ^ 8)⁻¹ = √s * (P ^ 9 * s ^ 8 * √s)⁻¹ := by field_simp
        _ ≤ _ := by gcongr
  rw [lw, ← hK, ← hP]
  have m0 := mm_pos hs
  calc _ = (K ^ 3)⁻¹ * ((P ^ 9)⁻¹ * mm s) := by ring
    _ ≤ (K ^ 2 * √K)⁻¹ * (√s * ((1 + N * s) ^ 8 * √(1 + N * s))⁻¹) := by gcongr
    _ = _ := by ring

/-- **Theorem U** in the form needed: for every `ε` one explicit profile, one `n`, all energies and all spins. -/
theorem unitary_small (ε : ℝ) (hε : 0 < ε) : ∃ (Φ : ℝ × ℝ → ℝ) (a0 v : ℝ) (n : ℕ), Profile Φ a0 ∧ 0 < v ∧ 0 < a0 ∧
    a0 * Real.exp (5 * v / 2) < ε ∧
    (∀ l : ℕ, ∀ s : ℝ, 0 < s → IntervalIntegrable
      (fun x : ℝ => (((1 - x ^ 2) ^ 3 * G l x : ℝ) : ℂ) * dampPhys n v Φ s x) volume (-1) 1) ∧
    ∀ l : ℕ, Even l → ∀ s : ℝ, 0 < s → ‖SMatrix (dampPhys n v Φ) l s‖ ≤ 1 := by
  obtain ⟨b, c, C, hb, hc, hC, h4⟩ := lemma4
  obtain ⟨CF, hCF, hFk⟩ := Fk_int
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = 3 + 5 * C + 21 * b ^ 2 * Real.exp 40 / ε := ⟨_, rfl⟩
  have x0 : 0 < 21 * b ^ 2 * Real.exp 40 / ε := by have := Real.exp_pos 40; positivity
  have R3 : 3 ≤ R := by rw [hR]; linarith
  have R0 : 0 < R := by linarith
  obtain ⟨N, hNR⟩ : ∃ N, N = R ^ 2 := ⟨_, rfl⟩
  have rN : √N = R := by rw [hNR, Real.sqrt_sq R0.le]
  have hN : 6 ≤ N := by rw [hNR]; nlinarith
  have hN0 : 0 < N := by linarith
  have hG : (1 : ℝ) * (N / 3) ^ (-(7 / 2) : ℝ) ≤ 1 := by
    rw [one_mul]; exact (cn_facts hN le_rfl).2.trans (by norm_num)
  obtain ⟨a1, a2⟩ := alpha_muN hN0
  have a3 : (N / 3) ^ (-(1 / 2) : ℝ) ≤ 2 / R := by
    rw [← rN, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, inv_eq_one_div,
      div_le_div_iff₀ (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_pos.2 hN0), one_mul]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith
  have η0 : 0 < c / 2 * ((1 + N) ^ 9)⁻¹ := by positivity
  obtain ⟨n, hn⟩ := fin hN hb η0
  -- the data at every energy
  have data : ∀ s : ℝ, 0 < s → ∃ (D : ℕ → ℂ) (I E : ℕ → ℝ) (B : ℝ),
      (∀ x : ℝ, |x| < 1 → HasSum (fun k => D k * (x : ℂ) ^ (2 * k)) (dampPhys n 16 (HR N 1 b) s x)) ∧ (∀ k, ‖D k‖ ≤ B) ∧
      (∀ k, 0 ≤ I k) ∧ (∀ k, I k ≤ (D k).im) ∧ (∀ k, 0 ≤ E k) ∧ (∀ k, ‖D k‖ ^ 2 ≤ I k * E k) ∧
      ∀ m : ℕ, s ^ 7 * ∑ k ∈ Finset.range m, mom (2 * k) 0 * E k ≤ 5 * C / R := fun s hs => by
    obtain ⟨I, E, i1, i2, i3, i4, i5⟩ := h4 N s hN hs
    obtain ⟨c', c1, c2⟩ := hn s hs
    have I0 : ∀ k, 0 < I k := fun k => lt_of_lt_of_le (by
      have q : 0 < 1 + N * s := by positivity
      have := Real.sqrt_pos.2 hs
      unfold lw; positivity) (i1 k)
    have ck : ∀ k, ‖c' k‖ ≤ I k / 2 := fun k => by
      have := lw_low hN0 hs k
      calc _ ≤ c / 2 * ((1 + N) ^ 9)⁻¹ * mm s / ((k : ℝ) + 1) ^ 3 := c1 k
        _ = c / 2 * (((1 + N) ^ 9)⁻¹ * (mm s / ((k : ℝ) + 1) ^ 3)) := by ring
        _ ≤ c / 2 * lw N s k := by gcongr
        _ ≤ _ := by linarith [i1 k]
    refine ⟨fun k => Dk N b s k + c' k, fun k => I k / 2, fun k => 5 * E k,
      16 / s ^ 2 * (CF / s) + c / 2 * ((1 + N) ^ 9)⁻¹ * mm s, fun x hx => ?_, fun k => ?_, fun k => by have := I0 k; positivity,
      fun k => ?_, fun k => by have := i3 k; positivity, fun k => ?_, fun m => ?_⟩
    · have h := (rep hN hb hs hx).add (c2 x hx)
      have e : (fun k => (Dk N b s k + c' k) * (x : ℂ) ^ (2 * k)) = fun k => Dk N b s k * (x : ℂ) ^ (2 * k) + c' k * (x : ℂ) ^ (2 * k) := by
        funext k; ring
      rw [e]
      have e2 : dampPhys n 16 (HR N 1 b) s x = Minf N b s x + (dampPhys n 16 (HR N 1 b) s x - Minf N b s x) := by ring
      rw [e2]; exact h
    · refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [Dk, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans (hFk N b s hN hb hs k).2) (by positivity)
      · refine (c1 k).trans (div_le_self (by have := mm_pos hs; positivity) (one_le_pow₀ ?_))
        linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
    · have h1 := neg_le_of_abs_le ((Complex.abs_im_le_norm (c' k)).trans (ck k))
      show I k / 2 ≤ (Dk N b s k + c' k).im
      rw [Complex.add_im]; linarith [i2 k]
    · have h1 : I k ≤ ‖Dk N b s k‖ := (i2 k).trans ((le_abs_self _).trans (Complex.abs_im_le_norm _))
      have h2 : I k ^ 2 ≤ I k * E k := (pow_le_pow_left₀ (I0 k).le h1 2).trans (i4 k)
      have h3 : ‖Dk N b s k + c' k‖ ≤ ‖Dk N b s k‖ + I k / 2 := (norm_add_le _ _).trans (by linarith [ck k])
      show ‖Dk N b s k + c' k‖ ^ 2 ≤ I k / 2 * (5 * E k)
      calc _ ≤ (‖Dk N b s k‖ + I k / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h3 2
        _ ≤ 2 * ‖Dk N b s k‖ ^ 2 + I k ^ 2 / 2 := by nlinarith [sq_nonneg (‖Dk N b s k‖ - I k / 2)]
        _ ≤ _ := by linarith [i4 k]
    · have h := i5 m
      rw [rN] at h
      have e : ∑ k ∈ Finset.range m, mom (2 * k) 0 * (5 * E k) = 5 * ∑ k ∈ Finset.range m, mom (2 * k) 0 * E k := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
      show s ^ 7 * ∑ k ∈ Finset.range m, mom (2 * k) 0 * (5 * E k) ≤ _
      rw [e, mul_div_assoc]; linarith
  refine ⟨HR N 1 b, 2 * 1 * b ^ 2 * ∫ ν, ν ^ (-(3 / 2) : ℝ) ∂(muN N), 16, n, (profile_HR hN0 one_pos hb hG).1, by norm_num,
    by positivity, ?_, fun l s hs => ?_, fun l _ s hs => ?_⟩
  · have E0 := Real.exp_pos 40
    rw [show (5 * 16 / 2 : ℝ) = 40 by norm_num]
    calc _ ≤ 2 * 1 * b ^ 2 * (5 * (2 / R)) * Real.exp 40 := by gcongr; exact a2.trans (by gcongr)
      _ = 20 * b ^ 2 * Real.exp 40 / R := by ring
      _ < ε := by
        rw [div_lt_iff₀ R0]
        have h1 : 21 * b ^ 2 * Real.exp 40 / ε < R := by rw [hR]; linarith
        rw [div_lt_iff₀ hε] at h1
        have : 0 < b ^ 2 * Real.exp 40 := by positivity
        linarith
  · obtain ⟨D, I, E, B, d1, d2, -⟩ := data s hs
    exact ii_of_hasSum d1 d2 l
  · obtain ⟨D, I, E, B, d1, d2, d3, d4, d5, d6, d7⟩ := data s hs
    have s7 : 0 < s ^ 7 := by positivity
    have CG0 : 0 ≤ CG := by unfold CG; have := Real.pi_pos; positivity
    have CG1 : CG ≤ 1 := by
      unfold CG
      have : Real.pi ^ 3 ≤ 4 ^ 3 := pow_le_pow_left₀ Real.pi_pos.le Real.pi_le_four 3
      rw [div_le_one (by norm_num)]; linarith
    have t0 : ∀ k, 0 ≤ mom (2 * k) 0 * E k := fun k => mul_nonneg (mom_nonneg _ _) (d5 k)
    have ps : ∀ m : ℕ, ∑ k ∈ Finset.range m, mom (2 * k) 0 * E k ≤ 5 * C / R / s ^ 7 := fun m => by
      rw [le_div_iff₀ s7]; linarith [d7 m]
    have sm := summable_of_sum_range_le t0 ps
    have ts := Real.tsum_le_of_sum_range_le t0 ps
    have ts0 : 0 ≤ ∑' k, mom (2 * k) 0 * E k := tsum_nonneg t0
    refine unitary_of_coeff (A := CG * s ^ 7) (by positivity) d1 d2 d3 d4 d5 d6 sm ?_ l
    have : 5 * C / R ≤ 2 := by
      rw [div_le_iff₀ R0, hR]; nlinarith
    calc CG * s ^ 7 * ∑' k, mom (2 * k) 0 * E k ≤ 1 * s ^ 7 * (5 * C / R / s ^ 7) := by gcongr
      _ = 5 * C / R := by field_simp
      _ ≤ 2 := this

/-- **Small `R⁴` with growth.** For every `ε > 0` there are an amplitude `M s t u`, its physical value `F s x`
and a number `0 < α < ε` with: `M` is crossing symmetric, real and analytic on the whole cut domain, has the pole
`1/(stu)` of graviton exchange exactly, tends to `1/(stu) + α` at low energy, satisfies both halves of the growth
condition (A3) at all complex momenta of the cut domain (`GrowthAmplitude`), and `|S_ℓ(s)| ≤ 1` for all `s > 0`
and all even `ℓ`.
MISSING: condition (A5) of the paper (the one-loop term `M₁` of the low-energy expansion) is NOT part of this
statement; the amplitude constructed here does not have that term. -/
theorem exists_small_R4_growth (ε : ℝ) (hε : 0 < ε) :
    ∃ (M : ℂ → ℂ → ℂ → ℂ) (F : ℝ → ℝ → ℂ) (α : ℝ), 0 < α ∧ α < ε ∧ GrowthAmplitude M F α ∧
      ∀ l : ℕ, Even l → ∀ s : ℝ, 0 < s → ‖SMatrix F l s‖ ≤ 1 :=
  small_R4_growth_of_unitarity unitary_small ε hε

/-- The same with the convergence of every partial-wave integral in the statement. -/
theorem exists_small_R4_growth_int (ε : ℝ) (hε : 0 < ε) :
    ∃ (M : ℂ → ℂ → ℂ → ℂ) (F : ℝ → ℝ → ℂ) (α : ℝ), 0 < α ∧ α < ε ∧ GrowthAmplitude M F α ∧
      (∀ l : ℕ, ∀ s : ℝ, 0 < s → IntervalIntegrable
        (fun x : ℝ => (((1 - x ^ 2) ^ 3 * G l x : ℝ) : ℂ) * F s x) volume (-1) 1) ∧
      ∀ l : ℕ, Even l → ∀ s : ℝ, 0 < s → ‖SMatrix F l s‖ ≤ 1 := by
  obtain ⟨Φ, a0, v, n, hΦ, hv, ha, hα, hI, hU⟩ := unitary_small ε hε
  exact ⟨dampAmp n v Φ, dampPhys n v Φ, a0 * Real.exp (5 * v / 2), by positivity, hα,
    damped_A123 hΦ hv n, hI, hU⟩

end QGRf

#print axioms QGRf.unitary_small
#print axioms QGRf.exists_small_R4_growth
#print axioms QGRf.exists_small_R4_growth_int
