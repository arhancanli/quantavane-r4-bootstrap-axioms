import QGRfA3

/-! # (A1), (A2), (A3) for every damped amplitude, and what is left for the full theorem -/

open MeasureTheory Filter Topology Set

namespace QGRf

variable {s t u : ℂ}

lemma damp_growth {v : ℝ} (hv : 0 < v) {Φ : ℝ × ℝ → ℝ} (hm : Measurable Φ) (h1 : ∀ h, |Φ h| ≤ 1)
    (n : ℕ) (h : s + t + u = 0) (hs : s ∈ CutPlane) (ht : t ∈ CutPlane) (hu : u ∈ CutPlane) :
    ‖dampAmp n v Φ s t u‖ ≤ Bs n v / ‖s * t * u‖ := by
  have a := avg_ln_le hv hm {(0, 0)} zero_le_one (by simpa using h1) n h hs ht hu
  simp at a
  rw [dampAmp, norm_div]; gcongr

/-- the second half of (A3), with an explicit constant -/
lemma damp_regge {v : ℝ} (hv : 0 < v) {Φ : ℝ × ℝ → ℝ} (hm : Measurable Φ) {K q : ℝ} (hK : 0 ≤ K)
    (hq : 0 < q) (hd : ∀ h : ℝ × ℝ,
      |Φ h| ≤ K * Real.exp (-1 * h.1 + 0 * h.2) + K * Real.exp (-1 * h.1 + -q * h.2))
    (n : ℕ) {m R : ℝ} (hm0 : 0 < m) (h : s + t + u = 0) (hs : s ∈ CutPlane) (ht : t ∈ CutPlane)
    (hu : u ∈ CutPlane) (h1 : m ≤ ‖t‖) (h2 : ‖t‖ ≤ R) (h3 : 2 * R ≤ ‖s‖) :
    ‖s ^ 2 * dampAmp n v Φ s t u‖ ≤ (Bs n v * K * Real.exp ((1 + 0 ^ 2) * v / 2)
      + Bs n v * K * Real.exp ((1 + q ^ 2) * v / 2) * (2 * m / (81 * Real.exp (2 * Cn n))) ^ (-q))
      * (8 * Real.exp (Cn n) / m) / ‖s‖ := by
  have hs0 : 0 < ‖s‖ := norm_pos_iff.2 (ne_zero_of_cut hs)
  have ht0 : 0 < ‖t‖ := hm0.trans_le h1
  have hu0 : 0 < ‖u‖ := norm_pos_iff.2 (ne_zero_of_cut hu)
  have eu : u = -(s + t) := by linear_combination h
  have u1 : ‖s‖ / 2 ≤ ‖u‖ := by
    have := norm_sub_norm_le s (-t); rw [sub_neg_eq_add, norm_neg] at this
    rw [eu, norm_neg]; linarith
  have u2 : ‖u‖ ≤ 3 / 2 * ‖s‖ := by rw [eu, norm_neg]; linarith [norm_add_le s t]
  obtain ⟨b1, b2, -⟩ := En_bounds n h hs ht hu
  have hBs : 0 < Bs n v := Real.exp_pos _
  have hne : ((-1 : ℝ), (0 : ℝ)) ≠ (-1, -q) := by
    intro h'; have := congrArg Prod.snd h'; simp at this; linarith
  have a := avg_ln_le hv hm {(-1, 0), (-1, -q)} hK
    (fun h' => by rw [Finset.sum_pair hne]; exact hd h') n h hs ht hu
  rw [Finset.sum_pair hne] at a
  have hstu := stu_norm n h hs ht hu
  set LE := (lnE n s t u).re with hLE
  set LX := (lnX n s t u).re with hLX
  have x1 : ‖En n s t u‖ = Real.exp LE := by rw [← exp_lnE n hs ht hu, Complex.norm_exp]
  rw [x1] at b1 b2
  set c := Real.exp (Cn n) with hc
  have hc0 : 0 < c := Real.exp_pos _
  have hcn : Real.exp (-Cn n) = c⁻¹ := Real.exp_neg _
  have hc2 : Real.exp (2 * Cn n) = c ^ 2 := by rw [hc, ← Real.exp_nat_mul]; norm_num
  rw [hcn] at b1; rw [hc2]
  have b2' : Real.exp LE ≤ 9 / 2 * c * ‖s‖ := by
    refine b2.trans ?_
    have : ‖s‖ + ‖t‖ + ‖u‖ ≤ 3 * ‖s‖ := by linarith
    calc 3 / 2 * c * (‖s‖ + ‖t‖ + ‖u‖) ≤ 3 / 2 * c * (3 * ‖s‖) := by gcongr
      _ = _ := by ring
  -- lower bound for `|X_n|`
  have lx : 2 * m / (81 * c ^ 2) ≤ Real.exp LX := by
    have e : Real.exp LX = ‖s‖ * ‖t‖ * ‖u‖ / Real.exp LE ^ 2 := by
      rw [← norm_mul, ← norm_mul, hstu, ← Real.exp_nat_mul, ← Real.exp_sub]; congr 1; push_cast; ring
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    have h4 : Real.exp LE ^ 2 ≤ (9 / 2 * c * ‖s‖) ^ 2 := by gcongr
    calc 2 * m * Real.exp LE ^ 2 ≤ 2 * m * (9 / 2 * c * ‖s‖) ^ 2 := by gcongr
      _ = ‖s‖ * m * (‖s‖ / 2) * (81 * c ^ 2) := by ring
      _ ≤ ‖s‖ * ‖t‖ * ‖u‖ * (81 * c ^ 2) := by gcongr
  have le : Real.exp (-LE) ≤ 4 * c / ‖s‖ := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
    refine le_trans (le_of_eq ?_) b1; field_simp
  have xq : Real.exp (-q * LX) ≤ (2 * m / (81 * c ^ 2)) ^ (-q) := by
    rw [mul_comm, Real.exp_mul]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) lx (by linarith)
  set A1 := Bs n v * K * Real.exp ((1 + 0 ^ 2) * v / 2) with hA1
  set A2 := Bs n v * K * Real.exp ((1 + q ^ 2) * v / 2) with hA2
  have hA1p : 0 ≤ A1 := by positivity
  have hA2p : 0 ≤ A2 := by positivity
  set Q := (2 * m / (81 * c ^ 2)) ^ (-q) with hQ
  have hQp : 0 ≤ Q := by positivity
  have av : ‖avg v Φ (lnE n s t u) (lnX n s t u)‖ ≤ (A1 + A2 * Q) * (4 * c / ‖s‖) := by
    refine a.trans ?_
    have t1 : Bs n v * K * Real.exp (((-1 : ℝ) ^ 2 + 0 ^ 2) * v / 2) * Real.exp (-1 * LE + 0 * LX)
        ≤ A1 * (4 * c / ‖s‖) := by
      have e : Real.exp (-1 * LE + 0 * LX) = Real.exp (-LE) := by congr 1; ring
      rw [e, show ((-1 : ℝ) ^ 2 + 0 ^ 2) = 1 + 0 ^ 2 by norm_num]; gcongr
    have t2 : Bs n v * K * Real.exp (((-1 : ℝ) ^ 2 + (-q) ^ 2) * v / 2) * Real.exp (-1 * LE + -q * LX)
        ≤ A2 * (4 * c / ‖s‖ * Q) := by
      have e : Real.exp (-1 * LE + -q * LX) = Real.exp (-LE) * Real.exp (-q * LX) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [e, show ((-1 : ℝ) ^ 2 + (-q) ^ 2) = 1 + q ^ 2 by ring]; gcongr
    calc _ ≤ A1 * (4 * c / ‖s‖) + A2 * (4 * c / ‖s‖ * Q) := add_le_add t1 t2
      _ = _ := by ring
  rw [dampAmp, norm_mul, norm_pow, norm_div, norm_mul, norm_mul]
  have hD : 0 ≤ (A1 + A2 * Q) * (4 * c / ‖s‖) := by positivity
  have hden : m * (‖s‖ ^ 2 / 2) ≤ ‖s‖ * ‖t‖ * ‖u‖ := by
    calc m * (‖s‖ ^ 2 / 2) = ‖s‖ * m * (‖s‖ / 2) := by ring
      _ ≤ _ := by gcongr
  calc ‖s‖ ^ 2 * (‖avg v Φ (lnE n s t u) (lnX n s t u)‖ / (‖s‖ * ‖t‖ * ‖u‖))
      ≤ ‖s‖ ^ 2 * ((A1 + A2 * Q) * (4 * c / ‖s‖) / (m * (‖s‖ ^ 2 / 2))) := by gcongr
    _ = _ := by field_simp; ring

lemma Rr_mono {n : ℕ} {v K : ℝ} (hK : 0 ≤ K) {S : Finset (ℝ × ℝ)}
    (hS : ∀ e ∈ S, 1 ≤ e.2 ∧ 3 < e.1 + e.2) {g g' : ℝ} (h0 : 0 ≤ g) (h : g ≤ g') :
    Rr n v K S g ≤ Rr n v K S g' := by
  refine Finset.sum_le_sum fun e he => ?_
  have hc : 0 ≤ Bs n v * K * Real.exp ((e.1 ^ 2 + e.2 ^ 2) * v / 2)
      * Real.exp ((e.2 - 1) * (5 + 3 * Cn n)) := by unfold Bs; positivity
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h0 h (by linarith [(hS e he).2])) hc

lemma Rr_tendsto {n : ℕ} {v K : ℝ} {S : Finset (ℝ × ℝ)}
    (hS : ∀ e ∈ S, 1 ≤ e.2 ∧ 3 < e.1 + e.2) : Tendsto (Rr n v K S) (𝓝 0) (𝓝 0) := by
  have h : Tendsto (Rr n v K S) (𝓝 0) (𝓝 (∑ e ∈ S, Bs n v * K * Real.exp ((e.1 ^ 2 + e.2 ^ 2) * v / 2)
      * Real.exp ((e.2 - 1) * (5 + 3 * Cn n)) * (0 : ℝ) ^ (e.1 + e.2 - 3))) := by
    refine tendsto_finset_sum _ fun e he => tendsto_const_nhds.mul ?_
    exact Real.continuousAt_rpow_const _ _ (Or.inr (by linarith [(hS e he).2]))
  rwa [Finset.sum_eq_zero fun e he => by
    rw [Real.zero_rpow (by linarith [(hS e he).2]), mul_zero]] at h

/-- **Crossing, reality, analyticity, the exact pole, the `R⁴` coefficient, the physical boundary value
and both halves of the growth condition (A3) at complex momenta, for every damping function with the three
properties of `Profile`.** -/
theorem damped_A123 {Φ : ℝ × ℝ → ℝ} {a0 : ℝ} (hΦ : Profile Φ a0) {v : ℝ} (hv : 0 < v) (n : ℕ) :
    GrowthAmplitude (dampAmp n v Φ) (dampPhys n v Φ) (a0 * Real.exp (5 * v / 2)) := by
  have sum0 : ∀ p : ℂ × ℂ, p.1 + p.2 + (-p.1 - p.2) = 0 := fun p => by ring
  obtain ⟨S, K, hK, hS, hlow⟩ := hΦ.low
  set gf : ℂ × ℂ → ℝ := fun p => 3 / 2 * Real.exp (Cn n) * (‖p.1‖ + ‖p.2‖ + ‖-p.1 - p.2‖) with hgf
  have low : ∀ p ∈ CutDomain, ‖dampAmp n v Φ p.1 p.2 (-p.1 - p.2) - 1 / (p.1 * p.2 * (-p.1 - p.2))
      - ((a0 * Real.exp (5 * v / 2) : ℝ) : ℂ)‖ ≤ Rr n v K S (gf p) := fun p hp =>
    low_le hv hΦ.meas hΦ.bound hK hS hlow n (sum0 p) hp.1 hp.2.1 hp.2.2 le_rfl
  have gf0 : ∀ p, 0 ≤ gf p := fun p => by rw [hgf]; positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, dampAmp_physical n hv hΦ.meas hΦ.bound, ?_, ?_⟩
  · intro s t u
    obtain ⟨a, b, c, d⟩ := ln_symm n s t u
    constructor
    · unfold dampAmp; rw [a, c]; congr 1; ring
    · unfold dampAmp; rw [b, d]; congr 1; ring
  · intro p hp
    obtain ⟨a, b⟩ := ln_star n hp.1 hp.2.1 hp.2.2
    unfold dampAmp; rw [a, b, avg_star]; simp only [Complex.star_def, map_div₀, map_mul]
  · intro p hp
    obtain ⟨a, b⟩ := ln_analytic n
    have h : AnalyticAt ℂ (fun q : ℂ × ℂ => avg v Φ (lnE n q.1 q.2 (-q.1 - q.2))
        (lnX n q.1 q.2 (-q.1 - q.2))) p :=
      AnalyticAt.comp₂ (h := fun q : ℂ × ℂ => avg v Φ q.1 q.2)
        (f := fun q : ℂ × ℂ => lnE n q.1 q.2 (-q.1 - q.2))
        (g := fun q : ℂ × ℂ => lnX n q.1 q.2 (-q.1 - q.2))
        (avg_analytic hv hΦ.meas hΦ.bound _ trivial) (a p hp) (b p hp)
    have hP : AnalyticAt ℂ (fun q : ℂ × ℂ => q.1 * q.2 * (-q.1 - q.2)) p :=
      (analyticAt_fst.mul analyticAt_snd).mul (analyticAt_fst.neg.sub analyticAt_snd)
    exact h.div hP (stu_ne hp)
  · intro R
    refine ⟨Rr n v K S (3 / 2 * Real.exp (Cn n) * (4 * R)) + |a0 * Real.exp (5 * v / 2)|,
      fun p hp h1 h2 => ?_⟩
    have h3 : gf p ≤ 3 / 2 * Real.exp (Cn n) * (4 * R) := by
      have h4 : ‖-p.1 - p.2‖ ≤ ‖p.1‖ + ‖p.2‖ := by
        rw [← norm_neg p.1]; exact norm_sub_le _ _
      show 3 / 2 * Real.exp (Cn n) * (‖p.1‖ + ‖p.2‖ + ‖-p.1 - p.2‖) ≤ _
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith
    have h5 := (low p hp).trans (Rr_mono hK hS (gf0 p) h3)
    have h6 := norm_le_norm_add_norm_sub' (dampAmp n v Φ p.1 p.2 (-p.1 - p.2)
      - 1 / (p.1 * p.2 * (-p.1 - p.2))) ((a0 * Real.exp (5 * v / 2) : ℝ) : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs] at h6
    linarith
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have hg : Tendsto gf (𝓝[CutDomain] 0) (𝓝 0) := by
      have hc : Continuous gf := by rw [hgf]; fun_prop
      have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := CutDomain))
      simpa [hgf] using this
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ((Rr_tendsto (n := n) (v := v) (K := K) hS).comp hg)
    filter_upwards [self_mem_nhdsWithin] with p hp using low p hp
  · refine ⟨Bs n v, fun p hp => ?_⟩
    have h := damp_growth hv hΦ.meas hΦ.bound n (sum0 p) hp.1 hp.2.1 hp.2.2
    have hB : 0 < Bs n v := Real.exp_pos _
    refine h.trans ?_
    rw [mul_add, mul_one, mul_one_div]; linarith
  · intro m R hm ε hε
    obtain ⟨K', q, hK', hq, hd⟩ := hΦ.decay
    set D := (Bs n v * K' * Real.exp ((1 + 0 ^ 2) * v / 2)
      + Bs n v * K' * Real.exp ((1 + q ^ 2) * v / 2) * (2 * m / (81 * Real.exp (2 * Cn n))) ^ (-q))
      * (8 * Real.exp (Cn n) / m) with hD
    refine ⟨max (2 * R) (D / ε), fun p hp h1 h2 h3 => ?_⟩
    have hs0 : 0 < ‖p.1‖ := norm_pos_iff.2 (ne_zero_of_cut hp.1)
    refine (damp_regge hv hΦ.meas hK' hq hd n hm (sum0 p) hp.1 hp.2.1 hp.2.2 h1 h2
      ((le_max_left _ _).trans h3)).trans ?_
    rw [← hD, div_le_iff₀ hs0]
    have := (div_le_iff₀ hε).1 ((le_max_right _ _).trans h3)
    linarith

/-- **What is left for the full theorem without the one-loop term**: a damping function whose explicit
physical value `dampPhys` has convergent partial waves with `|S_ℓ| ≤ 1`, and with a small `a₀ e^{5v/2}`. -/
theorem small_R4_growth_of_unitarity
    (H : ∀ ε : ℝ, 0 < ε → ∃ (Φ : ℝ × ℝ → ℝ) (a0 v : ℝ) (n : ℕ), Profile Φ a0 ∧ 0 < v ∧ 0 < a0 ∧
      a0 * Real.exp (5 * v / 2) < ε ∧
      (∀ l : ℕ, ∀ s : ℝ, 0 < s → IntervalIntegrable
        (fun x : ℝ => (((1 - x ^ 2) ^ 3 * G l x : ℝ) : ℂ) * dampPhys n v Φ s x) volume (-1) 1) ∧
      ∀ l : ℕ, Even l → ∀ s : ℝ, 0 < s → ‖SMatrix (dampPhys n v Φ) l s‖ ≤ 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (M : ℂ → ℂ → ℂ → ℂ) (F : ℝ → ℝ → ℂ) (α : ℝ), 0 < α ∧ α < ε ∧ GrowthAmplitude M F α ∧
      ∀ l : ℕ, Even l → ∀ s : ℝ, 0 < s → ‖SMatrix F l s‖ ≤ 1 := by
  obtain ⟨Φ, a0, v, n, hΦ, hv, ha, hα, -, hU⟩ := H ε hε
  exact ⟨dampAmp n v Φ, dampPhys n v Φ, a0 * Real.exp (5 * v / 2), by positivity, hα,
    damped_A123 hΦ hv n, hU⟩

end QGRf

#print axioms QGRf.damped_A123
#print axioms QGRf.small_R4_growth_of_unitarity
