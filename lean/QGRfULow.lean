import QGRfUPos

/-! # Lemma 4: the lower bound (4.1), the choice of `b`, and `Im D_k ≥ 8 s⁻² J_k` -/

open MeasureTheory Filter Topology Set

set_option maxHeartbeats 1000000

namespace QGRf

variable {N b s : ℝ}

lemma box_mu (hN : 0 < N) {v : ℝ} (hv : N ≤ v) :
    Integrable ((Ioc v (2 * v)).indicator fun _ => (1 : ℝ)) (muN N) ∧
    v ≤ ∫ ν, (Ioc v (2 * v)).indicator (fun _ => (1 : ℝ)) ν ∂(muN N) := by
  have i0 : Integrable ((Ioc v (2 * v)).indicator fun _ => (1 : ℝ)) volume :=
    (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const (by simp) (by simp))
  obtain ⟨h1, h2⟩ := muN_int hN (f := (Ioc v (2 * v)).indicator fun _ => (1 : ℝ)) i0.integrableOn
  refine ⟨h1, ?_⟩
  have h3 : ∫ ν in Ioi N, (Ioc v (2 * v)).indicator (fun _ => (1 : ℝ)) ν = v := by
    have sub : Ioc v (2 * v) ⊆ Ioi N := fun x hx => lt_of_le_of_lt hv hx.1
    rw [setIntegral_indicator measurableSet_Ioc, inter_eq_self_of_subset_right sub]
    have hv0 : 0 ≤ v := hN.le.trans hv
    simp [Real.volume_real_Ioc]; rw [max_eq_left (by linarith)]; ring
  have p : ∀ x : ℝ, 0 ≤ (Ioc v (2 * v)).indicator (fun _ => (1 : ℝ)) x := fun x => indicator_nonneg (fun _ _ => zero_le_one) x
  rw [h2, h3]
  have := p (N / 3); have := p N
  nlinarith [mul_nonneg (by linarith : 0 ≤ 3 * N / 4) (p (N / 3)), mul_nonneg (by linarith : 0 ≤ N / 4) (p N)]

/-- a lower bound on a box gives a lower bound on `J` -/
lemma J_box (hN : 6 ≤ N) (hb : 0 < b) (hs : 0 < s) (k : ℕ) {v c : ℝ} (hv : N ≤ v) (hc : 0 ≤ c)
    (h : ∀ ν h κ : ℝ, ν ∈ Ioc v (2 * v) → h ∈ Icc (0 : ℝ) 1 → κ ∈ Icc (0 : ℝ) 1 →
      13 ≤ ν * s * Real.exp h ∧ c ≤ fk b s k ((ν, h), κ)) : c * v / 400 ≤ JJ N b s k := by
  have hN0 : 0 < N := by linarith
  obtain ⟨m1, m2⟩ := box_mu hN0 hv
  have g1 : Integrable ((Icc (0 : ℝ) 1).indicator fun _ => (1 : ℝ)) Gm := (integrable_const _).indicator measurableSet_Icc
  have g2 : 1 / 20 ≤ ∫ x, (Icc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) x ∂Gm := by
    rw [integral_indicator_const _ measurableSet_Icc, smul_eq_mul, mul_one]; exact Gm_box
  have e1 := integral_prod_mul (μ := (muN N).prod Gm) (ν := Gm) (fun q : ℝ × ℝ => (Ioc v (2 * v)).indicator (fun _ => (1 : ℝ)) q.1 *
    (Icc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) q.2) ((Icc (0 : ℝ) 1).indicator fun _ => (1 : ℝ))
  have e2 := integral_prod_mul (μ := muN N) (ν := Gm) ((Ioc v (2 * v)).indicator fun _ => (1 : ℝ))
    ((Icc (0 : ℝ) 1).indicator fun _ => (1 : ℝ))
  rw [e2] at e1
  have i1 := ((m1.mul_prod g1).mul_prod g1).const_mul c
  have i2 : Integrable ((GG s).indicator (fk b s k)) (((muN N).prod Gm).prod Gm) := (fk_int hN hb hs k).indicator (GG_m s)
  have low := integral_mono_ae i1 i2 (by
    filter_upwards [Om_ae hN0] with ω hω
    obtain ⟨⟨ν, h'⟩, κ⟩ := ω
    try simp only
    by_cases a : ν ∈ Ioc v (2 * v)
    · by_cases a' : h' ∈ Icc (0 : ℝ) 1
      · by_cases a'' : κ ∈ Icc (0 : ℝ) 1
        · obtain ⟨q1, q2⟩ := h ν h' κ a a' a''
          rw [indicator_of_mem a, indicator_of_mem a', indicator_of_mem a'', indicator_of_mem
            (show ((ν, h'), κ) ∈ GG s from ⟨q1, by show (-128 : ℝ) ≤ κ; linarith [a''.1]⟩)]
          linarith
        · rw [indicator_of_notMem a'']; simp only [mul_zero]; exact GG_nonneg hN hb hs k (ω := ((ν, h'), κ)) hω
      · rw [indicator_of_notMem a']; simp only [mul_zero, zero_mul]; exact GG_nonneg hN hb hs k (ω := ((ν, h'), κ)) hω
    · rw [indicator_of_notMem a]; simp only [mul_zero, zero_mul]; exact GG_nonneg hN hb hs k (ω := ((ν, h'), κ)) hω)
  rw [integral_const_mul, e1] at low
  refine le_trans ?_ low
  have hv0 : 0 ≤ v := hN0.le.trans hv
  obtain ⟨I1, hI1⟩ : ∃ I, I = ∫ ν, (Ioc v (2 * v)).indicator (fun _ => (1 : ℝ)) ν ∂(muN N) := ⟨_, rfl⟩
  obtain ⟨I2, hI2⟩ : ∃ I, I = ∫ x, (Icc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) x ∂Gm := ⟨_, rfl⟩
  rw [← hI1] at m2 ⊢; rw [← hI2] at g2 ⊢
  have I10 : 0 ≤ I1 := hv0.trans m2
  have I20 : 0 ≤ I2 := le_trans (by norm_num) g2
  have : v * (1 / 20) * (1 / 20) ≤ I1 * I2 * I2 := by gcongr
  calc _ = c * (v * (1 / 20) * (1 / 20)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left this hc

/-- the size of `J_k` in (4.1) -/
noncomputable def Lw (N b s : ℝ) (k : ℕ) : ℝ :=
  b ^ 7 * √b * √s ^ 5 * ((((k : ℝ) + 1) ^ 2 * √((k : ℝ) + 1))⁻¹ * ((1 + N * s) ^ 8 * √(1 + N * s))⁻¹)

lemma Lw_pos (hN : 0 < N) (hb : 0 < b) (hs : 0 < s) (k : ℕ) : 0 < Lw N b s k := by
  unfold Lw; have : 0 < 1 + N * s := by positivity
  positivity

/-- **Step 3**: (4.1). -/
theorem J_low : ∃ c : ℝ, 0 < c ∧ ∀ N b s : ℝ, 6 ≤ N → 0 < b → b ≤ 1 / 13 → 0 < s → ∀ k, c * Lw N b s k ≤ JJ N b s k := by
  obtain ⟨c1, hc1⟩ : ∃ c1 : ℝ, c1 = 30 / (768 * Real.exp 4 * 12 ^ 5) := ⟨_, rfl⟩
  have c10 : 0 < c1 := by rw [hc1]; have := Real.exp_pos 4; positivity
  refine ⟨c1 / 256000, by positivity, fun N b s hN hb hb1 hs k => ?_⟩
  have hN0 : 0 < N := by linarith
  obtain ⟨K, hK⟩ : ∃ K, K = (k : ℝ) + 1 := ⟨_, rfl⟩
  have K1 : 1 ≤ K := by rw [hK]; linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
  obtain ⟨q, hq⟩ : ∃ q, q = 1 + N * s := ⟨_, rfl⟩
  have hσ : 0 < N * s := by positivity
  have q1 : 1 ≤ q := by rw [hq]; linarith
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = K + N * s := ⟨_, rfl⟩
  have Z1 : 1 ≤ Z := by rw [hZ]; linarith
  have Z0 : 0 < Z := by linarith
  have KZ : K ≤ Z := by rw [hZ]; linarith
  have ZKq : Z ≤ K * q := by rw [hZ, hq]; nlinarith
  have rb : 0 < √b := Real.sqrt_pos.2 hb
  have rs : 0 < √s := Real.sqrt_pos.2 hs
  have rZ : 0 < √Z := Real.sqrt_pos.2 Z0
  have eb : √b ^ 2 = b := Real.sq_sqrt hb.le
  have es : √s ^ 2 = s := Real.sq_sqrt hs.le
  have eZ : √Z ^ 2 = Z := Real.sq_sqrt Z0.le
  obtain ⟨v, hv⟩ : ∃ v, v = 2 * Z / (b * s) := ⟨_, rfl⟩
  have hbs : 0 < b * s := by positivity
  have vs : v * s = 2 * Z / b := by rw [hv]; field_simp
  have hNv : N ≤ v := by
    rw [hv, le_div_iff₀ hbs]
    have : N * s ≤ Z := by rw [hZ]; linarith
    nlinarith
  have v0 : 0 < v := by linarith
  have Zb : 26 * Z ≤ 2 * Z / b := by rw [le_div_iff₀ hb]; nlinarith
  obtain ⟨c, hc⟩ : ∃ c, c = c1 * K ^ 4 * b ^ 5 / Z ^ 5 * ((√b * √s) ^ 7 / (1280 * √Z ^ 5 * q ^ 2)) := ⟨_, rfl⟩
  have c0 : 0 ≤ c := by rw [hc]; positivity
  have key := J_box hN hb hs k hNv c0 (fun ν h κ hν hh hκ => by
    have ν0 : 0 < ν := v0.trans hν.1
    have hν3 : N / 3 ≤ ν := by linarith [hν.1]
    have e1 : 1 ≤ Real.exp h := Real.one_le_exp hh.1
    have e3 : Real.exp h ≤ 3 := (Real.exp_le_exp.2 hh.2).trans (by linarith [Real.exp_one_lt_d9])
    have f1 : 1 ≤ Real.exp κ := Real.one_le_exp hκ.1
    have f3 : Real.exp κ ≤ 3 := (Real.exp_le_exp.2 hκ.2).trans (by linarith [Real.exp_one_lt_d9])
    have u1 : 2 * Z / b ≤ ν * s := by rw [← vs]; exact mul_le_mul_of_nonneg_right hν.1.le hs.le
    have u2 : ν * s ≤ 2 * (2 * Z / b) := by rw [← vs]; nlinarith [hν.2]
    have u0 : 0 < ν * s := by positivity
    have p1 : 2 * Z / b ≤ ν * s * Real.exp h := by nlinarith
    have p2 : ν * s * Real.exp h ≤ 12 * Z / b := by
      calc _ ≤ 2 * (2 * Z / b) * 3 := by gcongr
        _ = _ := by ring
    have p13 : 13 ≤ ν * s * Real.exp h := by linarith
    refine ⟨p13, ?_⟩
    show c ≤ Real.exp h * Ps (ν * s * Real.exp h) κ k * (Wf b s ν κ).im
    have t1 := tau_low p13 (k := k) (by rw [← hK]; linarith)
    rw [← hK] at t1
    have t2 := ps_30 p13 hκ.1 hκ.2 k
    have p0 : 0 < ν * s * Real.exp h := by positivity
    have t3 : c1 * K ^ 4 * b ^ 5 / Z ^ 5 ≤ Ps (ν * s * Real.exp h) κ k := by
      refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_left t1 (by norm_num : (0 : ℝ) ≤ 30)) t2)
      have : (ν * s * Real.exp h) ^ 5 ≤ (12 * Z / b) ^ 5 := pow_le_pow_left₀ p0.le p2 5
      have E4 := Real.exp_pos 4
      calc _ = 30 * (K ^ 4 / (768 * Real.exp 4 * (12 * Z / b) ^ 5)) := by rw [hc1]; field_simp
        _ ≤ _ := by gcongr
    -- the energy factor
    obtain ⟨a0, a1⟩ := cn_facts hN hν3
    obtain ⟨Y, hY⟩ : ∃ Y, Y = b * ν * s * Real.exp κ := ⟨_, rfl⟩
    have Y1 : 2 * Z ≤ Y := by
      have : 2 * Z ≤ b * (ν * s) := by
        have := mul_le_mul_of_nonneg_left u1 hb.le
        rwa [mul_div_cancel₀ _ hb.ne'] at this
      rw [hY]; nlinarith
    have Y0 : 0 < Y := by linarith
    have w := (wi_facts a0 a1 Y0.le).2.2.2 (by nlinarith)
    have xup : cn ν * Y ≤ 3 * q := by
      have h1 : cn ν * ν ≤ 1 := by
        have ν1 : 1 ≤ ν := by linarith
        rw [cn_sqrt ν0]
        have r1 : 1 ≤ √ν := Real.one_le_sqrt.2 ν1
        rw [inv_mul_le_iff₀ (by positivity), mul_one]
        calc ν = √ν ^ 2 := (Real.sq_sqrt ν0.le).symm
          _ ≤ √ν ^ 7 := pow_le_pow_right₀ r1 (by norm_num)
      have h2 : b * s * Real.exp κ ≤ 3 * q := by
        have : s ≤ q := by rw [hq]; nlinarith
        calc _ ≤ 1 * q * 3 := by gcongr; linarith
          _ = _ := by ring
      calc _ = (cn ν * ν) * (b * s * Real.exp κ) := by rw [hY]; ring
        _ ≤ 1 * (3 * q) := by gcongr
        _ = _ := one_mul _
    have xlow : (√b * √s) ^ 7 / (64 * √Z ^ 5) ≤ cn ν * Y := by
      have r2 : √ν ≤ 2 * √Z / (√b * √s) := by
        refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
        rw [div_pow, mul_pow, mul_pow, eZ, eb, es]
        have := hν.2
        rw [hv] at this
        calc ν ≤ _ := this
          _ = _ := by ring
      have rν : 0 < √ν := Real.sqrt_pos.2 ν0
      have r3 : (√b * √s) ^ 7 / (128 * √Z ^ 7) ≤ cn ν := by
        rw [cn_sqrt ν0]
        calc _ = ((2 * √Z / (√b * √s)) ^ 7)⁻¹ := by field_simp; norm_num
          _ ≤ _ := inv_anti₀ (by positivity) (pow_le_pow_left₀ rν.le r2 7)
      calc _ = (√b * √s) ^ 7 / (128 * √Z ^ 7) * (2 * √Z ^ 2) := by field_simp; norm_num
        _ ≤ cn ν * Y := by rw [eZ]; gcongr
    have x0 : 0 < cn ν * Y := by positivity
    have t4 : (√b * √s) ^ 7 / (1280 * √Z ^ 5 * q ^ 2) ≤ (Wf b s ν κ).im := by
      rw [Wf, ← hY]
      refine le_trans ?_ w
      have : 2 * (1 + (cn ν * Y) ^ 2) ≤ 20 * q ^ 2 := by nlinarith [mul_le_mul xup xup x0.le (by linarith)]
      calc _ = (√b * √s) ^ 7 / (64 * √Z ^ 5) / (20 * q ^ 2) := by field_simp; norm_num
        _ ≤ _ := by gcongr
    have z1 : 0 ≤ c1 * K ^ 4 * b ^ 5 / Z ^ 5 := by positivity
    have z2 : 0 ≤ (√b * √s) ^ 7 / (1280 * √Z ^ 5 * q ^ 2) := by positivity
    rw [hc]
    calc _ = 1 * (c1 * K ^ 4 * b ^ 5 / Z ^ 5) * ((√b * √s) ^ 7 / (1280 * √Z ^ 5 * q ^ 2)) := by ring
      _ ≤ _ := by gcongr; exact mul_nonneg (by linarith) (z1.trans t3))
  refine le_trans ?_ key
  have rK : 0 < √K := Real.sqrt_pos.2 (by linarith)
  have rq : 0 < √q := Real.sqrt_pos.2 (by linarith)
  have K0 : 0 < K := by linarith
  have q0 : 0 < q := by linarith
  have big : Z ^ 6 * √Z ≤ K ^ 6 * q ^ 6 * (√K * √q) := by
    rw [← Real.sqrt_mul K0.le, ← mul_pow]
    exact mul_le_mul (pow_le_pow_left₀ Z0.le ZKq 6) (Real.sqrt_le_sqrt ZKq) rZ.le (by positivity)
  have e1 : c * v / 400 = c1 / 256000 * (b ^ 7 * √b * √s ^ 5) * (K ^ 4 / (Z ^ 6 * √Z * q ^ 2)) := by
    rw [hc, hv]
    have hb' : b = √b ^ 2 := eb.symm
    have hs' : s = √s ^ 2 := es.symm
    have hZ' : Z = √Z ^ 2 := eZ.symm
    generalize √b = β at *
    generalize √s = t at *
    generalize √Z = ζ at *
    rw [hb', hs', hZ']
    field_simp; norm_num
  rw [e1, Lw, ← hK, ← hq]
  have e2 : (K ^ 2 * √K)⁻¹ * (q ^ 8 * √q)⁻¹ = K ^ 4 / (K ^ 6 * q ^ 6 * (√K * √q) * q ^ 2) := by field_simp
  rw [e2]
  have b3 := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ K ^ 4) (by positivity : 0 < Z ^ 6 * √Z * q ^ 2)
    (mul_le_mul_of_nonneg_right big (by positivity : (0 : ℝ) ≤ q ^ 2))
  calc _ = c1 / 256000 * (b ^ 7 * √b * √s ^ 5) * (K ^ 4 / (K ^ 6 * q ^ 6 * (√K * √q) * q ^ 2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left b3 (by positivity)

/-- **Choice of `b`**: from now on `b` is fixed, uniformly in `N`, `s`, `k`. -/
theorem choose_b : ∃ b c : ℝ, 0 < b ∧ b ≤ 1 / 13 ∧ 0 < c ∧ ∀ N s : ℝ, 6 ≤ N → 0 < s → ∀ k,
    c * Lw N b s k ≤ JJ N b s k ∧ ∫ ω, |(LL s).indicator (fk b s k) ω| ∂(Om N) ≤ 1 / 4 * JJ N b s k := by
  obtain ⟨c, hc, hJ⟩ := J_low
  obtain ⟨C, hC, hB⟩ := B2_le
  obtain ⟨C3, hC3, h3⟩ := pow_dec 3
  obtain ⟨β, hβ⟩ : ∃ β, β = min (1 / 13) (c / (4 * C * C3)) := ⟨_, rfl⟩
  have β0 : 0 < β := by rw [hβ]; positivity
  have β1 : β ≤ 1 / 13 := by rw [hβ]; exact min_le_left _ _
  have β2 : β ≤ c / (4 * C * C3) := by rw [hβ]; exact min_le_right _ _
  have hb1 : β ^ 2 ≤ 1 / 13 := by nlinarith
  refine ⟨β ^ 2, c, by positivity, hb1, hc, fun N s hN hs k => ⟨hJ N _ s hN (by positivity) hb1 hs k, ?_⟩⟩
  have hN0 : 0 < N := by linarith
  refine (hB N _ s hN (by positivity) hs k).trans (le_trans ?_ (mul_le_mul_of_nonneg_left
    (hJ N _ s hN (by positivity) hb1 hs k) (by norm_num)))
  rw [Lw, Real.sqrt_sq β0.le]
  obtain ⟨K, hK⟩ : ∃ K, K = (k : ℝ) + 1 := ⟨_, rfl⟩
  have K1 : 1 ≤ K := by rw [hK]; linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
  have rK : 0 < √K := Real.sqrt_pos.2 (by linarith)
  have rK1 : √K ≤ K := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  have h4 := h3 k
  rw [← hK] at h4 ⊢
  have h5 : (4 / 5 : ℝ) ^ k ≤ C3 * (K ^ 2 * √K)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    refine le_trans ?_ h4
    gcongr
    calc K ^ 2 * √K ≤ K ^ 2 * K := by gcongr
      _ = K ^ 3 := by ring
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = ((1 + N * s) ^ 8 * √(1 + N * s))⁻¹ := ⟨_, rfl⟩
  have Q0 : 0 < Q := by rw [hQ]; have : 0 < 1 + N * s := by positivity
                        positivity
  rw [← hQ]
  have rs : 0 < √s := Real.sqrt_pos.2 hs
  have h6 : C * β * C3 ≤ 1 / 4 * c := by
    rw [le_div_iff₀ (by positivity)] at β2; linarith
  calc _ ≤ C * (β ^ 2) ^ 8 * √s ^ 5 * (C3 * (K ^ 2 * √K)⁻¹) * Q := by gcongr
    _ = (C * β * C3) * ((β ^ 2) ^ 7 * β * √s ^ 5 * ((K ^ 2 * √K)⁻¹ * Q)) := by ring
    _ ≤ (1 / 4 * c) * ((β ^ 2) ^ 7 * β * √s ^ 5 * ((K ^ 2 * √K)⁻¹ * Q)) := by gcongr
    _ = _ := by ring

/-- the partition into the three regions -/
lemma split3 (s : ℝ) {E : Type*} [AddCommMonoid E] (F : (ℝ × ℝ) × ℝ → E) (ω : (ℝ × ℝ) × ℝ) :
    F ω = (GG s).indicator F ω + (BB s).indicator F ω + (LL s).indicator F ω := by
  by_cases h : 13 ≤ ω.1.1 * s * Real.exp ω.1.2
  · have l : ω ∉ LL s := fun hh => absurd hh (not_lt.2 h)
    by_cases h2 : -128 ≤ ω.2
    · have g : ω ∈ GG s := ⟨h, h2⟩
      have b : ω ∉ BB s := fun hh => absurd hh.2 (not_lt.2 h2)
      rw [indicator_of_mem g, indicator_of_notMem b, indicator_of_notMem l, add_zero, add_zero]
    · have g : ω ∉ GG s := fun hh => h2 hh.2
      have b : ω ∈ BB s := ⟨h, not_le.1 h2⟩
      rw [indicator_of_notMem g, indicator_of_mem b, indicator_of_notMem l, add_zero, zero_add]
  · have g : ω ∉ GG s := fun hh => h hh.1
    have b : ω ∉ BB s := fun hh => h hh.1
    have l : ω ∈ LL s := not_le.1 h
    rw [indicator_of_notMem g, indicator_of_notMem b, indicator_of_mem l, add_zero, zero_add]

/-- **Step 4**: `Im D_k ≥ 8 s⁻² J_k`. -/
theorem im_Dk (hN : 6 ≤ N) (hb : 0 < b) (hs : 0 < s) (k : ℕ)
    (hL : ∫ ω, |(LL s).indicator (fk b s k) ω| ∂(Om N) ≤ 1 / 4 * JJ N b s k) :
    8 / s ^ 2 * JJ N b s k ≤ (Dk N b s k).im := by
  obtain ⟨C, -, hF⟩ := Fk_int
  have i := fk_int hN hb hs k
  have e1 : (Dk N b s k).im = 16 / s ^ 2 * ∫ ω, fk b s k ω ∂(Om N) := by
    rw [Dk, Complex.im_ofReal_mul]
    congr 1
    have := integral_im (𝕜 := ℂ) (hF N b s hN hb hs k).1
    exact this.symm.trans (integral_congr_ae (Eventually.of_forall fun ω => fk_im b s k ω))
  have iG := i.indicator (GG_m s)
  have iB := i.indicator (BB_m s)
  have iL := i.indicator (LL_m s)
  have e2 : ∫ ω, fk b s k ω ∂(Om N) = JJ N b s k + ∫ ω, (BB s).indicator (fk b s k) ω ∂(Om N) +
      ∫ ω, (LL s).indicator (fk b s k) ω ∂(Om N) := by
    have h1 := integral_add iG iB
    have h2 := integral_add (iG.add iB) iL
    simp only [Pi.add_apply] at h1 h2
    rw [JJ, ← h1, ← h2]
    exact integral_congr_ae (Eventually.of_forall fun ω => split3 s _ ω)
  have b1 := (abs_integral_le_integral_abs (f := (BB s).indicator (fk b s k)) (μ := Om N)).trans (B1_le hN hb hs k)
  have b2 := (abs_integral_le_integral_abs (f := (LL s).indicator (fk b s k)) (μ := Om N)).trans hL
  have b3 := neg_le_of_abs_le b1
  have b4 := neg_le_of_abs_le b2
  rw [e1, e2]
  have hs2 : 0 < 8 / s ^ 2 := by positivity
  calc 8 / s ^ 2 * JJ N b s k = 16 / s ^ 2 * (JJ N b s k - 1 / 4 * JJ N b s k - 1 / 4 * JJ N b s k) := by ring
    _ ≤ _ := by gcongr; linarith

end QGRf

#print axioms QGRf.J_low
#print axioms QGRf.choose_b
#print axioms QGRf.im_Dk
