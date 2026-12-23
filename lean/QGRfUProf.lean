import QGRfFlat

/-! # The damping function with rational blocks `4 (1 + νX)⁻⁵` (PROOF.md, Lemma 0) -/

open MeasureTheory Filter Topology Set

namespace QGRf

/-- the damping function `H(E,X) = 4X ∫ dμ_N(ν) (1+νX)⁻⁵ w_ν(E)` in the variables `h = (ln E, ln X)` -/
noncomputable def HR (N g b : ℝ) (h : ℝ × ℝ) : ℝ :=
  ∫ ν, 4 * Real.exp h.2 * ((1 + ν * Real.exp h.2) ^ 5)⁻¹ * wb g b ν (Real.exp h.1) ∂(muN N)

variable {N X E g b : ℝ}

lemma tail_int (hN : 0 < N) (hX : 0 < X) : IntegrableOn (fun ν => 4 * X * ((1 + ν * X) ^ 5)⁻¹) (Ioi N) ∧
    ∫ ν in Ioi N, 4 * X * ((1 + ν * X) ^ 5)⁻¹ = ((1 + N * X) ^ 4)⁻¹ := by
  have hd : ∀ ν ∈ Ici N, HasDerivAt (fun ν : ℝ => -((1 + ν * X) ^ 4)⁻¹) (4 * X * ((1 + ν * X) ^ 5)⁻¹) ν := by
    intro ν hν
    have hν0 : 0 < ν := hN.trans_le hν
    have h0 : 0 < 1 + ν * X := by positivity
    have h1 : HasDerivAt (fun ν : ℝ => 1 + ν * X) X ν := by
      simpa using ((hasDerivAt_id' ν).mul_const X).const_add 1
    refine ((h1.pow 4).inv (pow_ne_zero 4 h0.ne')).neg.congr_deriv ?_
    simp only [Pi.pow_apply]
    field_simp
    try ring
  have hp : ∀ ν ∈ Ioi N, 0 ≤ 4 * X * ((1 + ν * X) ^ 5)⁻¹ := fun ν hν => by
    have hν0 : 0 < ν := hN.trans hν
    positivity
  have ht : Tendsto (fun ν : ℝ => -((1 + ν * X) ^ 4)⁻¹) atTop (𝓝 0) := by
    have h1 : Tendsto (fun ν : ℝ => 1 + ν * X) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (tendsto_id.atTop_mul_const hX)
    have h2 := ((tendsto_pow_atTop (n := 4) (by norm_num)).comp h1).inv_tendsto_atTop.neg
    simpa using h2
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hp ht, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hp ht]; ring

lemma F_facts {w : ℝ} (hw : 0 ≤ w) :
    3 * w * ((1 + w / 3) ^ 5)⁻¹ + w * ((1 + w) ^ 5)⁻¹ + ((1 + w) ^ 4)⁻¹ ≤ 1 ∧
    1 - 4 * w ^ 4 ≤ 3 * w * ((1 + w / 3) ^ 5)⁻¹ + w * ((1 + w) ^ 5)⁻¹ + ((1 + w) ^ 4)⁻¹ := by
  have hd : 0 < (1 + w / 3) ^ 5 * (1 + w) ^ 5 := by positivity
  set q := 35 / 9 * w ^ 4 + 28 / 3 * w ^ 5 + 77 / 9 * w ^ 6 + 880 / 243 * w ^ 7 + 175 / 243 * w ^ 8
      + 20 / 243 * w ^ 9 + 1 / 243 * w ^ 10 with hq
  have id : 3 * w * ((1 + w / 3) ^ 5)⁻¹ + w * ((1 + w) ^ 5)⁻¹ + ((1 + w) ^ 4)⁻¹
      = 1 - q / ((1 + w / 3) ^ 5 * (1 + w) ^ 5) := by
    have h1 : 1 + w / 3 ≠ 0 := by positivity
    have h2 : 1 + w ≠ 0 := by positivity
    rw [hq]; field_simp; ring
  have q0 : 0 ≤ q := by rw [hq]; positivity
  rw [id]
  refine ⟨by have := div_nonneg q0 hd.le; linarith, ?_⟩
  have : q / ((1 + w / 3) ^ 5 * (1 + w) ^ 5) ≤ 4 * w ^ 4 := by
    rw [div_le_iff₀ hd, ← sub_nonneg, hq]
    ring_nf; positivity
  linarith

/-- the blocks add up to `1 + O((NX)⁴)` -/
lemma block_sum (hN : 0 < N) (hX : 0 < X) : Integrable (fun ν => 4 * X * ((1 + ν * X) ^ 5)⁻¹) (muN N) ∧
    ∫ ν, 4 * X * ((1 + ν * X) ^ 5)⁻¹ ∂(muN N) ≤ 1 ∧
    1 - 4 * N ^ 4 * X ^ 4 ≤ ∫ ν, 4 * X * ((1 + ν * X) ^ 5)⁻¹ ∂(muN N) := by
  obtain ⟨i, e⟩ := tail_int hN hX
  obtain ⟨j, f⟩ := muN_int hN i
  obtain ⟨h1, h2⟩ := F_facts (w := N * X) (by positivity)
  have hs : ∫ ν, 4 * X * ((1 + ν * X) ^ 5)⁻¹ ∂(muN N) = 3 * (N * X) * ((1 + N * X / 3) ^ 5)⁻¹
      + N * X * ((1 + N * X) ^ 5)⁻¹ + ((1 + N * X) ^ 4)⁻¹ := by
    rw [f, e, show N / 3 * X = N * X / 3 by ring]; ring
  refine ⟨j, by rw [hs]; exact h1, ?_⟩
  rw [hs]; refine le_trans (le_of_eq ?_) h2; ring

/-- `w = 1 - c y²/2 + O(c y⁴/(1+y²))` -/
lemma w_low {c y : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hy : 0 ≤ y) :
    |1 / (1 + c * (√(1 + y ^ 2) - 1)) - 1 + c * y ^ 2 / 2| ≤ 3 / 2 * c * (y ^ 4 / (1 + y ^ 2)) := by
  obtain ⟨m0, -, -, m3⟩ := sqrt_sub_one hy
  set m := √(1 + y ^ 2) - 1
  have hy2 : y ^ 2 = m ^ 2 + 2 * m := by linarith
  have hd : 0 < 1 + c * m := by positivity
  have e : 1 / (1 + c * m) - 1 + c * y ^ 2 / 2 = c * m ^ 2 / 2 + c * (c * m ^ 2 / (1 + c * m)) := by
    rw [hy2]; field_simp; ring
  have h1 : c * m ^ 2 / (1 + c * m) ≤ m ^ 2 := by
    rw [div_le_iff₀ hd]; nlinarith [mul_nonneg (mul_nonneg hc.le m0) (sq_nonneg m), sq_nonneg m]
  have h2 : m ^ 2 ≤ y ^ 4 / (1 + y ^ 2) := by
    rw [le_div_iff₀ (by positivity), show y ^ 4 = (y ^ 2) ^ 2 by ring, hy2]
    nlinarith [mul_nonneg (sq_nonneg m) m0, sq_nonneg m]
  rw [e, abs_of_nonneg (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h1 hc.le, mul_le_mul_of_nonneg_left h2 hc.le]

lemma one_sub_inv_le {v : ℝ} (hv : 0 ≤ v) : 0 ≤ 1 - ((1 + v) ^ 5)⁻¹ ∧ 1 - ((1 + v) ^ 5)⁻¹ ≤ 5 * (v / (1 + v)) := by
  have h1 : 1 ≤ (1 + v) ^ 5 := one_le_pow₀ (by linarith)
  have hd : 0 < 1 + v := by linarith
  refine ⟨by linarith [inv_le_one_of_one_le₀ h1], ?_⟩
  have h2 := one_add_mul_le_pow (a := -(v / (1 + v))) (by
    have : v / (1 + v) ≤ 1 := (div_le_one hd).2 (by linarith)
    linarith) 5
  have e : 1 + -(v / (1 + v)) = (1 + v)⁻¹ := by field_simp; ring
  rw [e, inv_pow] at h2
  push_cast at h2; linarith

/-- scaling: `∫ G(aν) dμ_N ≤ a⁻¹ (4 + ∫₀^∞ G)` -/
lemma mu_scale {G : ℝ → ℝ} (h0 : ∀ u, 0 < u → 0 ≤ G u) (hi : IntegrableOn G (Ioi 0))
    (h1 : ∀ u, 0 < u → u * G u ≤ 1) {a : ℝ} (ha : 0 < a) (hN : 0 < N) :
    Integrable (fun ν => G (a * ν)) (muN N) ∧
    ∫ ν, G (a * ν) ∂(muN N) ≤ a⁻¹ * (4 + ∫ u in Ioi 0, G u) := by
  have i0 : IntegrableOn (fun ν => G (a * ν)) (Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff G 0 ha).2 (by simpa using hi)
  have e0 : ∫ ν in Ioi 0, G (a * ν) = a⁻¹ * ∫ u in Ioi 0, G u := by
    have := integral_comp_mul_left_Ioi G 0 ha
    simpa using this
  have sub : Ioi N ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi hN.le
  obtain ⟨j, f⟩ := muN_int hN (i0.mono_set sub)
  refine ⟨j, ?_⟩
  have l1 : ∫ ν in Ioi N, G (a * ν) ≤ ∫ ν in Ioi 0, G (a * ν) := by
    refine setIntegral_mono_set i0 ?_ sub.eventuallyLE
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ν hν
    exact h0 _ (mul_pos ha hν)
  have p : ∀ ν : ℝ, 0 < ν → ν * G (a * ν) ≤ a⁻¹ := fun ν hν => by
    have := h1 (a * ν) (mul_pos ha hν)
    rw [← mul_le_mul_iff_right₀ ha, mul_inv_cancel₀ ha.ne']; linarith
  have p1 := p (N / 3) (by positivity)
  have p2 := p N hN
  have hia : 0 < a⁻¹ := inv_pos.2 ha
  rw [f, mul_add, ← e0]
  linarith

lemma int_of_bounds {G : ℝ → ℝ} (hm : Measurable G) {p q : ℝ} (hp : -1 < p) (hq : q < -1)
    (h1 : ∀ u, 0 < u → |G u| ≤ u ^ p) (h2 : ∀ u, 0 < u → |G u| ≤ u ^ q) : IntegrableOn G (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
  refine IntegrableOn.union ?_ ?_
  · have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) hp).1
    refine Integrable.mono' h hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu using h1 u hu.1
  · refine Integrable.mono' (integrableOn_Ioi_rpow_of_lt hq one_pos) hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu using h2 u (one_pos.trans hu)

noncomputable def G1 (u : ℝ) : ℝ := u ^ (-(7 / 2) : ℝ) * (u ^ 4 / (1 + u ^ 2))
noncomputable def G2 (u : ℝ) : ℝ := u ^ (-(3 / 2) : ℝ) * (u / (1 + u))

lemma rp {u : ℝ} (hu : 0 < u) (r : ℝ) (n : ℕ) : u ^ r * u ^ n = u ^ (r + n) := by
  rw [Real.rpow_add hu, Real.rpow_natCast]

lemma half_le {u : ℝ} (hu : 0 < u) : u ^ (1 / 2 : ℝ) ≤ 1 + u ∧ u ^ (3 / 2 : ℝ) ≤ 1 + u ^ 2 := by
  have h : 0 ≤ u ^ (1 / 2 : ℝ) := by positivity
  have e : (u ^ (1 / 2 : ℝ)) ^ 2 = u := by rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le]; norm_num
  have e2 : u ^ (3 / 2 : ℝ) = u * u ^ (1 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hu, Real.rpow_one]
  refine ⟨by nlinarith [sq_nonneg (u ^ (1 / 2 : ℝ) - 1)], ?_⟩
  rw [e2]
  nlinarith [sq_nonneg (u ^ (1 / 2 : ℝ) - 1), mul_nonneg hu.le (sq_nonneg (u ^ (1 / 2 : ℝ) - 1)), sq_nonneg (u - 1)]

lemma G1_facts : (∀ u, 0 < u → 0 ≤ G1 u) ∧ IntegrableOn G1 (Ioi 0) ∧ ∀ u, 0 < u → u * G1 u ≤ 1 := by
  have p : ∀ u, 0 < u → 0 ≤ G1 u := fun u hu => by unfold G1; positivity
  refine ⟨p, int_of_bounds (p := 1 / 2) (q := -(3 / 2)) (by unfold G1; fun_prop) (by norm_num) (by norm_num) ?_ ?_, ?_⟩
  · intro u hu
    rw [abs_of_nonneg (p u hu), G1]
    calc u ^ (-(7 / 2) : ℝ) * (u ^ 4 / (1 + u ^ 2)) ≤ u ^ (-(7 / 2) : ℝ) * u ^ 4 := by
          gcongr; exact div_le_self (by positivity) (by nlinarith)
      _ = _ := by rw [rp hu]; norm_num
  · intro u hu
    rw [abs_of_nonneg (p u hu), G1]
    calc u ^ (-(7 / 2) : ℝ) * (u ^ 4 / (1 + u ^ 2)) ≤ u ^ (-(7 / 2) : ℝ) * u ^ 2 := by
          gcongr; rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg u]
      _ = _ := by rw [rp hu]; norm_num
  · intro u hu
    have : u * G1 u = u ^ (3 / 2 : ℝ) / (1 + u ^ 2) := by
      rw [G1, show u * (u ^ (-(7 / 2) : ℝ) * (u ^ 4 / (1 + u ^ 2))) = u ^ (-(7 / 2) : ℝ) * u ^ 5 / (1 + u ^ 2) by ring,
        rp hu]; norm_num
    rw [this, div_le_one (by positivity)]; exact (half_le hu).2

lemma G2_facts : (∀ u, 0 < u → 0 ≤ G2 u) ∧ IntegrableOn G2 (Ioi 0) ∧ ∀ u, 0 < u → u * G2 u ≤ 1 := by
  have p : ∀ u, 0 < u → 0 ≤ G2 u := fun u hu => by unfold G2; positivity
  refine ⟨p, int_of_bounds (p := -(1 / 2)) (q := -(3 / 2)) (by unfold G2; fun_prop) (by norm_num) (by norm_num) ?_ ?_, ?_⟩
  · intro u hu
    rw [abs_of_nonneg (p u hu), G2]
    calc u ^ (-(3 / 2) : ℝ) * (u / (1 + u)) ≤ u ^ (-(3 / 2) : ℝ) * u ^ 1 := by
          gcongr; rw [pow_one]; exact div_le_self hu.le (by linarith)
      _ = _ := by rw [rp hu]; norm_num
  · intro u hu
    rw [abs_of_nonneg (p u hu), G2]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
  · intro u hu
    have : u * G2 u = u ^ (1 / 2 : ℝ) / (1 + u) := by
      rw [G2, show u * (u ^ (-(3 / 2) : ℝ) * (u / (1 + u))) = u ^ (-(3 / 2) : ℝ) * u ^ 2 / (1 + u) by ring,
        rp hu]; norm_num
    rw [this, div_le_one (by positivity)]; exact (half_le hu).1

/-! ## The profile -/

lemma pull {ν a : ℝ} (hν : 0 < ν) (ha : 0 < a) (r : ℝ) : ν ^ (-r) = a ^ r * (a * ν) ^ (-r) := by
  rw [Real.mul_rpow ha.le hν.le, ← mul_assoc, ← Real.rpow_add ha, add_neg_cancel, Real.rpow_zero, one_mul]

lemma B_facts {ν X : ℝ} (hν : 0 < ν) (hX : 0 < X) : 0 ≤ ((1 + ν * X) ^ 5)⁻¹ ∧ ((1 + ν * X) ^ 5)⁻¹ ≤ 1 := by
  have : 1 ≤ (1 + ν * X) ^ 5 := one_le_pow₀ (by have := mul_pos hν hX; linarith)
  exact ⟨by positivity, inv_le_one_of_one_le₀ this⟩

lemma hr_int (hN : 0 < N) (hg : 0 < g) (hb : 0 < b) (hG : g * (N / 3) ^ (-(7 / 2) : ℝ) ≤ 1) (hE : 0 < E) (hX : 0 < X) :
    Integrable (fun ν => 4 * X * ((1 + ν * X) ^ 5)⁻¹ * wb g b ν E) (muN N) := by
  refine (block_sum hN hX).1.mono' ?_ ?_
  · apply Measurable.aestronglyMeasurable; unfold wb; fun_prop
  · filter_upwards [(flat_muN hN).good hg hG] with ν h
    obtain ⟨w0, w1, -⟩ := wb_bounds hg hb h.2.1 hE h.2.2
    have hB := (B_facts h.2.1 hX).1
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) w1

lemma hr_decay (hN : 0 < N) (hg : 0 < g) (hb : 0 < b) (hG : g * (N / 3) ^ (-(7 / 2) : ℝ) ≤ 1) (hE : 0 < E) (hX : 0 < X) :
    ∫ ν, 4 * X * ((1 + ν * X) ^ 5)⁻¹ * wb g b ν E ∂(muN N) ≤
      4 / (g * b) * (∫ ν, ν ^ (-(5 / 2) : ℝ) ∂(muN N)) * (E⁻¹ * (X ^ 4)⁻¹) := by
  have i1 := (((flat_muN hN).rpow_int (r := -(5 / 2)) (by norm_num)).const_mul (4 / (g * b))).mul_const (E⁻¹ * (X ^ 4)⁻¹)
  rw [← integral_const_mul, ← integral_mul_const]
  refine integral_mono_ae (hr_int hN hg hb hG hE hX) i1 ?_
  filter_upwards [(flat_muN hN).good hg hG] with ν h
  obtain ⟨w0, -, w2, -⟩ := wb_bounds hg hb h.2.1 hE h.2.2
  have hν := h.2.1
  have e : ν ^ (5 / 2 : ℝ) = ν ^ (-(5 / 2) : ℝ) * ν ^ 5 := by rw [rp hν]; norm_num
  have hB : ((1 + ν * X) ^ 5)⁻¹ ≤ ((ν * X) ^ 5)⁻¹ := by gcongr; linarith
  have hr : 0 < ν ^ (-(5 / 2) : ℝ) := by positivity
  calc 4 * X * ((1 + ν * X) ^ 5)⁻¹ * wb g b ν E
      ≤ 4 * X * ((ν * X) ^ 5)⁻¹ * (ν ^ (5 / 2 : ℝ) / (g * b * E)) := by gcongr
    _ = _ := by rw [e]; field_simp

lemma hr_low (hN : 0 < N) (hg : 0 < g) (hb : 0 < b) (hG : g * (N / 3) ^ (-(7 / 2) : ℝ) ≤ 1) (hE : 0 < E) (hX : 0 < X) :
    |∫ ν, 4 * X * ((1 + ν * X) ^ 5)⁻¹ * wb g b ν E ∂(muN N) - 1
      + 2 * g * b ^ 2 * (∫ ν, ν ^ (-(3 / 2) : ℝ) ∂(muN N)) * (E ^ 2 * X)| ≤
      6 * g * b ^ (5 / 2 : ℝ) * (4 + ∫ u in Ioi 0, G1 u) * (E ^ (5 / 2 : ℝ) * X)
      + 10 * g * b ^ 2 * (4 + ∫ u in Ioi 0, G2 u) * (E ^ 2 * X ^ (3 / 2 : ℝ)) + 4 * N ^ 4 * X ^ 4 := by
  obtain ⟨bi, b1, b2⟩ := block_sum hN hX
  have iF := hr_int hN hg hb hG hE hX
  have i32 := ((flat_muN hN).rpow_int (r := -(3 / 2)) (by norm_num)).const_mul (2 * g * b ^ 2) |>.mul_const (E ^ 2 * X)
  set a := b * E with ha
  have a0 : 0 < a := by positivity
  obtain ⟨p1, q1, r1⟩ := G1_facts
  obtain ⟨p2, q2, r2⟩ := G2_facts
  obtain ⟨j1, l1⟩ := mu_scale p1 q1 r1 a0 hN
  obtain ⟨j2, l2⟩ := mu_scale p2 q2 r2 hX hN
  have split : ∫ ν, 4 * X * ((1 + ν * X) ^ 5)⁻¹ * wb g b ν E ∂(muN N) - 1
      + 2 * g * b ^ 2 * (∫ ν, ν ^ (-(3 / 2) : ℝ) ∂(muN N)) * (E ^ 2 * X)
      = (∫ ν, (4 * X * ((1 + ν * X) ^ 5)⁻¹ * wb g b ν E - 4 * X * ((1 + ν * X) ^ 5)⁻¹
          + 2 * g * b ^ 2 * ν ^ (-(3 / 2) : ℝ) * (E ^ 2 * X)) ∂(muN N))
        + (∫ ν, 4 * X * ((1 + ν * X) ^ 5)⁻¹ ∂(muN N) - 1) := by
    have s1 := integral_add (iF.sub bi) i32
    have s2 := integral_sub iF bi
    simp only [Pi.sub_apply] at s1
    have s3 : ∫ ν, 2 * g * b ^ 2 * ν ^ (-(3 / 2) : ℝ) * (E ^ 2 * X) ∂(muN N)
        = 2 * g * b ^ 2 * (∫ ν, ν ^ (-(3 / 2) : ℝ) ∂(muN N)) * (E ^ 2 * X) := by
      rw [integral_mul_const, integral_const_mul]
    rw [s1, s2, s3]; ring
  rw [split]
  have hn := norm_integral_le_of_norm_le
    ((j1.const_mul (6 * g * X * a ^ (7 / 2 : ℝ))).add (j2.const_mul (10 * g * b ^ 2 * E ^ 2 * X * X ^ (3 / 2 : ℝ))))
    (f := fun ν => 4 * X * ((1 + ν * X) ^ 5)⁻¹ * wb g b ν E - 4 * X * ((1 + ν * X) ^ 5)⁻¹
          + 2 * g * b ^ 2 * ν ^ (-(3 / 2) : ℝ) * (E ^ 2 * X)) (by
      filter_upwards [(flat_muN hN).good hg hG] with ν h
      have hν := h.2.1
      obtain ⟨B0, B1⟩ := B_facts hν hX
      have hc : 0 < g * ν ^ (-(7 / 2) : ℝ) := by positivity
      have hy : 0 ≤ b * ν * E := by positivity
      have w := w_low hc h.2.2 hy
      have ov := one_sub_inv_le (mul_pos hν hX).le
      have e32 : ν ^ (-(3 / 2) : ℝ) = ν ^ (-(7 / 2) : ℝ) * ν ^ 2 := by rw [rp hν]; norm_num
      have g1 : G1 (a * ν) * a ^ (7 / 2 : ℝ) = ν ^ (-(7 / 2) : ℝ) * ((b * ν * E) ^ 4 / (1 + (b * ν * E) ^ 2)) := by
        rw [G1, pull hν a0 (7 / 2), show a * ν = b * ν * E by rw [ha]; ring]; ring
      have g2 : G2 (X * ν) * X ^ (3 / 2 : ℝ) = ν ^ (-(3 / 2) : ℝ) * (ν * X / (1 + ν * X)) := by
        rw [G2, pull hν hX (3 / 2), show X * ν = ν * X by ring]; ring
      have dec : 4 * X * ((1 + ν * X) ^ 5)⁻¹ * wb g b ν E - 4 * X * ((1 + ν * X) ^ 5)⁻¹
          + 2 * g * b ^ 2 * ν ^ (-(3 / 2) : ℝ) * (E ^ 2 * X)
          = 4 * X * ((1 + ν * X) ^ 5)⁻¹ * (wb g b ν E - 1 + g * ν ^ (-(7 / 2) : ℝ) * (b * ν * E) ^ 2 / 2)
            + 2 * g * b ^ 2 * ν ^ (-(3 / 2) : ℝ) * (E ^ 2 * X) * (1 - ((1 + ν * X) ^ 5)⁻¹) := by
        rw [e32]; ring
      have hr : 0 < ν ^ (-(3 / 2) : ℝ) := by positivity
      rw [Real.norm_eq_abs, dec]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * X * ((1 + ν * X) ^ 5)⁻¹)]
        calc _ ≤ 4 * X * 1 * (3 / 2 * (g * ν ^ (-(7 / 2) : ℝ)) * ((b * ν * E) ^ 4 / (1 + (b * ν * E) ^ 2))) := by
              gcongr; exact w
          _ = 6 * g * X * (G1 (a * ν) * a ^ (7 / 2 : ℝ)) := by rw [g1]; ring
          _ = _ := by ring
      · rw [abs_of_nonneg (mul_nonneg (by positivity) ov.1)]
        calc _ ≤ 2 * g * b ^ 2 * ν ^ (-(3 / 2) : ℝ) * (E ^ 2 * X) * (5 * (ν * X / (1 + ν * X))) := by
              gcongr; exact ov.2
          _ = 10 * g * b ^ 2 * E ^ 2 * X * (G2 (X * ν) * X ^ (3 / 2 : ℝ)) := by rw [g2]; ring
          _ = _ := by ring)
  have v := integral_add (j1.const_mul (6 * g * X * a ^ (7 / 2 : ℝ)))
    (j2.const_mul (10 * g * b ^ 2 * E ^ 2 * X * X ^ (3 / 2 : ℝ)))
  simp only [Pi.add_apply] at v hn
  rw [v, integral_const_mul, integral_const_mul, Real.norm_eq_abs] at hn
  have m1 := mul_le_mul_of_nonneg_left l1 (by positivity : 0 ≤ 6 * g * X * a ^ (7 / 2 : ℝ))
  have m2 := mul_le_mul_of_nonneg_left l2 (by positivity : 0 ≤ 10 * g * b ^ 2 * E ^ 2 * X * X ^ (3 / 2 : ℝ))
  have t1 : a ^ (7 / 2 : ℝ) * a⁻¹ = b ^ (5 / 2 : ℝ) * E ^ (5 / 2 : ℝ) := by
    rw [← Real.rpow_neg_one a, ← Real.rpow_add a0, ha, ← Real.mul_rpow hb.le hE.le]; norm_num
  have t2 : X * (X ^ (3 / 2 : ℝ) * X⁻¹) = X ^ (3 / 2 : ℝ) := by field_simp
  have hB : |∫ ν, 4 * X * ((1 + ν * X) ^ 5)⁻¹ ∂(muN N) - 1| ≤ 4 * N ^ 4 * X ^ 4 := by
    rw [abs_le]; constructor
    · linarith
    · have : 0 ≤ 4 * N ^ 4 * X ^ 4 := by positivity
      linarith
  refine (abs_add_le _ _).trans (add_le_add (hn.trans ((add_le_add m1 m2).trans (le_of_eq ?_))) hB)
  calc _ = 6 * g * X * (a ^ (7 / 2 : ℝ) * a⁻¹) * (4 + ∫ u in Ioi 0, G1 u)
        + 10 * g * b ^ 2 * E ^ 2 * (X * (X ^ (3 / 2 : ℝ) * X⁻¹)) * (4 + ∫ u in Ioi 0, G2 u) := by ring
    _ = _ := by rw [t1, t2]; ring

/-- **Lemma 0**: `HR` is a `Profile`, with the decay `E⁻¹X⁻⁴` and the exponents `(5/2,1)`, `(2,3/2)`, `(0,4)`. -/
theorem profile_HR (hN : 0 < N) (hg : 0 < g) (hb : 0 < b) (hG : g * (N / 3) ^ (-(7 / 2) : ℝ) ≤ 1) :
    Profile (HR N g b) (2 * g * b ^ 2 * ∫ ν, ν ^ (-(3 / 2) : ℝ) ∂(muN N)) ∧
    (∃ K, 0 ≤ K ∧ ∀ h, |HR N g b h| ≤ K * Real.exp (-1 * h.1 + -4 * h.2)) ∧
    ∃ K, 0 ≤ K ∧ ∀ h, |HR N g b h - 1 + 2 * g * b ^ 2 * (∫ ν, ν ^ (-(3 / 2) : ℝ) ∂(muN N)) * Real.exp (2 * h.1 + 1 * h.2)|
      ≤ ∑ e ∈ ({(5 / 2, 1), (2, 3 / 2), (0, 4)} : Finset (ℝ × ℝ)), K * Real.exp (e.1 * h.1 + e.2 * h.2) := by
  have good := (flat_muN hN).good hg hG
  have nonneg : ∀ h, 0 ≤ HR N g b h := fun h => by
    refine integral_nonneg_of_ae ?_
    filter_upwards [good] with ν hν
    obtain ⟨w0, -⟩ := wb_bounds hg hb hν.2.1 (Real.exp_pos h.1) hν.2.2
    have := (B_facts hν.2.1 (Real.exp_pos h.2)).1
    exact mul_nonneg (by positivity) w0.le
  have D : ∃ K, 0 ≤ K ∧ ∀ h, |HR N g b h| ≤ K * Real.exp (-1 * h.1 + -4 * h.2) := by
    have pI : 0 ≤ ∫ ν, ν ^ (-(5 / 2) : ℝ) ∂(muN N) := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [good] with ν hν using (Real.rpow_pos_of_pos hν.2.1 _).le
    refine ⟨4 / (g * b) * ∫ ν, ν ^ (-(5 / 2) : ℝ) ∂(muN N), by positivity, fun h => ?_⟩
    rw [abs_of_nonneg (nonneg h)]
    have e1 : Real.exp (-1 * h.1 + -4 * h.2) = (Real.exp h.1)⁻¹ * (Real.exp h.2 ^ 4)⁻¹ := by
      rw [Real.exp_add, ← Real.exp_neg, ← Real.exp_nat_mul, ← Real.exp_neg]
      congr 2 <;> push_cast <;> ring
    rw [e1]
    exact hr_decay hN hg hb hG (Real.exp_pos _) (Real.exp_pos _)
  have L : ∃ K, 0 ≤ K ∧ ∀ h, |HR N g b h - 1 + 2 * g * b ^ 2 * (∫ ν, ν ^ (-(3 / 2) : ℝ) ∂(muN N)) * Real.exp (2 * h.1 + 1 * h.2)|
      ≤ ∑ e ∈ ({(5 / 2, 1), (2, 3 / 2), (0, 4)} : Finset (ℝ × ℝ)), K * Real.exp (e.1 * h.1 + e.2 * h.2) := by
    have c1 : 0 ≤ ∫ u in Ioi 0, G1 u := setIntegral_nonneg measurableSet_Ioi fun u hu => G1_facts.1 u hu
    have c2 : 0 ≤ ∫ u in Ioi 0, G2 u := setIntegral_nonneg measurableSet_Ioi fun u hu => G2_facts.1 u hu
    set k1 := 6 * g * b ^ (5 / 2 : ℝ) * (4 + ∫ u in Ioi 0, G1 u)
    set k2 := 10 * g * b ^ 2 * (4 + ∫ u in Ioi 0, G2 u)
    have p1 : 0 ≤ k1 := by positivity
    have p2 : 0 ≤ k2 := by positivity
    have p3 : 0 ≤ 4 * N ^ 4 := by positivity
    refine ⟨k1 + k2 + 4 * N ^ 4, by positivity, fun h => ?_⟩
    rw [Finset.sum_insert (by norm_num), Finset.sum_insert (by norm_num), Finset.sum_singleton]
    set E := Real.exp h.1 with hE
    set X := Real.exp h.2 with hX
    have x1 : Real.exp (5 / 2 * h.1 + 1 * h.2) = E ^ (5 / 2 : ℝ) * X := by
      rw [Real.exp_add, hE, hX, ← Real.exp_mul]; congr 2 <;> ring
    have x3 : Real.exp (2 * h.1 + 3 / 2 * h.2) = E ^ 2 * X ^ (3 / 2 : ℝ) := by
      rw [Real.exp_add, hE, hX, ← Real.exp_nat_mul, ← Real.exp_mul]; congr 2 <;> push_cast <;> ring
    have x4 : Real.exp (0 * h.1 + 4 * h.2) = X ^ 4 := by
      rw [hX, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    have x5 : Real.exp (2 * h.1 + 1 * h.2) = E ^ 2 * X := by
      rw [Real.exp_add, hE, hX, ← Real.exp_nat_mul]; congr 2 <;> push_cast <;> ring
    simp only [x1, x3, x4, x5]
    refine (hr_low hN hg hb hG (Real.exp_pos h.1) (Real.exp_pos h.2)).trans ?_
    have q1 : 0 ≤ E ^ (5 / 2 : ℝ) * X := by positivity
    have q3 : 0 ≤ E ^ 2 * X ^ (3 / 2 : ℝ) := by positivity
    have q4 : 0 ≤ X ^ 4 := by positivity
    have r1 := mul_le_mul_of_nonneg_right (by linarith : k1 ≤ k1 + k2 + 4 * N ^ 4) q1
    have r2 := mul_le_mul_of_nonneg_right (by linarith : k2 ≤ k1 + k2 + 4 * N ^ 4) q3
    have r3 := mul_le_mul_of_nonneg_right (by linarith : 4 * N ^ 4 ≤ k1 + k2 + 4 * N ^ 4) q4
    linarith
  refine ⟨⟨?_, ?_, ?_, ?_⟩, D, L⟩
  · have m : Measurable fun p : (ℝ × ℝ) × ℝ =>
        4 * Real.exp p.1.2 * ((1 + p.2 * Real.exp p.1.2) ^ 5)⁻¹ * wb g b p.2 (Real.exp p.1.1) := by
      unfold wb; fun_prop
    exact (m.stronglyMeasurable.integral_prod_right' (ν := muN N)).measurable
  · intro h
    rw [abs_of_nonneg (nonneg h)]
    refine le_trans ?_ (block_sum hN (Real.exp_pos h.2)).2.1
    refine integral_mono_ae (hr_int hN hg hb hG (Real.exp_pos _) (Real.exp_pos _)) (block_sum hN (Real.exp_pos _)).1 ?_
    filter_upwards [good] with ν hν
    obtain ⟨w0, w1, -⟩ := wb_bounds hg hb hν.2.1 (Real.exp_pos h.1) hν.2.2
    have := (B_facts hν.2.1 (Real.exp_pos h.2)).1
    exact mul_le_of_le_one_right (by positivity) w1
  · obtain ⟨K, hK, hD⟩ := D
    refine ⟨K, 4, hK, by norm_num, fun h => (hD h).trans ?_⟩
    have : 0 ≤ K * Real.exp (-1 * h.1 + 0 * h.2) := by positivity
    linarith
  · obtain ⟨K, hK, hL⟩ := L
    refine ⟨_, K, hK, ?_, hL⟩
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> norm_num

end QGRf

#print axioms QGRf.profile_HR
