import QGRfURep

/-! # Lemma 4, positivity: the bad regions `B1`, `B2` and the lower bound (4.1) -/

open MeasureTheory Filter Topology Set

set_option maxHeartbeats 1000000

namespace QGRf

/-- `Im Fk` -/
noncomputable def fk (b s : ℝ) (k : ℕ) (ω : (ℝ × ℝ) × ℝ) : ℝ :=
  Real.exp ω.1.2 * Ps (ω.1.1 * s * Real.exp ω.1.2) ω.2 k * (Wf b s ω.1.1 ω.2).im

def GG (s : ℝ) : Set ((ℝ × ℝ) × ℝ) := {ω | 13 ≤ ω.1.1 * s * Real.exp ω.1.2 ∧ -128 ≤ ω.2}
def BB (s : ℝ) : Set ((ℝ × ℝ) × ℝ) := {ω | 13 ≤ ω.1.1 * s * Real.exp ω.1.2 ∧ ω.2 < -128}
def LL (s : ℝ) : Set ((ℝ × ℝ) × ℝ) := {ω | ω.1.1 * s * Real.exp ω.1.2 < 13}

noncomputable def JJ (N b s : ℝ) (k : ℕ) : ℝ := ∫ ω, (GG s).indicator (fk b s k) ω ∂(Om N)

lemma pm (s : ℝ) : Measurable fun ω : (ℝ × ℝ) × ℝ => ω.1.1 * s * Real.exp ω.1.2 := by fun_prop
lemma GG_m (s : ℝ) : MeasurableSet (GG s) :=
  (measurableSet_le measurable_const (pm s)).inter (measurableSet_le measurable_const measurable_snd)
lemma BB_m (s : ℝ) : MeasurableSet (BB s) :=
  (measurableSet_le measurable_const (pm s)).inter (measurableSet_lt measurable_snd measurable_const)
lemma LL_m (s : ℝ) : MeasurableSet (LL s) := measurableSet_lt (pm s) measurable_const

lemma fk_im (b s : ℝ) (k : ℕ) (ω : (ℝ × ℝ) × ℝ) : (Fk b s k ω).im = fk b s k ω := by
  rw [Fk, Complex.im_ofReal_mul, fk]

lemma fk_meas (b s : ℝ) (k : ℕ) : Measurable (fk b s k) := by
  have : fk b s k = fun ω => (Fk b s k ω).im := by funext ω; exact (fk_im b s k ω).symm
  rw [this]; exact Complex.measurable_im.comp (Fk_meas b s k)

variable {N b s : ℝ}

lemma fk_int (hN : 6 ≤ N) (hb : 0 < b) (hs : 0 < s) (k : ℕ) : Integrable (fk b s k) (Om N) := by
  obtain ⟨C, -, h⟩ := Fk_int
  refine (h N b s hN hb hs k).1.norm.mono' (fk_meas b s k).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  rw [← fk_im]; exact Complex.abs_im_le_norm _

lemma W_im (hN : 6 ≤ N) {ν : ℝ} (hν : N / 3 ≤ ν) (hb : 0 < b) (hs : 0 < s) (κ : ℝ) : 0 ≤ (Wf b s ν κ).im := by
  obtain ⟨c0, c1⟩ := cn_facts hN hν
  have hν0 : 0 < ν := by linarith
  exact wi_nonneg c0 c1 (by positivity)

lemma GG_nonneg (hN : 6 ≤ N) (hb : 0 < b) (hs : 0 < s) (k : ℕ) {ω : (ℝ × ℝ) × ℝ} (hω : N / 3 ≤ ω.1.1) :
    0 ≤ (GG s).indicator (fk b s k) ω := by
  refine indicator_apply_nonneg fun h => ?_
  exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (ps_pos h.1 h.2 k)) (W_im hN hω hb hs _)

/-- **Step 1**: `B1 ≤ J/4`. -/
theorem B1_le (hN : 6 ≤ N) (hb : 0 < b) (hs : 0 < s) (k : ℕ) :
    ∫ ω, |(BB s).indicator (fk b s k) ω| ∂(Om N) ≤ 1 / 4 * JJ N b s k := by
  have hN0 : 0 < N := by linarith
  have i1 : Integrable (fun ω => |(BB s).indicator (fk b s k) ω|) (((muN N).prod Gm).prod Gm) :=
    ((fk_int hN hb hs k).indicator (BB_m s)).abs
  have i2 : Integrable ((GG s).indicator (fk b s k)) (((muN N).prod Gm).prod Gm) :=
    (fk_int hN hb hs k).indicator (GG_m s)
  rw [JJ, Om, integral_prod _ i1, integral_prod _ i2, ← integral_const_mul]
  refine integral_mono_ae i1.integral_prod_left (i2.integral_prod_left.const_mul _) ?_
  have hae : ∀ᵐ q ∂((muN N).prod Gm), N / 3 ≤ q.1 := Measure.quasiMeasurePreserving_fst.ae (muN_ae hN0)
  filter_upwards [hae, i2.prod_right_ae] with q hq hi2
  obtain ⟨ν, h⟩ := q
  have hq' : N / 3 ≤ ν := hq
  have hν0 : 0 < ν := by linarith
  obtain ⟨c0, c1⟩ := cn_facts hN hq'
  try simp only
  by_cases hp : 13 ≤ ν * s * Real.exp h
  · set φ : ℝ → ℝ := fun κ => (Wf b s ν κ).im with hφ
    have φ0 : ∀ κ, 0 ≤ φ κ := fun κ => W_im hN hq' hb hs κ
    have φB : ∀ κ, |φ κ| ≤ 10 / 9 := fun κ => (Complex.abs_im_le_norm _).trans (Wf_le hN hq' hb hs κ)
    have φm : Measurable φ := by
      have m0 : Measurable fun κ : ℝ => ((ν, κ) : ℝ × ℝ) := by fun_prop
      have h1 := (Wf_meas b s).comp m0
      simp only [Function.comp_def] at h1
      have h2 := Complex.measurable_im.comp h1
      simp only [Function.comp_def] at h2
      exact h2
    have φi : Integrable φ Gm := Integrable.of_bound φm.aestronglyMeasurable _ (Eventually.of_forall φB)
    have T := tail_box φm φB φ0 (fun κ κ' hκ => by
      have := wi_scale c0 c1 (Y := b * ν * s * Real.exp κ) (by positivity) (L := Real.exp (κ' - κ))
        (Real.one_le_exp (by linarith))
      rw [show Real.exp (κ' - κ) * (b * ν * s * Real.exp κ) = b * ν * s * (Real.exp (κ' - κ) * Real.exp κ) by ring,
        ← Real.exp_add, sub_add_cancel] at this
      show (Wf b s ν κ).im ≤ 2 * Real.exp (κ' - κ) * (Wf b s ν κ').im
      unfold Wf; exact this)
    have t0 := tau_nonneg hp k
    set t := tau (ν * s * Real.exp h) k with ht
    set E := Real.exp h with hE
    have E0 : 0 < E := Real.exp_pos h
    have ti : Integrable ((Iio (-128 : ℝ)).indicator fun κ => φ κ * Real.exp |κ / 32|) Gm := by
      refine (ea_int.const_mul (10 / 9)).mono' ((φm.mul (by fun_prop)).indicator measurableSet_Iio).aestronglyMeasurable
        (Eventually.of_forall fun κ => (norm_indicator_le_norm_self _ _).trans ?_)
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      have := ek_le κ (m := 0) (by norm_num)
      rw [zero_mul, Real.exp_zero, mul_one] at this
      exact mul_le_mul (φB κ) this (Real.exp_pos _).le (by norm_num)
    have u1 : ∫ κ, |(BB s).indicator (fk b s k) ((ν, h), κ)| ∂Gm ≤
        E * (1701 * t) * ∫ κ, (Iio (-128 : ℝ)).indicator (fun κ => φ κ * Real.exp |κ / 32|) κ ∂Gm := by
      rw [← integral_const_mul]
      refine integral_mono_of_nonneg (Eventually.of_forall fun κ => abs_nonneg _) (ti.const_mul _)
        (Eventually.of_forall fun κ => ?_)
      by_cases hκ : κ < -128
      · have m1 : ((ν, h), κ) ∈ BB s := ⟨hp, hκ⟩
        have m2 : κ ∈ Iio (-128 : ℝ) := hκ
        simp only [indicator_of_mem m1, indicator_of_mem m2]
        show |E * Ps (ν * s * E) κ k * φ κ| ≤ _
        rw [abs_mul, abs_mul, abs_of_pos E0, abs_of_nonneg (φ0 κ)]
        have := ps_up hp κ k
        calc _ ≤ E * (1701 * Real.exp |κ / 32| * t) * φ κ := by have := φ0 κ; gcongr
          _ = _ := by ring
      · have m1 : ((ν, h), κ) ∉ BB s := fun hh => hκ hh.2
        have m2 : κ ∉ Iio (-128 : ℝ) := hκ
        simp only [indicator_of_notMem m1, indicator_of_notMem m2]; simp
    have u2 : E * (30 * t) * ∫ κ, (Icc (0 : ℝ) 1).indicator φ κ ∂Gm ≤ ∫ κ, (GG s).indicator (fk b s k) ((ν, h), κ) ∂Gm := by
      rw [← integral_const_mul]
      refine integral_mono ((φi.indicator measurableSet_Icc).const_mul _) hi2 fun κ => ?_
      by_cases hκ : κ ∈ Icc (0 : ℝ) 1
      · have m1 : ((ν, h), κ) ∈ GG s := ⟨hp, by show (-128 : ℝ) ≤ κ; linarith [hκ.1]⟩
        simp only [indicator_of_mem m1, indicator_of_mem hκ]
        show _ ≤ E * Ps (ν * s * E) κ k * φ κ
        have := ps_30 hp hκ.1 hκ.2 k
        have := φ0 κ
        gcongr
      · simp only [indicator_of_notMem hκ, mul_zero]
        exact GG_nonneg hN hb hs k (ω := ((ν, h), κ)) hq'
    have m0 : 0 ≤ ∫ κ, (Icc (0 : ℝ) 1).indicator φ κ ∂Gm := integral_nonneg fun κ => indicator_nonneg (fun x _ => φ0 x) κ
    have Et : 0 ≤ E * t := by positivity
    calc _ ≤ _ := u1
      _ ≤ E * (1701 * t) * (1 / 1000 * ∫ κ, (Icc (0 : ℝ) 1).indicator φ κ ∂Gm) := by gcongr
      _ ≤ 1 / 4 * (E * (30 * t) * ∫ κ, (Icc (0 : ℝ) 1).indicator φ κ ∂Gm) := by nlinarith [mul_nonneg Et m0]
      _ ≤ _ := by linarith
  · have m1 : ∀ κ, ((ν, h), κ) ∉ BB s := fun κ hh => hp hh.1
    have m2 : ∀ κ, ((ν, h), κ) ∉ GG s := fun κ hh => hp hh.1
    simp only [indicator_of_notMem (m1 _), indicator_of_notMem (m2 _)]; simp

lemma cn_sqrt {ν : ℝ} (hν : 0 < ν) : cn ν = (√ν ^ 7)⁻¹ := by
  rw [cn, Real.rpow_neg hν.le, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hν.le]; norm_num

/-- **Step 2**: `B2` is small. -/
theorem B2_le : ∃ C : ℝ, 0 < C ∧ ∀ N b s : ℝ, 6 ≤ N → 0 < b → 0 < s → ∀ k,
    ∫ ω, |(LL s).indicator (fk b s k) ω| ∂(Om N) ≤
      C * b ^ 8 * √s ^ 5 * (4 / 5) ^ k * ((1 + N * s) ^ 8 * √(1 + N * s))⁻¹ := by
  have g1 := cB_nonneg
  have g2 := cG_nonneg
  obtain ⟨A0, hA0⟩ : ∃ A0 : ℝ, A0 = 10 ^ 7 * (13 / 10) * (13 ^ 4 * 4 * 40 ^ 9 * 14 ^ 2) := ⟨_, rfl⟩
  have A00 : 0 < A0 := by rw [hA0]; norm_num
  refine ⟨A0 * (cB * cG ^ 2) + 1, by positivity, fun N b s hN hb hs k => ?_⟩
  have hN0 : 0 < N := by linarith
  obtain ⟨q, hq⟩ : ∃ q, q = 1 + N * s := ⟨_, rfl⟩
  have q1 : 1 ≤ q := by rw [hq]; nlinarith [mul_pos hN0 hs]
  have q0 : 0 < q := by linarith
  have sq0 : 0 < √q := Real.sqrt_pos.2 q0
  have ss0 : 0 < √s := Real.sqrt_pos.2 hs
  rw [← hq]
  have hm : AEStronglyMeasurable ((LL s).indicator (fk b s k)) (Om N) :=
    ((fk_meas b s k).indicator (LL_m s)).aestronglyMeasurable
  have key := (dom1 (E := ℝ) hN0 hm (A := A0 * b ^ 8 * √s ^ 7 * (4 / 5) ^ k * (q ^ 8 * √q)⁻¹) (a := s)
    (by positivity) hs (fun ν h κ hν => by
      have hν0 : 0 < ν := by linarith
      by_cases hp : ν * s * Real.exp h < 13
      swap
      · rw [indicator_of_notMem (show ((ν, h), κ) ∉ LL s from hp), norm_zero]
        have := (ea_pos h).le; have := (ea_pos κ).le; positivity
      rw [indicator_of_mem (show ((ν, h), κ) ∈ LL s from hp)]
      show ‖Real.exp h * Ps (ν * s * Real.exp h) κ k * (Wf b s ν κ).im‖ ≤ _
      obtain ⟨c0, c1⟩ := cn_facts hN hν
      have E0 := Real.exp_pos h
      have w0 := W_im hN hν hb hs κ
      have a1 := psi_low (by positivity) hp.le κ k
      have a2 : (Wf b s ν κ).im ≤ 13 / 10 * (cn ν * (b * ν * s * Real.exp κ)) * (b * ν * s * Real.exp κ) ^ 7 :=
        (wi_facts c0 c1 (by positivity)).2.1
      obtain ⟨u, hu⟩ : ∃ u, u = s * ν := ⟨_, rfl⟩
      have u0 : 0 < u := by rw [hu]; positivity
      have rν : 0 < √ν := Real.sqrt_pos.2 hν0
      have ru : √u = √s * √ν := by rw [hu, Real.sqrt_mul hs.le]
      have eν : √ν ^ 2 = ν := Real.sq_sqrt hν0.le
      have es : √s ^ 2 = s := Real.sq_sqrt hs.le
      have eu : √u ^ 2 = u := Real.sq_sqrt u0.le
      have a3 : cn ν * (b * ν * s * Real.exp κ) * (b * ν * s * Real.exp κ) ^ 7 =
          b ^ 8 * √s ^ 7 * (u ^ 4 * √u) * Real.exp (8 * κ) := by
        rw [show Real.exp (8 * κ) = Real.exp κ ^ 8 by rw [← Real.exp_nat_mul]; norm_num, cn_sqrt hν0,
          show u ^ 4 * √u = √u ^ 9 by rw [← eu]; simp only [Real.sqrt_sq (Real.sqrt_nonneg u)]; ring, ru]
        generalize Real.exp κ = L
        have hν' : ν = √ν ^ 2 := eν.symm
        have hs' : s = √s ^ 2 := es.symm
        generalize hr : √ν = r at *
        generalize ht : √s = t at *
        subst hν' hs'
        field_simp
      obtain ⟨M, hM⟩ : ∃ M, M = Real.exp |h| := ⟨_, rfl⟩
      have M1 : 1 ≤ M := by rw [hM]; exact Real.one_le_exp (abs_nonneg h)
      have uM : u ≤ 13 * M := by
        have : u = ν * s * Real.exp h * Real.exp (-h) := by
          rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, hu]; ring
        rw [this, hM]
        exact mul_le_mul hp.le (Real.exp_le_exp.2 (neg_le_abs h)) (Real.exp_pos _).le (by norm_num)
      have ruM : √u ≤ 4 * M := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
      have qM : q ≤ 40 * M := by
        have : N * s ≤ 3 * u := by rw [hu]; nlinarith
        rw [hq]; linarith
      have rq : √q ≤ 40 * M := (Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩ : √q ≤ q).trans qM
      have big : (u ^ 4 * √u) * (q ^ 8 * √q) * (1 + u) ^ 2 ≤ 13 ^ 4 * 4 * 40 ^ 9 * 14 ^ 2 * M ^ 16 := by
        calc _ ≤ ((13 * M) ^ 4 * (4 * M)) * ((40 * M) ^ 8 * (40 * M)) * (14 * M) ^ 2 := by
              have := Real.sqrt_nonneg u
              gcongr; linarith
          _ = _ := by ring
      have big2 : u ^ 4 * √u ≤ 13 ^ 4 * 4 * 40 ^ 9 * 14 ^ 2 * M ^ 16 * ((q ^ 8 * √q)⁻¹ * ((1 + u) ^ 2)⁻¹) := by
        rw [← mul_inv, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
        calc _ = _ := by ring
          _ ≤ _ := big
      have b1 : Real.exp h * M ^ 16 ≤ ea h := by
        have := eh_le h (m := 16) (by norm_num)
        rw [show (16 : ℝ) * |h| = ((16 : ℕ) : ℝ) * |h| by norm_num, Real.exp_nat_mul, ← hM] at this; exact this
      have b2 : Real.exp |κ / 32| * Real.exp (8 * κ) ≤ ea κ :=
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [le_abs_self κ])) (Real.exp_pos _).le).trans
          (ek_le κ (m := 8) (by norm_num))
      rw [norm_mul, norm_mul, Real.norm_of_nonneg E0.le, Real.norm_of_nonneg w0, Real.norm_eq_abs]
      rw [mul_assoc (13 / 10 : ℝ), a3] at a2
      calc _ ≤ Real.exp h * (10 ^ 7 * Real.exp |κ / 32| * (4 / 5) ^ k) * (13 / 10 * (b ^ 8 * √s ^ 7 *
              (13 ^ 4 * 4 * 40 ^ 9 * 14 ^ 2 * M ^ 16 * ((q ^ 8 * √q)⁻¹ * ((1 + u) ^ 2)⁻¹)) * Real.exp (8 * κ))) := by
            gcongr
            exact a2.trans (by gcongr)
        _ = A0 * b ^ 8 * √s ^ 7 * (4 / 5) ^ k * (q ^ 8 * √q)⁻¹ * ((1 + u) ^ 2)⁻¹ *
              ((Real.exp h * M ^ 16) * (Real.exp |κ / 32| * Real.exp (8 * κ))) := by rw [hA0]; ring
        _ ≤ _ := by
            rw [← hu]
            have := (ea_pos h).le
            gcongr)).2
  simp only [Real.norm_eq_abs] at key
  refine key.trans ?_
  have es : √s ^ 7 * s⁻¹ = √s ^ 5 := by
    have : s = √s ^ 2 := (Real.sq_sqrt hs.le).symm
    generalize √s = t at *
    subst this; field_simp
  calc _ = A0 * (cB * cG ^ 2) * b ^ 8 * (√s ^ 7 * s⁻¹) * (4 / 5) ^ k * (q ^ 8 * √q)⁻¹ := by ring
    _ ≤ _ := by rw [es]; gcongr; linarith

end QGRf

#print axioms QGRf.B1_le
#print axioms QGRf.B2_le
