import QGRfULow
import QGRfUCrit

/-! # Lemma 4, Step 5: `|D_k|² ≤ I_k E_k` with `s⁷ Σ m_k E_k ≤ C N^{-1/2}` -/

open MeasureTheory Filter Topology Set

set_option maxHeartbeats 1000000

namespace QGRf

lemma mom_bd (k : ℕ) : mom (2 * k) 0 ≤ 96 / ((k : ℝ) + 1) ^ 4 := by
  have d : ∀ (n : ℕ) (x : ℝ), HasDerivAt (fun x : ℝ => x ^ (n + 1) / ((n : ℝ) + 1)) (x ^ n) x := fun n x => by
    have h := (hasDerivAt_pow (n + 1) x).div_const ((n : ℝ) + 1)
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    have e : ((n + 1 : ℕ) : ℝ) * x ^ (n + 1 - 1) / ((n : ℝ) + 1) = x ^ n := by
      rw [Nat.add_sub_cancel]; push_cast; field_simp
    rw [e] at h; exact h
  have D : ∀ x : ℝ, HasDerivAt (fun x : ℝ => x ^ (2 * k + 1) / (((2 * k : ℕ) : ℝ) + 1) - 3 * (x ^ (2 * k + 2 + 1) / (((2 * k + 2 : ℕ) : ℝ) + 1))
      + 3 * (x ^ (2 * k + 4 + 1) / (((2 * k + 4 : ℕ) : ℝ) + 1)) - x ^ (2 * k + 6 + 1) / (((2 * k + 6 : ℕ) : ℝ) + 1))
      ((1 - x ^ 2) ^ 3 * (x ^ (2 * k) * G 0 x)) x := fun x => by
    have h := (((d (2 * k) x).sub ((d (2 * k + 2) x).const_mul 3)).add ((d (2 * k + 4) x).const_mul 3)).sub (d (2 * k + 6) x)
    have e : x ^ (2 * k) - 3 * x ^ (2 * k + 2) + 3 * x ^ (2 * k + 4) - x ^ (2 * k + 6) = (1 - x ^ 2) ^ 3 * (x ^ (2 * k) * G 0 x) := by
      simp only [G]; ring
    rw [e] at h; exact h
  rw [mom, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => D x) (mom_int (2 * k) 0)]
  have o : ∀ m : ℕ, (-1 : ℝ) ^ (2 * k + 2 * m + 1) = -1 := fun m => Odd.neg_one_pow ⟨k + m, by ring⟩
  have o0 := o 0; have o1 := o 1; have o2 := o 2; have o3 := o 3
  norm_num at o0 o1 o2 o3
  simp only [one_pow, o0, o1, o2, o3]
  push_cast
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = k := ⟨_, rfl⟩
  have y0 : 0 ≤ y := by rw [hy]; positivity
  rw [← hy]
  have e : (1 / (2 * y + 1) - 3 * (1 / (2 * y + 2 + 1)) + 3 * (1 / (2 * y + 4 + 1)) - 1 / (2 * y + 6 + 1) -
      (-1 / (2 * y + 1) - 3 * (-1 / (2 * y + 2 + 1)) + 3 * (-1 / (2 * y + 4 + 1)) - -1 / (2 * y + 6 + 1))) =
      96 / ((2 * y + 1) * (2 * y + 3) * (2 * y + 5) * (2 * y + 7)) := by
    have h1 : 2 * y + 1 ≠ 0 := by positivity
    have h2 : 2 * y + 2 + 1 ≠ 0 := by positivity
    have h3 : 2 * y + 4 + 1 ≠ 0 := by positivity
    have h4 : 2 * y + 6 + 1 ≠ 0 := by positivity
    have h5 : 2 * y + 3 ≠ 0 := by positivity
    have h6 : 2 * y + 5 ≠ 0 := by positivity
    have h7 : 2 * y + 7 ≠ 0 := by positivity
    field_simp; ring
  rw [e]
  refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
  calc (y + 1) ^ 4 = (y + 1) * (y + 1) * (y + 1) * (y + 1) := by ring
    _ ≤ _ := by gcongr <;> linarith

/-- integrand of `A_k` -/
noncomputable def ak (b s : ℝ) (k : ℕ) (ω : (ℝ × ℝ) × ℝ) : ℝ :=
  Real.exp ω.1.2 * |Ps (ω.1.1 * s * Real.exp ω.1.2) ω.2 k| * (2 / (cn ω.1.1 * (b * ω.1.1 * s * Real.exp ω.2)))

lemma ak_meas (b s : ℝ) (k : ℕ) : Measurable (ak b s k) := by
  have m0 : Measurable fun ω : (ℝ × ℝ) × ℝ => Real.exp ω.1.2 := by fun_prop
  have m1 : Measurable fun ω : (ℝ × ℝ) × ℝ => 2 / (cn ω.1.1 * (b * ω.1.1 * s * Real.exp ω.2)) := by unfold cn; fun_prop
  have m2 := continuous_abs.measurable.comp (Ps_meas3 s k)
  simp only [Function.comp_def] at m2
  have h := Measurable.mul (Measurable.mul m0 m2) m1
  try simp only [Pi.mul_apply] at h
  unfold ak; exact h

variable {N b s : ℝ}

lemma ak_dom (hN : 6 ≤ N) (hb : 0 < b) (hs : 0 < s) {F : (ℝ × ℝ) × ℝ → ℝ} (hF : Measurable F) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ ν h κ : ℝ, 0 < ν → |F ((ν, h), κ)| ≤ B * (Real.exp h * (Real.exp |κ / 32| * ((ν * s * Real.exp h) ^ 4)⁻¹) *
      (2 / (cn ν * (b * ν * s * Real.exp κ))))) :
    Integrable F (Om N) ∧ ∫ ω, |F ω| ∂(Om N) ≤ B * (20 * cG ^ 2) / (b * s ^ 5 * √N) := by
  have hN0 : 0 < N := by linarith
  have i0 : Integrable (fun ν : ℝ => ν ^ (-(3 / 2) : ℝ)) (muN N) := (flat_muN hN0).rpow_int (by norm_num)
  obtain ⟨h1, h2⟩ := dom (E := ℝ) hN0 hF.aestronglyMeasurable (i0.const_mul (B * (2 / (b * s ^ 5)))) (fun ν h' κ hν => by
    have hν0 : 0 < ν := by linarith
    refine (h ν h' κ hν0).trans ?_
    have b1 : Real.exp h' * (Real.exp h' ^ 4)⁻¹ ≤ ea h' := by
      rw [← Real.exp_nat_mul, ← Real.exp_neg, ← Real.exp_add, ea]; apply Real.exp_le_exp.2
      push_cast; nlinarith [neg_abs_le h', abs_nonneg h']
    have b2 : Real.exp |κ / 32| * (Real.exp κ)⁻¹ ≤ ea κ := by
      refine le_trans ?_ (ek_le κ (m := 1) (by norm_num))
      rw [← Real.exp_neg]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [neg_abs_le κ])) (Real.exp_pos _).le
    have e : B * (Real.exp h' * (Real.exp |κ / 32| * ((ν * s * Real.exp h') ^ 4)⁻¹) * (2 / (cn ν * (b * ν * s * Real.exp κ))))
        = B * (2 / (b * s ^ 5)) * ν ^ (-(3 / 2) : ℝ) * ((Real.exp h' * (Real.exp h' ^ 4)⁻¹) * (Real.exp |κ / 32| * (Real.exp κ)⁻¹)) := by
      have r : ν ^ (-(3 / 2) : ℝ) = (√ν ^ 3)⁻¹ := by
        rw [Real.rpow_neg hν0.le, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hν0.le]; norm_num
      rw [r, cn_sqrt hν0]
      have rν : 0 < √ν := Real.sqrt_pos.2 hν0
      have hν' : ν = √ν ^ 2 := (Real.sq_sqrt hν0.le).symm
      have E1 := Real.exp_pos h'
      have E2 := Real.exp_pos κ
      generalize √ν = r at *
      rw [hν']; field_simp
    rw [e]
    have p0 : 0 ≤ B * (2 / (b * s ^ 5)) * ν ^ (-(3 / 2) : ℝ) := by
      have := Real.rpow_pos_of_pos hν0 (-(3 / 2) : ℝ); positivity
    refine mul_le_mul_of_nonneg_left ?_ p0
    exact mul_le_mul b1 b2 (by positivity) (ea_pos _).le)
  refine ⟨h1, ?_⟩
  simp only [Real.norm_eq_abs] at h2
  refine h2.trans ?_
  rw [integral_const_mul]
  have a := (alpha_muN hN0).2
  have rN : 0 < √N := Real.sqrt_pos.2 hN0
  have a2 : (N / 3) ^ (-(1 / 2) : ℝ) ≤ 2 / √N := by
    rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, inv_eq_one_div, div_le_div_iff₀ (Real.sqrt_pos.2 (by positivity)) rN, one_mul]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith
  calc _ ≤ B * (2 / (b * s ^ 5)) * (5 * (2 / √N)) * cG ^ 2 := by
        have : ∫ ν, ν ^ (-(3 / 2) : ℝ) ∂(muN N) ≤ 5 * (2 / √N) := a.trans (by gcongr)
        gcongr
    _ = _ := by field_simp; ring

lemma sum_inv5 {p : ℝ} (hp : 0 < p) (n : ℕ) : ∑ k ∈ Finset.range n, (((k : ℝ) + 1 + p) ^ 5)⁻¹ ≤ (p ^ 4)⁻¹ - (((n : ℝ) + p) ^ 4)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    obtain ⟨a, ha⟩ : ∃ a : ℝ, a = n + p := ⟨_, rfl⟩
    have a0 : 0 < a := by rw [ha]; positivity
    have e1 : (n : ℝ) + 1 + p = a + 1 := by rw [ha]; ring
    have e2 : ((n + 1 : ℕ) : ℝ) + p = a + 1 := by rw [ha]; push_cast; ring
    rw [e1, e2]; rw [← ha] at ih
    have : ((a + 1) ^ 5)⁻¹ ≤ (a ^ 4)⁻¹ - ((a + 1) ^ 4)⁻¹ := by
      rw [inv_sub_inv (by positivity) (by positivity), inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have : a ^ 4 ≤ ((a + 1) ^ 4 - a ^ 4) * (a + 1) := by
        have h3 := pow_pos a0 3; have h2 := pow_pos a0 2; have h4 := pow_pos a0 4
        nlinarith [mul_pos a0 a0]
      have q := pow_pos (by linarith : 0 < a + 1) 4
      nlinarith [mul_le_mul_of_nonneg_left this q.le]
    linarith

/-- the numbers `A_k`: integrable, and their weighted sum is `O(N^{-1/2} b^{-1} s^{-5})` -/
theorem A_sum : ∃ C : ℝ, 0 < C ∧ ∀ N b s : ℝ, 6 ≤ N → 0 < b → 0 < s → (∀ k, Integrable (ak b s k) (Om N)) ∧
    ∀ n : ℕ, ∑ k ∈ Finset.range n, (((k : ℝ) + 1) ^ 4)⁻¹ * ∫ ω, ak b s k ω ∂(Om N) ≤ C / (b * s ^ 5 * √N) := by
  obtain ⟨C0, hC0, hP⟩ := ps_all
  have g2 := cG_nonneg
  refine ⟨C0 * (20 * cG ^ 2) + 1, by positivity, fun N b s hN hb hs => ?_⟩
  have hN0 : 0 < N := by linarith
  have int : ∀ k, Integrable (ak b s k) (Om N) := fun k => by
    refine (ak_dom (B := C0 * ((k : ℝ) + 1) ^ 4) hN hb hs (ak_meas b s k) (by positivity) fun ν h κ hν => ?_).1
    have hp : 0 < ν * s * Real.exp h := by positivity
    have hc : 0 < cn ν := Real.rpow_pos_of_pos hν _
    have E1 := Real.exp_pos κ
    show |Real.exp h * |Ps (ν * s * Real.exp h) κ k| * (2 / (cn ν * (b * ν * s * Real.exp κ)))| ≤ _
    rw [abs_of_nonneg (by positivity)]
    have a := hP _ hp κ k
    have q : ((k : ℝ) + 1) ^ 4 / ((k : ℝ) + 1 + ν * s * Real.exp h) ^ 5 ≤ ((k : ℝ) + 1) ^ 4 * ((ν * s * Real.exp h) ^ 4)⁻¹ := by
      rw [div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) ?_) (by positivity)
      have k0 : (0 : ℝ) ≤ k := k.cast_nonneg
      calc _ ≤ ((k : ℝ) + 1 + ν * s * Real.exp h) ^ 4 := pow_le_pow_left₀ hp.le (by linarith) 4
        _ ≤ _ := pow_le_pow_right₀ (by linarith) (by norm_num)
    calc _ ≤ Real.exp h * (C0 * Real.exp |κ / 32| * (((k : ℝ) + 1) ^ 4 * ((ν * s * Real.exp h) ^ 4)⁻¹)) *
          (2 / (cn ν * (b * ν * s * Real.exp κ))) := by
          gcongr; exact a.trans (by gcongr)
      _ = _ := by ring
  refine ⟨int, fun n => ?_⟩
  have F := ak_dom (B := C0) (F := fun ω => ∑ k ∈ Finset.range n, (((k : ℝ) + 1) ^ 4)⁻¹ * ak b s k ω) hN hb hs
    (Finset.measurable_fun_sum _ fun k _ => (ak_meas b s k).const_mul _) hC0.le (fun ν h κ hν => by
      have hp : 0 < ν * s * Real.exp h := by positivity
      have hc : 0 < cn ν := Real.rpow_pos_of_pos hν _
      have E1 := Real.exp_pos κ
      rw [abs_of_nonneg (Finset.sum_nonneg fun k _ => by unfold ak; positivity)]
      calc _ ≤ ∑ k ∈ Finset.range n, C0 * Real.exp h * Real.exp |κ / 32| * (2 / (cn ν * (b * ν * s * Real.exp κ))) *
            (((k : ℝ) + 1 + ν * s * Real.exp h) ^ 5)⁻¹ := by
            refine Finset.sum_le_sum fun k _ => ?_
            show (((k : ℝ) + 1) ^ 4)⁻¹ * (Real.exp h * |Ps (ν * s * Real.exp h) κ k| * (2 / (cn ν * (b * ν * s * Real.exp κ)))) ≤ _
            calc _ ≤ (((k : ℝ) + 1) ^ 4)⁻¹ * (Real.exp h * (C0 * Real.exp |κ / 32| * (((k : ℝ) + 1) ^ 4 / ((k : ℝ) + 1 + ν * s * Real.exp h) ^ 5)) *
                  (2 / (cn ν * (b * ν * s * Real.exp κ)))) := by gcongr; exact hP _ hp κ k
              _ = _ := by field_simp
        _ = C0 * Real.exp h * Real.exp |κ / 32| * (2 / (cn ν * (b * ν * s * Real.exp κ))) *
            ∑ k ∈ Finset.range n, (((k : ℝ) + 1 + ν * s * Real.exp h) ^ 5)⁻¹ := by rw [Finset.mul_sum]
        _ ≤ C0 * Real.exp h * Real.exp |κ / 32| * (2 / (cn ν * (b * ν * s * Real.exp κ))) * ((ν * s * Real.exp h) ^ 4)⁻¹ := by
            have := sum_inv5 hp n
            have p4 : 0 ≤ (((n : ℝ) + ν * s * Real.exp h) ^ 4)⁻¹ := by positivity
            gcongr; linarith
        _ = _ := by ring)
  have e : ∑ k ∈ Finset.range n, (((k : ℝ) + 1) ^ 4)⁻¹ * ∫ ω, ak b s k ω ∂(Om N) =
      ∫ ω, ∑ k ∈ Finset.range n, (((k : ℝ) + 1) ^ 4)⁻¹ * ak b s k ω ∂(Om N) := by
    rw [integral_finset_sum _ fun k _ => (int k).const_mul _]
    exact Finset.sum_congr rfl fun k _ => (integral_const_mul _ _).symm
  rw [e]
  refine ((le_abs_self _).trans (abs_integral_le_integral_abs.trans F.2)).trans ?_
  gcongr; linarith

/-- the region without a useful sign: `p < 13` or `Y² ≤ 2` -/
def RR (b s : ℝ) : Set ((ℝ × ℝ) × ℝ) :=
  {ω | ω.1.1 * s * Real.exp ω.1.2 < 13} ∪ {ω | (b * ω.1.1 * s * Real.exp ω.2) ^ 2 ≤ 2}

lemma RR_m (b s : ℝ) : MeasurableSet (RR b s) :=
  (measurableSet_lt (pm s) measurable_const).union (measurableSet_le (by fun_prop) measurable_const)

theorem T_le : ∃ C : ℝ, 0 < C ∧ ∀ N b s : ℝ, 6 ≤ N → 0 < b → b ≤ 1 → 0 < s → ∀ k,
    ∫ ω, ‖(RR b s).indicator (Fk b s k) ω‖ ∂(Om N) ≤ C * (b ^ 7)⁻¹ * s⁻¹ * ((1 + N * s) ^ 4 * √(1 + N * s))⁻¹ := by
  obtain ⟨C0, hC0, hP⟩ := ps_all
  have g1 := cB_nonneg
  have g2 := cG_nonneg
  obtain ⟨c1, hc1⟩ : ∃ c1 : ℝ, c1 = 14 ^ 2 * 40 ^ 5 + 9 * 7 ^ 5 := ⟨_, rfl⟩
  have c10 : 0 < c1 := by rw [hc1]; norm_num
  refine ⟨10 / 9 * C0 * c1 * (cB * cG ^ 2) + 1, by positivity, fun N b s hN hb hb1 hs k => ?_⟩
  have hN0 : 0 < N := by linarith
  obtain ⟨q, hq⟩ : ∃ q, q = 1 + N * s := ⟨_, rfl⟩
  have q1 : 1 ≤ q := by rw [hq]; nlinarith [mul_pos hN0 hs]
  have q0 : 0 < q := by linarith
  have rq0 : 0 < √q := Real.sqrt_pos.2 q0
  have rqq : √q ≤ q := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  rw [← hq]
  have key := (dom1 (E := ℂ) hN0 ((Fk_meas b s k).indicator (RR_m b s)).aestronglyMeasurable
    (A := 10 / 9 * C0 * c1 * (b ^ 7)⁻¹ * (q ^ 4 * √q)⁻¹) (a := s) (by positivity) hs (fun ν h κ hν => by
      have hν0 : 0 < ν := by linarith
      by_cases hR : ((ν, h), κ) ∈ RR b s
      swap
      · rw [indicator_of_notMem hR, norm_zero]
        have := (ea_pos h).le; have := (ea_pos κ).le; positivity
      rw [indicator_of_mem hR]
      show ‖((Real.exp h * Ps (ν * s * Real.exp h) κ k : ℝ) : ℂ) * Wf b s ν κ‖ ≤ _
      have E0 := Real.exp_pos h
      obtain ⟨p, hp⟩ : ∃ p, p = ν * s * Real.exp h := ⟨_, rfl⟩
      have p0 : 0 < p := by rw [hp]; positivity
      have a1 := hP p p0 κ k
      have a2 := Wf_le hN hν hb hs κ
      rw [← hp]
      obtain ⟨K, hK⟩ : ∃ K, K = (k : ℝ) + 1 := ⟨_, rfl⟩
      have K1 : 1 ≤ K := by rw [hK]; linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
      rw [← hK] at a1
      obtain ⟨u, hu⟩ : ∃ u, u = s * ν := ⟨_, rfl⟩
      have u0 : 0 < u := by rw [hu]; positivity
      have pu : p = u * Real.exp h := by rw [hp, hu]; ring
      have qu : q ≤ 1 + 3 * u := by rw [hq, hu]; nlinarith
      obtain ⟨M, hM⟩ : ∃ M, M = Real.exp |h| := ⟨_, rfl⟩
      have M1 : 1 ≤ M := by rw [hM]; exact Real.one_le_exp (abs_nonneg h)
      obtain ⟨L, hL⟩ : ∃ L, L = Real.exp |κ| := ⟨_, rfl⟩
      have L1 : 1 ≤ L := by rw [hL]; exact Real.one_le_exp (abs_nonneg κ)
      have hEM : Real.exp h ≤ M := by rw [hM]; exact Real.exp_le_exp.2 (le_abs_self h)
      have hEM2 : 1 ≤ M * Real.exp h := by
        rw [hM, ← Real.exp_add]; exact Real.one_le_exp (by linarith [neg_abs_le h])
      have hEL : 1 ≤ L * Real.exp κ := by
        rw [hL, ← Real.exp_add]; exact Real.one_le_exp (by linarith [neg_abs_le κ])
      have b71 : 1 ≤ (b ^ 7)⁻¹ := (one_le_inv₀ (by positivity)).2 (pow_le_one₀ hb.le hb1)
      have L7 : 1 ≤ L ^ 7 := one_le_pow₀ L1
      have M8 : M ≤ M ^ 8 := le_self_pow₀ M1 (by norm_num)
      have big : Real.exp h * (K ^ 4 / (K + p) ^ 5) * ((1 + u) ^ 2 * (q ^ 4 * √q)) ≤ c1 * (b ^ 7)⁻¹ * (M ^ 8 * L ^ 7) := by
        rcases le_or_gt 13 p with h13 | h13
        · have hY : (b * ν * s * Real.exp κ) ^ 2 ≤ 2 := by
            rcases hR with hR | hR
            · exact absurd hR (not_lt.2 (by show 13 ≤ ν * s * Real.exp h; rw [← hp]; exact h13))
            · exact hR
          have Y2 : b * u * Real.exp κ ≤ 2 := by
            rw [show b * u * Real.exp κ = b * ν * s * Real.exp κ by rw [hu]; ring]; nlinarith
          have Q1 : K ^ 4 / (K + p) ^ 5 ≤ 1 / p := by
            rw [div_le_div_iff₀ (by positivity) p0, one_mul]
            calc K ^ 4 * p ≤ (K + p) ^ 4 * (K + p) := by gcongr <;> linarith
              _ = _ := by ring
          have uM : 1 / u ≤ M := by rw [div_le_iff₀ u0]; nlinarith
          have uL : u ≤ 2 * L / b := by
            rw [le_div_iff₀ hb]
            calc u * b ≤ u * b * (L * Real.exp κ) := le_mul_of_one_le_right (by positivity) hEL
              _ = b * u * Real.exp κ * L := by ring
              _ ≤ 2 * L := by gcongr
          have Lb : 1 ≤ L / b := by rw [le_div_iff₀ hb]; linarith
          have u3 : 1 + u ≤ 3 * (L / b) := by have : u ≤ 2 * (L / b) := by rw [← mul_div_assoc]; exact uL
                                              linarith
          have q7 : q ≤ 7 * (L / b) := by have : u ≤ 2 * (L / b) := by rw [← mul_div_assoc]; exact uL
                                          linarith
          calc _ ≤ Real.exp h * (1 / p) * ((3 * (L / b)) ^ 2 * ((7 * (L / b)) ^ 4 * (7 * (L / b)))) := by
                gcongr; exact rqq.trans q7
            _ = 1 / u * (9 * 7 ^ 5 * (b ^ 7)⁻¹ * L ^ 7) := by rw [pu]; field_simp; norm_num
            _ ≤ M ^ 8 * (9 * 7 ^ 5 * (b ^ 7)⁻¹ * L ^ 7) := by gcongr; exact uM.trans M8
            _ ≤ M ^ 8 * (c1 * (b ^ 7)⁻¹ * L ^ 7) := by gcongr; rw [hc1]; norm_num
            _ = _ := by ring
        · have Q1 : K ^ 4 / (K + p) ^ 5 ≤ 1 := by
            rw [div_le_one (by positivity)]
            calc K ^ 4 ≤ (K + p) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
              _ ≤ _ := pow_le_pow_right₀ (by linarith) (by norm_num)
          have uM : u ≤ 13 * M := by nlinarith
          calc _ ≤ M * 1 * ((14 * M) ^ 2 * ((40 * M) ^ 4 * (40 * M))) := by
                gcongr
                · linarith
                · linarith
                · exact rqq.trans (by linarith)
            _ = 14 ^ 2 * 40 ^ 5 * 1 * (M ^ 8 * 1) := by ring
            _ ≤ c1 * (b ^ 7)⁻¹ * (M ^ 8 * L ^ 7) := by gcongr; rw [hc1]; norm_num
      have big2 : Real.exp h * (K ^ 4 / (K + p) ^ 5) ≤ c1 * (b ^ 7)⁻¹ * (M ^ 8 * L ^ 7) * (((1 + u) ^ 2)⁻¹ * (q ^ 4 * √q)⁻¹) := by
        rw [← mul_inv, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]; exact big
      have m1 : M ^ 8 ≤ ea h := by
        rw [hM, ← Real.exp_nat_mul]; exact ea_mono (by norm_num)
      have m2 : Real.exp |κ / 32| * L ^ 7 ≤ ea κ := by
        rw [hL, ← Real.exp_nat_mul]; exact ek_le κ (m := ((7 : ℕ) : ℝ)) (by norm_num)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos E0, ← hu]
      calc _ ≤ Real.exp h * (C0 * Real.exp |κ / 32| * (K ^ 4 / (K + p) ^ 5)) * (10 / 9) := by gcongr
        _ = 10 / 9 * C0 * Real.exp |κ / 32| * (Real.exp h * (K ^ 4 / (K + p) ^ 5)) := by ring
        _ ≤ 10 / 9 * C0 * Real.exp |κ / 32| * (c1 * (b ^ 7)⁻¹ * (M ^ 8 * L ^ 7) * (((1 + u) ^ 2)⁻¹ * (q ^ 4 * √q)⁻¹)) := by gcongr
        _ = 10 / 9 * C0 * c1 * (b ^ 7)⁻¹ * (q ^ 4 * √q)⁻¹ * ((1 + u) ^ 2)⁻¹ * (M ^ 8 * (Real.exp |κ / 32| * L ^ 7)) := by ring
        _ ≤ _ := by
          have := (ea_pos h).le
          gcongr)).2
  refine key.trans ?_
  calc _ = 10 / 9 * C0 * c1 * (cB * cG ^ 2) * (b ^ 7)⁻¹ * s⁻¹ * (q ^ 4 * √q)⁻¹ := by ring
    _ ≤ _ := by gcongr; linarith

end QGRf

#print axioms QGRf.mom_bd
#print axioms QGRf.A_sum
#print axioms QGRf.T_le
