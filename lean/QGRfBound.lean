import QGRfSqrt

/-! # Size of the damped partial waves, and the inequality `|S_ℓ| ≤ 1` -/

open Set MeasureTheory Filter Topology

namespace QGRf

lemma sq_exp_le {t : ℝ} (ht : 0 ≤ t) : t ^ 2 * Real.exp (-t) ≤ 2 := by
  have h := Real.pow_div_factorial_le_exp t ht 2
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos t)]
  norm_num [Nat.factorial] at h; linarith

lemma cube_exp_le {t : ℝ} (ht : 0 ≤ t) : t ^ 3 * Real.exp (-t) ≤ 6 := by
  have h := Real.pow_div_factorial_le_exp t ht 3
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos t)]
  norm_num [Nat.factorial] at h; linarith

lemma W_abs_le {l : ℕ} {q B : ℝ} {f : ℝ → ℝ} (h : ∀ x, |x| < 1 →
    |(1 - x ^ 2) ^ 3 * G l x * Real.exp (-(q * (1 - x ^ 2))) * f x| ≤ B) : |W l q f| ≤ 2 * B := by
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const_ae (a := -1) (b := 1) (C := B)
    (f := fun x => (1 - x ^ 2) ^ 3 * G l x * Real.exp (-(q * (1 - x ^ 2))) * f x) (by
      filter_upwards [ae_lt_one] with x hx hI
      exact h x (hx hI))
  rw [Real.norm_eq_abs] at h1
  norm_num at h1
  rw [W]; linarith

lemma ker_le {l : ℕ} {q x v : ℝ} (hx : |x| < 1) (h0 : 0 ≤ v) (h1 : v ≤ 1) :
    |(1 - x ^ 2) ^ 3 * G l x * Real.exp (-(q * (1 - x ^ 2))) * v|
      ≤ (1 - x ^ 2) ^ 3 * Real.exp (-(q * (1 - x ^ 2))) := by
  have h2 : 0 ≤ 1 - x ^ 2 := by nlinarith [abs_lt.1 hx]
  have h3 := abs_G_le l hx.le
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg h2 3), Real.abs_exp, abs_of_nonneg h0]
  calc _ ≤ (1 - x ^ 2) ^ 3 * 1 * Real.exp (-(q * (1 - x ^ 2))) * 1 := by gcongr
    _ = _ := by ring

lemma W_bounds {l : ℕ} {q : ℝ} (hq : 0 < q) {f : ℝ → ℝ} (hf : ∀ x, |x| < 1 → 0 ≤ f x ∧ f x ≤ 1) :
    |W l q f| ≤ 2 ∧ |W l q f| ≤ 4 / q ^ 2 ∧ |W l q f| ≤ 12 / q ^ 3 := by
  have hy : ∀ x : ℝ, |x| < 1 → 0 ≤ 1 - x ^ 2 ∧ 1 - x ^ 2 ≤ 1 := fun x hx =>
    ⟨by nlinarith [abs_lt.1 hx], by nlinarith [sq_nonneg x]⟩
  refine ⟨?_, ?_, ?_⟩
  · refine (W_abs_le (B := 1) fun x hx => (ker_le hx (hf x hx).1 (hf x hx).2).trans ?_).trans
      (by norm_num)
    obtain ⟨a, b⟩ := hy x hx
    exact mul_le_one₀ (pow_le_one₀ a b) (Real.exp_pos _).le
      (Real.exp_le_one_iff.2 (by nlinarith [mul_nonneg hq.le a]))
  · refine (W_abs_le (B := 2 / q ^ 2) fun x hx =>
      (ker_le hx (hf x hx).1 (hf x hx).2).trans ?_).trans (by apply le_of_eq; ring)
    obtain ⟨a, b⟩ := hy x hx
    have h := sq_exp_le (mul_nonneg hq.le a)
    rw [le_div_iff₀ (by positivity)]
    have h' := mul_le_mul_of_nonneg_left h a
    nlinarith [h']
  · refine (W_abs_le (B := 6 / q ^ 3) fun x hx =>
      (ker_le hx (hf x hx).1 (hf x hx).2).trans ?_).trans (by apply le_of_eq; ring)
    obtain ⟨a, b⟩ := hy x hx
    have h := cube_exp_le (mul_nonneg hq.le a)
    rw [le_div_iff₀ (by positivity)]
    nlinarith [h]

lemma W_U_bounds {l : ℕ} {q : ℝ} (hq : 0 < q) :
    W l q (fun x => 4 / (1 - x ^ 2) ^ 3) ≤ 8 ∧ W l q (fun x => 4 / (1 - x ^ 2) ^ 3) ≤ 8 / q := by
  have key : ∀ x, |x| < 1 →
      |(1 - x ^ 2) ^ 3 * G l x * Real.exp (-(q * (1 - x ^ 2))) * (4 / (1 - x ^ 2) ^ 3)|
        ≤ 4 * Real.exp (-(q * (1 - x ^ 2))) := by
    intro x hx
    have h2 : 0 < 1 - x ^ 2 := by nlinarith [abs_lt.1 hx]
    have h3 := abs_G_le l hx.le
    have e : (1 - x ^ 2) ^ 3 * G l x * Real.exp (-(q * (1 - x ^ 2))) * (4 / (1 - x ^ 2) ^ 3)
        = G l x * (4 * Real.exp (-(q * (1 - x ^ 2)))) := by field_simp
    have hp : 0 < 4 * Real.exp (-(q * (1 - x ^ 2))) := by positivity
    rw [e, abs_mul, abs_of_pos hp]
    nlinarith
  constructor
  · refine (le_abs_self _).trans ((W_abs_le (B := 4) fun x hx => (key x hx).trans ?_).trans
      (by norm_num))
    have h2 : 0 ≤ 1 - x ^ 2 := by nlinarith [abs_lt.1 hx]
    have : Real.exp (-(q * (1 - x ^ 2))) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [mul_nonneg hq.le h2])
    linarith
  · have hder : ∀ x : ℝ, HasDerivAt
        (fun x => 4 / q * (Real.exp (-(q * (1 - x))) - Real.exp (-(q * (1 + x)))))
        (4 * (Real.exp (-(q * (1 - x))) + Real.exp (-(q * (1 + x))))) x := by
      intro x
      have a1 : HasDerivAt (fun x : ℝ => -(q * (1 - x))) q x := by
        have h := (((hasDerivAt_id' x).const_sub 1).const_mul q).neg
        exact (h.congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun y => rfl)
      have a2 : HasDerivAt (fun x : ℝ => -(q * (1 + x))) (-q) x := by
        have h := (((hasDerivAt_id' x).const_add 1).const_mul q).neg
        exact (h.congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun y => rfl)
      refine ((a1.exp.sub a2.exp).const_mul (4 / q)).congr_deriv ?_
      field_simp; ring
    have hint : IntervalIntegrable
        (fun x : ℝ => 4 * (Real.exp (-(q * (1 - x))) + Real.exp (-(q * (1 + x))))) volume (-1) 1 :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have h1 := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (a := -1) (b := 1)
      (f := fun x => (1 - x ^ 2) ^ 3 * G l x * Real.exp (-(q * (1 - x ^ 2)))
        * (4 / (1 - x ^ 2) ^ 3)) (by norm_num) (by
        have := ae_lt_one
        rw [uIoc_of_le (by norm_num)] at this
        filter_upwards [this] with x hx hI
        have hx1 := hx hI
        refine (key x hx1).trans ?_
        obtain ⟨b1, b2⟩ := abs_lt.1 hx1
        have p1 := Real.exp_pos (-(q * (1 - x)))
        have p2 := Real.exp_pos (-(q * (1 + x)))
        rcases le_total 0 x with h | h
        · have : Real.exp (-(q * (1 - x ^ 2))) ≤ Real.exp (-(q * (1 - x))) := by
            apply Real.exp_le_exp.2; nlinarith [mul_nonneg hq.le (mul_nonneg h (by linarith : 0 ≤ 1 - x))]
          linarith
        · have : Real.exp (-(q * (1 - x ^ 2))) ≤ Real.exp (-(q * (1 + x))) := by
            apply Real.exp_le_exp.2
            nlinarith [mul_nonneg hq.le (mul_nonneg (neg_nonneg.2 h) (by linarith : 0 ≤ 1 + x))]
          linarith) hint
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hder x) hint] at h1
    refine (le_abs_self _).trans (le_trans h1 ?_)
    have e : 4 / q * (Real.exp (-(q * (1 - 1))) - Real.exp (-(q * (1 + 1))))
        - 4 / q * (Real.exp (-(q * (1 - (-1)))) - Real.exp (-(q * (1 + (-1)))))
        = 8 / q * (1 - Real.exp (-(q * 2))) := by
      have e1 : -(q * (1 - 1)) = 0 := by ring
      have e2 : -(q * (1 + (-1))) = 0 := by ring
      have e3 : -(q * (1 - (-1))) = -(q * 2) := by ring
      have e4 : -(q * (1 + 1)) = -(q * 2) := by ring
      rw [e1, e2, e3, e4, Real.exp_zero]; ring
    rw [e]
    have := Real.exp_pos (-(q * 2))
    have h8 : 0 < 8 / q := by positivity
    nlinarith

lemma psi_lower {m : ℝ} (hm : 0 < m) :
    (m ≤ 1 → m ^ 2 / 96 ≤ kap m * (m / (1 + 2 * m ^ 2))) ∧
    (1 ≤ m → 1 / (48 * m ^ 3) ≤ kap m * (m / (1 + 2 * m ^ 2))) := by
  have e : kap m * (m / (1 + 2 * m ^ 2))
      = m ^ 2 * (m + 1 / 2) / ((1 + m) ^ 4 * (1 + 2 * m ^ 2)) := by
    unfold kap; field_simp
  rw [e]
  constructor
  · intro h
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have h1 : (1 + m) ^ 4 ≤ 2 ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
    have h2 : 1 + 2 * m ^ 2 ≤ 3 := by nlinarith
    have h3 : (1 + m) ^ 4 * (1 + 2 * m ^ 2) ≤ 48 := by
      calc _ ≤ (2 ^ 4 : ℝ) * 3 := by gcongr
        _ = 48 := by norm_num
    have := mul_le_mul_of_nonneg_left h3 (sq_nonneg m)
    nlinarith [pow_pos hm 3]
  · intro h
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : (1 + m) ^ 4 ≤ (2 * m) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
    have h2 : 1 + 2 * m ^ 2 ≤ 3 * m ^ 2 := by nlinarith
    calc 1 * ((1 + m) ^ 4 * (1 + 2 * m ^ 2)) ≤ 1 * ((2 * m) ^ 4 * (3 * m ^ 2)) := by gcongr
      _ = m ^ 2 * m * (48 * m ^ 3) := by ring
      _ ≤ m ^ 2 * (m + 1 / 2) * (48 * m ^ 3) := by gcongr; linarith

set_option maxHeartbeats 1600000 in
/-- The two real inequalities behind unitarity, for the explicit parameters. -/
theorem scalar_key {K mu lam s m q A T1 T0 Z U J : ℝ} (hK0 : 0 < K) (hK1 : K ≤ 1)
    (hmu : mu = 512 / K) (hlam : lam = 131072 * mu ^ 4 / K) (hs : 0 < s) (hm : 0 < m)
    (hms : s * mu ^ 2 = 2 * m ^ 2) (hq : q = lam * s ^ 3 / 4) (hA0 : 0 ≤ A) (hA : A ≤ s ^ 7)
    (hT : T1 ^ 2 ≤ U * Z) (hT0 : 0 ≤ T0) (hTZ : T0 ≤ Z) (hU8 : U ≤ 8) (hUq : U ≤ 8 / q)
    (hT2 : T0 ≤ 4 / q ^ 2) (hT3 : T0 ≤ 12 / q ^ 3) (hJ : kap m * Z ≤ J) (hJ2 : J ≤ 2)
    (hJ3 : J ≤ 12 / q ^ 3) :
    A * (4 / s ^ 3 * T1 + lam * T0) ^ 2 ≤ 1 / 2 * K * J * (m / (1 + 2 * m ^ 2)) ∧
      A * K * J ≤ m / 2 := by
  have hmu0 : 512 ≤ mu := by rw [hmu, le_div_iff₀ hK0]; linarith
  have hKmu : 262144 ≤ K * mu ^ 2 := by
    have : K * mu = 512 := by rw [hmu]; field_simp
    nlinarith
  have hlK : lam * K = 131072 * mu ^ 4 := by rw [hlam]; field_simp
  have hmu4 : 1 ≤ mu ^ 4 := one_le_pow₀ (by linarith)
  have hlam1 : 1 ≤ lam := by rw [hlam, le_div_iff₀ hK0]; linarith
  have hlam0 : 0 < lam := by linarith
  have hq0 : 0 < q := by rw [hq]; positivity
  have hZ : 0 ≤ Z := hT0.trans hTZ
  have hk0 : 0 < kap m := by unfold kap; positivity
  have hJ0 : 0 ≤ J := (mul_nonneg hk0.le hZ).trans hJ
  have hmu2 : 0 < mu ^ 2 := by positivity
  have hls : lam * K * s ^ 2 = 524288 * m ^ 4 := by
    rw [hlK]; linear_combination 131072 * (s * mu ^ 2 + 2 * m ^ 2) * hms
  obtain ⟨p1, p2⟩ := psi_lower hm
  set psi := kap m * (m / (1 + 2 * m ^ 2)) with hpsi
  -- small and large energies
  have small : m ≤ 1 → 256 * s ≤ 1 / 4 * K * psi := by
    intro h
    have h1 : 256 * s * mu ^ 2 ≤ K * m ^ 2 / 384 * mu ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hKmu (sq_nonneg m)]
    have h2 := le_of_mul_le_mul_right h1 hmu2
    have h3 := mul_le_mul_of_nonneg_left (p1 h) hK0.le
    linarith
  have large : 1 ≤ m → 1536 / (lam * s ^ 2) ≤ 1 / 4 * K * psi := by
    intro h
    have h1 : 1536 / (lam * s ^ 2) ≤ K / (192 * m ^ 3) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h4 : m ^ 3 ≤ m ^ 4 := pow_le_pow_right₀ h (by norm_num)
      nlinarith [pow_pos hm 3]
    have h3 := mul_le_mul_of_nonneg_left (p2 h) hK0.le
    have e : K * (1 / (48 * m ^ 3)) = 4 * (K / (192 * m ^ 3)) := by field_simp; norm_num
    rw [e] at h3
    linarith
  have P1 : 32 * s * U ≤ 1 / 4 * K * psi := by
    rcases le_total m 1 with h | h
    · nlinarith [small h]
    · refine le_trans ?_ (large h)
      calc 32 * s * U ≤ 32 * s * (8 / q) := by gcongr
        _ = 1024 / (lam * s ^ 2) := by rw [hq]; field_simp; norm_num
        _ ≤ 1536 / (lam * s ^ 2) := by gcongr; norm_num
  have P2 : 2 * s ^ 7 * lam ^ 2 * T0 ≤ 1 / 4 * K * psi := by
    rcases le_total m 1 with h | h
    · refine le_trans ?_ (small h)
      calc 2 * s ^ 7 * lam ^ 2 * T0 ≤ 2 * s ^ 7 * lam ^ 2 * (4 / q ^ 2) := by gcongr
        _ = 128 * s := by rw [hq]; field_simp; norm_num
        _ ≤ 256 * s := by linarith
    · refine le_trans ?_ (large h)
      calc 2 * s ^ 7 * lam ^ 2 * T0 ≤ 2 * s ^ 7 * lam ^ 2 * (12 / q ^ 3) := by gcongr
        _ = 1536 / (lam * s ^ 2) := by rw [hq]; field_simp; norm_num
  constructor
  · have h1 : A * (4 / s ^ 3 * T1 + lam * T0) ^ 2 ≤ s ^ 7 * (4 / s ^ 3 * T1 + lam * T0) ^ 2 := by
      gcongr
    have h2 : (4 / s ^ 3 * T1 + lam * T0) ^ 2 ≤ 32 / s ^ 6 * T1 ^ 2 + 2 * lam ^ 2 * T0 ^ 2 := by
      have e : 32 / s ^ 6 * T1 ^ 2 = 2 * (4 / s ^ 3 * T1) ^ 2 := by field_simp; ring
      have e' : 2 * (4 / s ^ 3 * T1) ^ 2 + 2 * lam ^ 2 * T0 ^ 2 - (4 / s ^ 3 * T1 + lam * T0) ^ 2
          = (4 / s ^ 3 * T1 - lam * T0) ^ 2 := by ring
      rw [e]; linarith [sq_nonneg (4 / s ^ 3 * T1 - lam * T0)]
    have h3 : 32 / s ^ 6 * T1 ^ 2 + 2 * lam ^ 2 * T0 ^ 2
        ≤ 32 / s ^ 6 * (U * Z) + 2 * lam ^ 2 * (T0 * Z) := by
      have : T0 ^ 2 ≤ T0 * Z := by rw [pow_two]; exact mul_le_mul_of_nonneg_left hTZ hT0
      gcongr
    have h4 : s ^ 7 * (32 / s ^ 6 * (U * Z) + 2 * lam ^ 2 * (T0 * Z))
        = (32 * s * U) * Z + (2 * s ^ 7 * lam ^ 2 * T0) * Z := by field_simp
    have h5 := mul_le_mul_of_nonneg_right P1 hZ
    have h6 := mul_le_mul_of_nonneg_right P2 hZ
    have h7 : 1 / 2 * K * (m / (1 + 2 * m ^ 2)) * (kap m * Z)
        ≤ 1 / 2 * K * (m / (1 + 2 * m ^ 2)) * J := by gcongr
    have h8 := mul_le_mul_of_nonneg_left (h2.trans h3) (pow_nonneg hs.le 7)
    rw [h4] at h8
    have e : 1 / 2 * K * (m / (1 + 2 * m ^ 2)) * (kap m * Z) = 1 / 2 * K * psi * Z := by
      rw [hpsi]; ring
    rw [e] at h7
    linarith
  · have h1 : A * K * J ≤ s ^ 7 * 1 * J := by gcongr
    refine h1.trans ?_
    rcases le_total m 1 with h | h
    · have hs1 : s ≤ 1 := by nlinarith
      have h2 : s ^ 7 ≤ s := by simpa using pow_le_pow_of_le_one hs.le hs1 (show 1 ≤ 7 by norm_num)
      have h3 : 4 * s * mu ^ 2 ≤ m * mu ^ 2 := by nlinarith
      have h4 := le_of_mul_le_mul_right h3 hmu2
      nlinarith
    · have h2 : s ^ 7 * 1 * J ≤ s ^ 7 * 1 * (12 / q ^ 3) := by gcongr
      have e : s ^ 7 * 1 * (12 / q ^ 3) = 768 / (lam ^ 3 * s ^ 2) := by
        rw [hq]; field_simp; norm_num
      rw [e] at h2
      refine h2.trans ?_
      rw [div_le_iff₀ (by positivity)]
      have h3 : 524288 ≤ lam * s ^ 2 := by
        have h5 : (1 : ℝ) ≤ m ^ 4 := one_le_pow₀ h
        have h6 : lam * K * s ^ 2 ≤ lam * 1 * s ^ 2 := by gcongr
        linarith
      have h4 : lam * s ^ 2 ≤ lam ^ 3 * s ^ 2 := by
        gcongr; simpa using pow_le_pow_right₀ hlam1 (show 1 ≤ 3 by norm_num)
      nlinarith

/-- From the two real inequalities to `|S| ≤ 1`, where `S = 1 + i a`. -/
theorem unit_circle {A τ K J n m : ℝ} (hA : 0 ≤ A) (hKJ : 0 ≤ K * J) (hm : 0 < m) (hmn : m ≤ n)
    (hn : n ^ 2 = 2 * m ^ 2) (h1 : A * τ ^ 2 ≤ 1 / 2 * K * J * (m / (1 + 2 * m ^ 2)))
    (h2 : A * K * J ≤ m / 2) :
    ‖(1 : ℂ) + Complex.I * ((A : ℂ) * ((τ : ℂ) + ((K * J : ℝ) : ℂ) * (1 / (1 - Complex.I * (n : ℂ)))))‖
      ≤ 1 := by
  have hv : 0 < 1 + n ^ 2 := by positivity
  have hv' : (1 : ℂ) + (n : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hv.ne'
  have hne : (1 : ℂ) - Complex.I * n ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
  have e1 : (1 : ℂ) / (1 - Complex.I * n) = (1 + Complex.I * n) / (1 + (n : ℂ) ^ 2) := by
    rw [div_eq_div_iff hne hv']; linear_combination (n : ℂ) ^ 2 * Complex.I_sq
  have e2 : (1 : ℂ) + Complex.I * ((A : ℂ) * ((τ : ℂ) + ((K * J : ℝ) : ℂ) *
      (1 / (1 - Complex.I * (n : ℂ))))) = ((1 - A * (K * J) * n / (1 + n ^ 2) : ℝ) : ℂ)
        + ((A * (τ + K * J / (1 + n ^ 2)) : ℝ) : ℂ) * Complex.I := by
    rw [e1]; push_cast
    linear_combination ((A : ℂ) * (K * J) * n / (1 + (n : ℂ) ^ 2)) * Complex.I_sq
  rw [e2, Complex.norm_add_mul_I]
  refine Real.sqrt_le_one.2 ?_
  set v := 1 + n ^ 2 with hvdef
  have hvm : 1 + 2 * m ^ 2 = v := by rw [hvdef, hn]
  rw [hvm] at h1
  set p := K * J / v with hp
  have hp0 : 0 ≤ p := by positivity
  have hpv : p * v = K * J := by rw [hp]; field_simp
  have h1' : A * τ ^ 2 ≤ 1 / 2 * p * m := by
    calc _ ≤ _ := h1
      _ = 1 / 2 * p * m := by rw [hp]; ring
  have h2' : A * (p * v) ≤ m / 2 := by rw [hpv]; linarith
  have e3 : A * (K * J) * n / v = A * p * n := by rw [hp]; ring
  rw [e3]
  have hAp : 0 ≤ A * p := mul_nonneg hA hp0
  have k1 := mul_le_mul_of_nonneg_left h1' hA
  have k2 := mul_le_mul_of_nonneg_left h2' hAp
  have k3 := mul_le_mul_of_nonneg_left hmn hAp
  have k4 : (A * (τ + p)) ^ 2 ≤ 2 * A ^ 2 * τ ^ 2 + 2 * A ^ 2 * p ^ 2 := by
    nlinarith [sq_nonneg (A * τ - A * p)]
  have k5 : (A * p * n) ^ 2 + 2 * A ^ 2 * p ^ 2 ≤ 2 * (A * p * (A * (p * v))) := by
    rw [hvdef]; nlinarith [sq_nonneg (A * p * n)]
  nlinarith

end QGRf

#print axioms QGRf.scalar_key
#print axioms QGRf.unit_circle
