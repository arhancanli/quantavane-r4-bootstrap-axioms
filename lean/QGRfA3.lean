import QGRfDamp

/-! # Low energy and the growth bound at complex momenta, for the damped amplitudes -/

open MeasureTheory Filter Topology Set

namespace QGRf

variable {s t u : ℂ}

lemma root_normSq (z : ℂ) : ‖root z‖ ^ 2 = ‖z‖ := by rw [← norm_pow, root_sq, norm_neg]

lemma roots_sq_le (h : s + t + u = 0) (hs : s ∈ CutPlane) (ht : t ∈ CutPlane) (hu : u ∈ CutPlane) :
    ‖s‖ + ‖t‖ + ‖u‖ ≤ 2 * ‖e1 s t u‖ ^ 2 := by
  have a := root_re_pos hs
  have b := root_re_pos ht
  have c := root_re_pos hu
  have h0 : root s ^ 2 + root t ^ 2 + root u ^ 2 = 0 := by
    rw [root_sq, root_sq, root_sq]; linear_combination -h
  have hre := congrArg Complex.re h0
  simp only [pow_two, Complex.add_re, Complex.mul_re, Complex.zero_re] at hre
  have n (z : ℂ) : ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hE : (root s).re + (root t).re + (root u).re ≤ ‖e1 s t u‖ := by
    have := Complex.re_le_norm (e1 s t u); simpa only [e1, Complex.add_re] using this
  rw [← root_normSq s, ← root_normSq t, ← root_normSq u, n, n, n]
  nlinarith [mul_pos a b, mul_pos b c, mul_pos a c, mul_self_le_mul_self
    (by linarith : 0 ≤ (root s).re + (root t).re + (root u).re) hE]

lemma En_bounds (n : ℕ) (h : s + t + u = 0) (hs : s ∈ CutPlane) (ht : t ∈ CutPlane)
    (hu : u ∈ CutPlane) :
    1 / 4 * Real.exp (-Cn n) * ‖s‖ ≤ ‖En n s t u‖ ∧
    ‖En n s t u‖ ≤ 3 / 2 * Real.exp (Cn n) * (‖s‖ + ‖t‖ + ‖u‖) ∧
    ‖Xn n s t u‖ ≤ Real.exp (5 + 3 * Cn n) * ‖En n s t u‖ := by
  have hP := (Complex.abs_re_le_norm _).trans (Pn_norm_le n h hs ht hu)
  obtain ⟨hP1, hP2⟩ := abs_le.1 hP
  have hd := ne_of_re_pos (e1_re_pos hs ht hu)
  have hl := roots_sq_le h hs ht hu
  have hup : ‖e1 s t u‖ ^ 2 ≤ 3 * (‖s‖ + ‖t‖ + ‖u‖) := by
    have h1 : ‖e1 s t u‖ ≤ ‖root s‖ + ‖root t‖ + ‖root u‖ :=
      (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [← root_normSq s, ← root_normSq t, ← root_normSq u]
    nlinarith [sq_nonneg (‖root s‖ - ‖root t‖), sq_nonneg (‖root t‖ - ‖root u‖),
      sq_nonneg (‖root u‖ - ‖root s‖)]
  have hE : ‖En n s t u‖ = 1 / 2 * ‖e1 s t u‖ ^ 2 * Real.exp (-(Pn n s t u).re) := by
    rw [En, norm_mul, norm_mul, norm_pow, Complex.norm_exp, Complex.neg_re]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [hE]
    have h1 : Real.exp (-Cn n) ≤ Real.exp (-(Pn n s t u).re) := Real.exp_le_exp.2 (by linarith)
    have h2 : 1 / 4 * ‖s‖ ≤ 1 / 2 * ‖e1 s t u‖ ^ 2 := by
      have := norm_nonneg t; have := norm_nonneg u; linarith
    calc 1 / 4 * Real.exp (-Cn n) * ‖s‖ = 1 / 4 * ‖s‖ * Real.exp (-Cn n) := by ring
      _ ≤ _ := by gcongr
  · rw [hE]
    have h1 : Real.exp (-(Pn n s t u).re) ≤ Real.exp (Cn n) := Real.exp_le_exp.2 (by linarith)
    calc 1 / 2 * ‖e1 s t u‖ ^ 2 * Real.exp (-(Pn n s t u).re)
        ≤ 1 / 2 * (3 * (‖s‖ + ‖t‖ + ‖u‖)) * Real.exp (Cn n) := by gcongr
      _ = _ := by ring
  · have e : Xn n s t u = 8 * Jk s t u ^ 2 * Complex.exp (3 * Pn n s t u) * En n s t u := by
      have h3 : Complex.exp (2 * Pn n s t u)
          = Complex.exp (3 * Pn n s t u) * Complex.exp (-Pn n s t u) := by
        rw [← Complex.exp_add]; congr 1; ring
      rw [Xn, En, vk_eq h hs ht hu, Jk, h3]; field_simp; ring
    have hJ := Jk_norm_le h hs ht hu
    have h5 : (72 : ℝ) ≤ Real.exp 5 := by
      have h1 : (5 / 4 : ℝ) ≤ Real.exp (1 / 4) := by linarith [Real.add_one_le_exp (1 / 4 : ℝ)]
      have h2 := pow_le_pow_left₀ (by norm_num) h1 20
      rw [← Real.exp_nat_mul, show ((20 : ℕ) : ℝ) * (1 / 4) = 5 by norm_num] at h2
      exact le_trans (by norm_num) h2
    have h6 : Real.exp (3 * (Pn n s t u).re) ≤ Real.exp (3 * Cn n) := Real.exp_le_exp.2 (by linarith)
    have h8 : ‖(8 : ℂ)‖ = 8 := by norm_num
    have h7 : (3 * Pn n s t u).re = 3 * (Pn n s t u).re := by simp
    rw [e, norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_exp, h8, h7, Real.exp_add]
    calc 8 * ‖Jk s t u‖ ^ 2 * Real.exp (3 * (Pn n s t u).re) * ‖En n s t u‖
        ≤ 8 * 3 ^ 2 * Real.exp (3 * Cn n) * ‖En n s t u‖ := by gcongr
      _ ≤ _ := by
        have : (8 : ℝ) * 3 ^ 2 = 72 := by norm_num
        rw [this]; gcongr

/-- the constant of the strip: it depends on `n` and `v` only -/
noncomputable def Bs (n : ℕ) (v : ℝ) : ℝ :=
  Real.exp ((2 * Real.pi + Cn n) ^ 2 / (2 * v) + (2 * Real.pi + 2 * Cn n) ^ 2 / (2 * v))

lemma avg_ln_le {v : ℝ} (hv : 0 < v) {Φ : ℝ × ℝ → ℝ} (hm : Measurable Φ) (S : Finset (ℝ × ℝ))
    {K : ℝ} (hK : 0 ≤ K) (hb : ∀ h : ℝ × ℝ, |Φ h| ≤ ∑ e ∈ S, K * Real.exp (e.1 * h.1 + e.2 * h.2))
    (n : ℕ) (h : s + t + u = 0) (hs : s ∈ CutPlane) (ht : t ∈ CutPlane) (hu : u ∈ CutPlane) :
    ‖avg v Φ (lnE n s t u) (lnX n s t u)‖ ≤ ∑ e ∈ S, Bs n v * K * Real.exp ((e.1 ^ 2 + e.2 ^ 2) * v / 2)
      * Real.exp (e.1 * (lnE n s t u).re + e.2 * (lnX n s t u).re) := by
  obtain ⟨i1, i2⟩ := im_ln_le n h hs ht hu
  have j1 := pow_le_pow_left₀ (abs_nonneg _) i1 2
  have j2 := pow_le_pow_left₀ (abs_nonneg _) i2 2
  rw [sq_abs] at j1 j2
  refine (avg_norm_le hv hm S hb _ _).2.trans (Finset.sum_le_sum fun e _ => ?_)
  rw [mul_right_comm (Bs n v) K, mul_right_comm (Bs n v * _) K, mul_comm _ K, Bs, ← Real.exp_add,
    ← Real.exp_add, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK
  have k1 : (lnE n s t u).im ^ 2 / (2 * v) ≤ (2 * Real.pi + Cn n) ^ 2 / (2 * v) := by gcongr
  have k2 : (lnX n s t u).im ^ 2 / (2 * v) ≤ (2 * Real.pi + 2 * Cn n) ^ 2 / (2 * v) := by gcongr
  linarith

/-! ## Low energy -/

/-- what is left of the damping function after the first two terms -/
noncomputable def lowRest (a0 : ℝ) (Φ : ℝ × ℝ → ℝ) (h : ℝ × ℝ) : ℝ :=
  Φ h - 1 + a0 * Real.exp (2 * h.1 + 1 * h.2)

lemma avg_split {v : ℝ} (hv : 0 < v) {Φ : ℝ × ℝ → ℝ} (hm : Measurable Φ) (h1 : ∀ h, |Φ h| ≤ 1)
    (a0 : ℝ) (y1 y2 : ℂ) : avg v Φ y1 y2 = 1 - a0 * (Real.exp (5 * v / 2) : ℝ)
      * (Complex.exp y1 ^ 2 * Complex.exp y2) + avg v (lowRest a0 Φ) y1 y2 := by
  have i1 := (avg_norm_le hv hm {(0, 0)} (K := 1) (by simpa using h1) y1 y2).1
  have m2 : ∀ p q : ℝ, Measurable fun h : ℝ × ℝ => Real.exp (p * h.1 + q * h.2) := fun p q => by
    fun_prop
  have i2 : ∀ p q : ℝ, Integrable (fun h : ℝ × ℝ => gk v ((h.1 : ℂ) - y1) * gk v ((h.2 : ℂ) - y2)
      * ((Real.exp (p * h.1 + q * h.2) : ℝ) : ℂ)) := fun p q =>
    (avg_norm_le hv (m2 p q) {(p, q)} (K := 1)
      (fun h => by simp [abs_of_pos (Real.exp_pos _)]) y1 y2).1
  have e0 := avg_exp hv 0 0 y1 y2
  have e1 := avg_exp hv 2 1 y1 y2
  have hR : avg v (lowRest a0 Φ) y1 y2 = avg v Φ y1 y2
      - avg v (fun h => Real.exp (0 * h.1 + 0 * h.2)) y1 y2
      + a0 * avg v (fun h => Real.exp (2 * h.1 + 1 * h.2)) y1 y2 := by
    unfold avg
    refine Eq.trans ?_ ((integral_add (i1.sub (i2 0 0)) ((i2 2 1).const_mul (a0 : ℂ))).trans
      (congrArg₂ (· + ·) (integral_sub i1 (i2 0 0)) (integral_const_mul _ _)))
    refine integral_congr_ae (Eventually.of_forall fun h => ?_)
    simp only [lowRest, Pi.sub_apply, zero_mul, add_zero, Real.exp_zero]; push_cast; ring
  have e2 : Complex.exp ((2 : ℝ) * y1 + ((2 : ℝ) : ℂ) ^ 2 * v / 2)
      * Complex.exp ((1 : ℝ) * y2 + ((1 : ℝ) : ℂ) ^ 2 * v / 2)
      = ((Real.exp (5 * v / 2) : ℝ) : ℂ) * (Complex.exp y1 ^ 2 * Complex.exp y2) := by
    rw [Complex.ofReal_exp, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add,
      ← Complex.exp_add]; congr 1; push_cast; ring
  rw [hR, e0, e1, e2]; simp; ring

lemma stu_norm (n : ℕ) (h : s + t + u = 0) (hs : s ∈ CutPlane) (ht : t ∈ CutPlane)
    (hu : u ∈ CutPlane) :
    ‖s * t * u‖ = Real.exp (2 * (lnE n s t u).re + (lnX n s t u).re) := by
  rw [← norm_neg, ← En_sq_mul_Xn n h hs ht hu, ← exp_lnE n hs ht hu, ← exp_lnX n hs ht hu, norm_mul,
    norm_pow, Complex.norm_exp, Complex.norm_exp, ← Real.exp_nat_mul, ← Real.exp_add]
  norm_num

/-- the bound on `M - 1/(stu) - α`, as a function of the size `g` of the momenta -/
noncomputable def Rr (n : ℕ) (v K : ℝ) (S : Finset (ℝ × ℝ)) (g : ℝ) : ℝ :=
  ∑ e ∈ S, Bs n v * K * Real.exp ((e.1 ^ 2 + e.2 ^ 2) * v / 2)
    * Real.exp ((e.2 - 1) * (5 + 3 * Cn n)) * g ^ (e.1 + e.2 - 3)

lemma low_le {v : ℝ} (hv : 0 < v) {Φ : ℝ × ℝ → ℝ} (hm : Measurable Φ) (h1 : ∀ h, |Φ h| ≤ 1)
    {a0 K : ℝ} {S : Finset (ℝ × ℝ)} (hK : 0 ≤ K) (hS : ∀ e ∈ S, 1 ≤ e.2 ∧ 3 < e.1 + e.2)
    (hb : ∀ h : ℝ × ℝ, |Φ h - 1 + a0 * Real.exp (2 * h.1 + 1 * h.2)|
      ≤ ∑ e ∈ S, K * Real.exp (e.1 * h.1 + e.2 * h.2))
    (n : ℕ) (h : s + t + u = 0) (hs : s ∈ CutPlane) (ht : t ∈ CutPlane) (hu : u ∈ CutPlane)
    {g : ℝ} (hg : 3 / 2 * Real.exp (Cn n) * (‖s‖ + ‖t‖ + ‖u‖) ≤ g) :
    ‖dampAmp n v Φ s t u - 1 / (s * t * u) - ((a0 * Real.exp (5 * v / 2) : ℝ) : ℂ)‖ ≤ Rr n v K S g := by
  have hne : s * t * u ≠ 0 := mul_ne_zero (mul_ne_zero (ne_zero_of_cut hs) (ne_zero_of_cut ht))
    (ne_zero_of_cut hu)
  have hm' : Measurable (lowRest a0 Φ) := by unfold lowRest; fun_prop
  have hE : dampAmp n v Φ s t u - 1 / (s * t * u) - ((a0 * Real.exp (5 * v / 2) : ℝ) : ℂ)
      = avg v (lowRest a0 Φ) (lnE n s t u) (lnX n s t u) / (s * t * u) := by
    rw [dampAmp, avg_split hv hm h1 a0, exp_lnE n hs ht hu, exp_lnX n hs ht hu,
      En_sq_mul_Xn n h hs ht hu, Complex.ofReal_mul]
    generalize ((Real.exp (5 * v / 2) : ℝ) : ℂ) = c
    generalize avg v (lowRest a0 Φ) (lnE n s t u) (lnX n s t u) = A
    generalize s * t * u = P at hne
    field_simp; ring
  obtain ⟨-, b2, b3⟩ := En_bounds n h hs ht hu
  set LE := (lnE n s t u).re with hLE
  set LX := (lnX n s t u).re with hLX
  have x1 : ‖En n s t u‖ = Real.exp LE := by rw [← exp_lnE n hs ht hu, Complex.norm_exp]
  have x2 : ‖Xn n s t u‖ = Real.exp LX := by rw [← exp_lnX n hs ht hu, Complex.norm_exp]
  rw [x1] at b2; rw [x1, x2, ← Real.exp_add] at b3
  have b3' := Real.exp_le_exp.1 b3
  rw [hE, norm_div, stu_norm n h hs ht hu, div_eq_mul_inv, ← Real.exp_neg]
  refine (mul_le_mul_of_nonneg_right (avg_ln_le hv hm' S hK hb n h hs ht hu)
    (Real.exp_pos _).le).trans ?_
  rw [Finset.sum_mul, Rr]
  refine Finset.sum_le_sum fun e he => ?_
  obtain ⟨p1, p2⟩ := hS e he
  have hc : 0 ≤ Bs n v * K * Real.exp ((e.1 ^ 2 + e.2 ^ 2) * v / 2) := by unfold Bs; positivity
  rw [mul_assoc (Bs n v * K * _) (Real.exp _) (Real.exp _),
    mul_assoc (Bs n v * K * _) (Real.exp _) (g ^ _)]
  refine mul_le_mul_of_nonneg_left ?_ hc
  have h3 : Real.exp LE ^ (e.1 + e.2 - 3) ≤ g ^ (e.1 + e.2 - 3) :=
    Real.rpow_le_rpow (Real.exp_pos _).le (b2.trans hg) (by linarith)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le)
  rw [← Real.exp_mul, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.2
  nlinarith [mul_le_mul_of_nonneg_left b3' (sub_nonneg.2 p1)]

end QGRf
