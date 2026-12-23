import QGRfAmp

/-! # The symmetric energy variables of the paper

First step towards the growth bound at complex momenta: the variables `E_n`, `X_n` of the paper on the
cut domain, with the exact identity `E_n² X_n = -stu`, analytic logarithms, bounded imaginary parts. -/

open Set Filter Topology

namespace QGRf

lemma root_sq (z : ℂ) : root z ^ 2 = -z := by
  unfold root
  rw [← Complex.cpow_nat_mul]; norm_num

lemma root_re_pos {z : ℂ} (h : z ∈ CutPlane) : 0 < (root z).re := by
  have h1 := neg_mem_slit h
  rw [Complex.mem_slitPlane_iff_arg] at h1
  unfold root
  rw [Complex.cpow_def_of_ne_zero h1.2, Complex.exp_re]
  have e : (Complex.log (-z) * (1 / 2)).im = (-z).arg / 2 := by
    have : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.im_mul_ofReal, Complex.log_im]; ring
  rw [e]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩)
  · linarith [Complex.neg_pi_lt_arg (-z)]
  · have := lt_of_le_of_ne (Complex.arg_le_pi (-z)) h1.1; linarith

/-- `e₁ = √(-s) + √(-t) + √(-u)` -/
noncomputable def e1 (s t u : ℂ) : ℂ := root s + root t + root u
/-- `e₃ = √(-s) √(-t) √(-u)` -/
noncomputable def e3 (s t u : ℂ) : ℂ := root s * root t * root u
/-- `J = e₃ / e₁³` -/
noncomputable def Jk (s t u : ℂ) : ℂ := e3 s t u / e1 s t u ^ 3
/-- `P_n = ½ Σ_{k=1}^n (8J)^k / k` -/
noncomputable def Pn (n : ℕ) (s t u : ℂ) : ℂ :=
  1 / 2 * ∑ k ∈ Finset.range n, (8 * Jk s t u) ^ (k + 1) / ((k : ℂ) + 1)
/-- `v = (1/√(-s) + 1/√(-t) + 1/√(-u))⁻¹` -/
noncomputable def vk (s t u : ℂ) : ℂ := ((root s)⁻¹ + (root t)⁻¹ + (root u)⁻¹)⁻¹
/-- `E_n = ½ e₁² e^{-P_n}` -/
noncomputable def En (n : ℕ) (s t u : ℂ) : ℂ := 1 / 2 * e1 s t u ^ 2 * Complex.exp (-Pn n s t u)
/-- `X_n = v² e^{2P_n}` -/
noncomputable def Xn (n : ℕ) (s t u : ℂ) : ℂ := vk s t u ^ 2 * Complex.exp (2 * Pn n s t u)
/-- the logarithm of `E_n` -/
noncomputable def lnE (n : ℕ) (s t u : ℂ) : ℂ :=
  2 * Complex.log (e1 s t u) - Complex.log 2 - Pn n s t u
/-- the logarithm of `X_n` -/
noncomputable def lnX (n : ℕ) (s t u : ℂ) : ℂ := 2 * Complex.log (vk s t u) + 2 * Pn n s t u

variable {s t u : ℂ}

lemma e1_re_pos (hs : s ∈ CutPlane) (ht : t ∈ CutPlane) (hu : u ∈ CutPlane) :
    0 < (e1 s t u).re := by
  have := root_re_pos hs; have := root_re_pos ht; have := root_re_pos hu
  simp only [e1, Complex.add_re]; linarith

lemma ne_of_re_pos {z : ℂ} (h : 0 < z.re) : z ≠ 0 := by rintro rfl; simp at h

lemma inv_re_pos {z : ℂ} (h : 0 < z.re) : 0 < (z⁻¹).re := by
  rw [Complex.inv_re]; exact div_pos h (Complex.normSq_pos.2 (ne_of_re_pos h))

lemma vk_re_pos (hs : s ∈ CutPlane) (ht : t ∈ CutPlane) (hu : u ∈ CutPlane) :
    0 < (vk s t u).re := by
  apply inv_re_pos
  have := inv_re_pos (root_re_pos hs); have := inv_re_pos (root_re_pos ht)
  have := inv_re_pos (root_re_pos hu)
  simp only [Complex.add_re]; linarith

lemma e3_sq (s t u : ℂ) : e3 s t u ^ 2 = -(s * t * u) := by
  rw [e3, mul_pow, mul_pow, root_sq, root_sq, root_sq]; ring

/-- `√(-s)√(-t) + √(-t)√(-u) + √(-u)√(-s) = e₁²/2`, because `s+t+u = 0`. -/
lemma e2_eq (h : s + t + u = 0) :
    root s * root t + root t * root u + root u * root s = e1 s t u ^ 2 / 2 := by
  rw [e1]; linear_combination (-1 / 2 : ℂ) * (root_sq s + root_sq t + root_sq u) + (1 / 2 : ℂ) * h

/-- `v = 2 e₃ / e₁²` -/
lemma vk_eq (h : s + t + u = 0) (hs : s ∈ CutPlane) (ht : t ∈ CutPlane) (hu : u ∈ CutPlane) :
    vk s t u = 2 * e3 s t u / e1 s t u ^ 2 := by
  have a := ne_of_re_pos (root_re_pos hs)
  have b := ne_of_re_pos (root_re_pos ht)
  have c := ne_of_re_pos (root_re_pos hu)
  have d := ne_of_re_pos (e1_re_pos hs ht hu)
  have e : (root s)⁻¹ + (root t)⁻¹ + (root u)⁻¹ = (e1 s t u ^ 2 / 2) / e3 s t u := by
    rw [← e2_eq h, e3]; field_simp; ring
  rw [vk, e, inv_div, div_div_eq_mul_div]; ring

/-- **`E_n² X_n = -stu` exactly**, for every `n`. -/
theorem En_sq_mul_Xn (n : ℕ) (h : s + t + u = 0) (hs : s ∈ CutPlane) (ht : t ∈ CutPlane)
    (hu : u ∈ CutPlane) : En n s t u ^ 2 * Xn n s t u = -(s * t * u) := by
  have d := ne_of_re_pos (e1_re_pos hs ht hu)
  have hexp : Complex.exp (-Pn n s t u) ^ 2 * Complex.exp (2 * Pn n s t u) = 1 := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    have : ((2 : ℕ) : ℂ) * -Pn n s t u + 2 * Pn n s t u = 0 := by push_cast; ring
    rw [this, Complex.exp_zero]
  rw [En, Xn, vk_eq h hs ht hu, ← e3_sq]
  have : (1 / 2 * e1 s t u ^ 2 * Complex.exp (-Pn n s t u)) ^ 2
      * ((2 * e3 s t u / e1 s t u ^ 2) ^ 2 * Complex.exp (2 * Pn n s t u))
      = e3 s t u ^ 2 * (Complex.exp (-Pn n s t u) ^ 2 * Complex.exp (2 * Pn n s t u)) := by
    field_simp
  rw [this, hexp, mul_one]

/-- `e₁⁴ (1 - 8J) = -2 (s²+t²+u²)`: the zeros of `s²+t²+u²` in the cut domain are at `J = 1/8`. -/
lemma e1_fourth (h : s + t + u = 0) (h1 : e1 s t u ≠ 0) :
    e1 s t u ^ 4 * (1 - 8 * Jk s t u) = -2 * (s ^ 2 + t ^ 2 + u ^ 2) := by
  have e : e1 s t u ^ 4 * (1 - 8 * Jk s t u) = e1 s t u ^ 4 - 8 * e1 s t u * e3 s t u := by
    rw [Jk]; field_simp
  have h2 := e2_eq h
  have hs : s = -root s ^ 2 := by rw [root_sq]; ring
  have ht : t = -root t ^ 2 := by rw [root_sq]; ring
  have hu : u = -root u ^ 2 := by rw [root_sq]; ring
  have h0 : root s ^ 2 + root t ^ 2 + root u ^ 2 = 0 := by
    rw [root_sq, root_sq, root_sq]; linear_combination -h
  rw [e]
  have hq : s ^ 2 + t ^ 2 + u ^ 2 = root s ^ 4 + root t ^ 4 + root u ^ 4 := by
    linear_combination (s - root s ^ 2) * hs + (t - root t ^ 2) * ht + (u - root u ^ 2) * hu
  rw [hq, e1, e3]
  linear_combination (3 * (root s ^ 2 + root t ^ 2 + root u ^ 2)
    + 4 * (root s * root t + root t * root u + root u * root s)) * h0

/-- `J` is bounded on the cut domain. -/
theorem Jk_norm_le (h : s + t + u = 0) (hs : s ∈ CutPlane) (ht : t ∈ CutPlane) (hu : u ∈ CutPlane) :
    ‖Jk s t u‖ ≤ 3 := by
  have a := root_re_pos hs
  have b := root_re_pos ht
  have c := root_re_pos hu
  have h0 : root s ^ 2 + root t ^ 2 + root u ^ 2 = 0 := by
    rw [root_sq, root_sq, root_sq]; linear_combination -h
  have hre := congrArg Complex.re h0
  simp only [pow_two, Complex.add_re, Complex.mul_re, Complex.zero_re] at hre
  have n (z : ℂ) : ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hd : 0 < (e1 s t u).re := e1_re_pos hs ht hu
  have hE : (root s).re + (root t).re + (root u).re ≤ ‖e1 s t u‖ := by
    have := Complex.re_le_norm (e1 s t u); simpa only [e1, Complex.add_re] using this
  set e := ‖e1 s t u‖ with he
  have he0 : 0 < e := lt_of_lt_of_le hd (Complex.re_le_norm _)
  have hsum : ‖root s‖ ^ 2 + ‖root t‖ ^ 2 + ‖root u‖ ^ 2 ≤ 2 * e ^ 2 := by
    rw [n, n, n]
    nlinarith [mul_pos a b, mul_pos b c, mul_pos a c, mul_self_le_mul_self
      (by linarith : 0 ≤ (root s).re + (root t).re + (root u).re) hE]
  have bd : ∀ r : ℝ, 0 ≤ r → r ^ 2 ≤ 2 * e ^ 2 → r ≤ 1.42 * e := by
    intro r hr h2
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith [sq_nonneg e]
  have x1 := bd _ (norm_nonneg (root s)) (by nlinarith [sq_nonneg ‖root t‖, sq_nonneg ‖root u‖])
  have x2 := bd _ (norm_nonneg (root t)) (by nlinarith [sq_nonneg ‖root s‖, sq_nonneg ‖root u‖])
  have x3 := bd _ (norm_nonneg (root u)) (by nlinarith [sq_nonneg ‖root t‖, sq_nonneg ‖root s‖])
  rw [Jk, norm_div, norm_pow, ← he, div_le_iff₀ (by positivity), e3, norm_mul, norm_mul]
  calc ‖root s‖ * ‖root t‖ * ‖root u‖ ≤ (1.42 * e) * (1.42 * e) * (1.42 * e) := by gcongr
    _ ≤ 3 * e ^ 3 := by nlinarith [pow_pos he0 3]

lemma exp_lnE (n : ℕ) (hs : s ∈ CutPlane) (ht : t ∈ CutPlane) (hu : u ∈ CutPlane) :
    Complex.exp (lnE n s t u) = En n s t u := by
  have d := ne_of_re_pos (e1_re_pos hs ht hu)
  rw [lnE, En, sub_eq_add_neg, Complex.exp_add, Complex.exp_sub, two_mul, Complex.exp_add,
    Complex.exp_log d, Complex.exp_log two_ne_zero]; ring

lemma exp_lnX (n : ℕ) (hs : s ∈ CutPlane) (ht : t ∈ CutPlane) (hu : u ∈ CutPlane) :
    Complex.exp (lnX n s t u) = Xn n s t u := by
  have d := ne_of_re_pos (vk_re_pos hs ht hu)
  rw [lnX, Xn, Complex.exp_add, two_mul (Complex.log _), Complex.exp_add, Complex.exp_log d]; ring

/-- The bound on `P_n`; it depends on `n` only. -/
noncomputable def Cn (n : ℕ) : ℝ := 1 / 2 * ∑ k ∈ Finset.range n, (24 : ℝ) ^ (k + 1)

lemma Pn_norm_le (n : ℕ) (h : s + t + u = 0) (hs : s ∈ CutPlane) (ht : t ∈ CutPlane)
    (hu : u ∈ CutPlane) : ‖Pn n s t u‖ ≤ Cn n := by
  have hJ := Jk_norm_le h hs ht hu
  rw [Pn, Cn, norm_mul]
  have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [h2]
  gcongr
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_div, norm_pow, norm_mul]
  have h8 : ‖(8 : ℂ)‖ = 8 := by norm_num
  have hk : ‖(k : ℂ) + 1‖ = (k : ℝ) + 1 := by
    have : (k : ℂ) + 1 = (((k : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [h8, hk]
  calc (8 * ‖Jk s t u‖) ^ (k + 1) / ((k : ℝ) + 1) ≤ (8 * 3) ^ (k + 1) / 1 := by
        gcongr; linarith [Nat.cast_nonneg (α := ℝ) k]
    _ = 24 ^ (k + 1) := by norm_num

/-- **The imaginary parts of `ln E_n` and `ln X_n` are bounded on the whole cut domain**, by constants
that depend on `n` only (the step behind the growth bound (A3) in the paper). -/
theorem im_ln_le (n : ℕ) (h : s + t + u = 0) (hs : s ∈ CutPlane) (ht : t ∈ CutPlane)
    (hu : u ∈ CutPlane) :
    |(lnE n s t u).im| ≤ 2 * Real.pi + Cn n ∧ |(lnX n s t u).im| ≤ 2 * Real.pi + 2 * Cn n := by
  have hP := (Complex.abs_im_le_norm _).trans (Pn_norm_le n h hs ht hu)
  have a1 := Complex.abs_arg_le_pi (e1 s t u)
  have a2 := Complex.abs_arg_le_pi (vk s t u)
  have i1 : (lnE n s t u).im = 2 * (e1 s t u).arg - (Pn n s t u).im := by
    have h2 : (Complex.log 2).im = 0 := by
      rw [Complex.log_im, show (2 : ℂ) = ((2 : ℝ) : ℂ) by push_cast; rfl]
      exact Complex.arg_ofReal_of_nonneg (by norm_num)
    rw [lnE, Complex.sub_im, Complex.sub_im, h2, Complex.mul_im, Complex.log_im]; simp
  have i2 : (lnX n s t u).im = 2 * (vk s t u).arg + 2 * (Pn n s t u).im := by
    rw [lnX, Complex.add_im, Complex.mul_im, Complex.mul_im, Complex.log_im]; simp
  rw [i1, i2]
  rw [abs_le] at hP a1 a2
  refine ⟨abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩⟩ <;>
    linarith [hP.1, hP.2, a1.1, a1.2, a2.1, a2.2]

/-- `ln E_n` and `ln X_n` are analytic on the cut domain, jointly in both variables. -/
theorem ln_analytic (n : ℕ) :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ => lnE n p.1 p.2 (-p.1 - p.2)) CutDomain ∧
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ => lnX n p.1 p.2 (-p.1 - p.2)) CutDomain := by
  have key : ∀ p ∈ CutDomain,
      AnalyticAt ℂ (fun p : ℂ × ℂ => Complex.log (e1 p.1 p.2 (-p.1 - p.2))) p ∧
      AnalyticAt ℂ (fun p : ℂ × ℂ => Complex.log (vk p.1 p.2 (-p.1 - p.2))) p ∧
      AnalyticAt ℂ (fun p : ℂ × ℂ => Pn n p.1 p.2 (-p.1 - p.2)) p := by
    intro p hp
    have hs : AnalyticAt ℂ (fun p : ℂ × ℂ => p.1) p := analyticAt_fst
    have ht : AnalyticAt ℂ (fun p : ℂ × ℂ => p.2) p := analyticAt_snd
    have hu : AnalyticAt ℂ (fun p : ℂ × ℂ => -p.1 - p.2) p := hs.neg.sub ht
    have hr : ∀ L : ℂ × ℂ → ℂ, AnalyticAt ℂ L p → L p ∈ CutPlane →
        AnalyticAt ℂ (fun p => root (L p)) p := fun L hL h =>
      hL.neg.cpow analyticAt_const (neg_mem_slit h)
    have a := hr _ hs hp.1
    have b := hr _ ht hp.2.1
    have c := hr _ hu hp.2.2
    have h1 : AnalyticAt ℂ (fun p : ℂ × ℂ => e1 p.1 p.2 (-p.1 - p.2)) p := (a.add b).add c
    have h1p := e1_re_pos hp.1 hp.2.1 hp.2.2
    have h3 : AnalyticAt ℂ (fun p : ℂ × ℂ => e3 p.1 p.2 (-p.1 - p.2)) p := (a.mul b).mul c
    have hv : AnalyticAt ℂ (fun p : ℂ × ℂ => vk p.1 p.2 (-p.1 - p.2)) p := by
      refine AnalyticAt.inv (((a.inv ?_).add (b.inv ?_)).add (c.inv ?_)) ?_
      · exact ne_of_re_pos (root_re_pos hp.1)
      · exact ne_of_re_pos (root_re_pos hp.2.1)
      · exact ne_of_re_pos (root_re_pos hp.2.2)
      · have := ne_of_re_pos (vk_re_pos hp.1 hp.2.1 hp.2.2)
        intro h; exact this (by unfold vk; exact inv_eq_zero.2 h)
    have hJ : AnalyticAt ℂ (fun p : ℂ × ℂ => Jk p.1 p.2 (-p.1 - p.2)) p :=
      h3.div (h1.pow 3) (pow_ne_zero 3 (ne_of_re_pos h1p))
    refine ⟨h1.clog (Or.inl h1p), hv.clog (Or.inl (vk_re_pos hp.1 hp.2.1 hp.2.2)), ?_⟩
    have hsum : ∀ m : ℕ, AnalyticAt ℂ (fun p : ℂ × ℂ => ∑ k ∈ Finset.range m,
        (8 * Jk p.1 p.2 (-p.1 - p.2)) ^ (k + 1) / ((k : ℂ) + 1)) p := by
      intro m
      induction m with
      | zero => simpa using analyticAt_const
      | succ m ih =>
        simp only [Finset.sum_range_succ]
        exact ih.add (((analyticAt_const.mul hJ).pow (m + 1)).div analyticAt_const
          (Nat.cast_add_one_ne_zero m))
    exact analyticAt_const.mul (hsum n)
  constructor
  · intro p hp
    obtain ⟨h1, -, h3⟩ := key p hp
    exact ((analyticAt_const.mul h1).sub analyticAt_const).sub h3
  · intro p hp
    obtain ⟨-, h2, h3⟩ := key p hp
    exact (analyticAt_const.mul h2).add (analyticAt_const.mul h3)

end QGRf

#print axioms QGRf.En_sq_mul_Xn
#print axioms QGRf.Jk_norm_le
#print axioms QGRf.im_ln_le
#print axioms QGRf.ln_analytic
#print axioms QGRf.e1_fourth
