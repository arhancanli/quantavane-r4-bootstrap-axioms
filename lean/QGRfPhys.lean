import QGRfFlat
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! # The two logarithms at `s + i0` (Lemma E of the paper, with an explicit error)

With `ρ = √(1-x²)`: `ln E_n = ln E - iπ/2 + ε_n(ρ)`, `ln X_n = ln X - 2 ε_n(ρ)` exactly, where
`E = s √(1-ρ²/4)`, `X = s ρ²/(4-ρ²)`, and `|ε_n| ≤ (5/2) |8J|^(n+1)`, `|8J| ≤ min(4/5, 3ρ/2)`. -/

open Set Filter Topology

namespace QGRf

/-- `8J` at `s + i0` -/
noncomputable def j8 (ρ : ℝ) : ℂ :=
  4 * ρ * ((3 * ρ + 2) + Complex.I * ((√(1 + ρ) : ℝ) : ℂ) * (2 - ρ)) / (2 + ρ) ^ 3

/-- the phase error -/
noncomputable def eps (n : ℕ) (ρ : ℝ) : ℂ :=
  -(1 / 2 * Complex.log (1 - j8 ρ)) - 1 / 2 * ∑ k ∈ Finset.range n, (j8 ρ) ^ (k + 1) / ((k : ℂ) + 1)

lemma qsq {ρ : ℝ} (h : 0 ≤ ρ) : ((√(1 + ρ) : ℝ) : ℂ) ^ 2 = 1 + ρ := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]; push_cast; ring

lemma two_ne {ρ : ℝ} (h : 0 ≤ ρ) : (2 + (ρ : ℂ)) ≠ 0 := by
  have : (0 : ℝ) < 2 + ρ := by linarith
  exact_mod_cast this.ne'

lemma j8_id1 {ρ : ℝ} (h : 0 ≤ ρ) :
    (1 - j8 ρ) * (2 * ((√(1 + ρ) : ℝ) : ℂ) + Complex.I * ρ) ^ 2 = 4 - (ρ : ℂ) ^ 2 := by
  have hq := qsq h
  have h2 := pow_ne_zero 3 (two_ne h)
  have hI := Complex.I_sq
  rw [j8]
  generalize ((√(1 + ρ) : ℝ) : ℂ) = q at *
  generalize (ρ : ℂ) = r at *
  generalize Complex.I = I at *
  rw [one_sub_div h2, div_mul_eq_mul_div, div_eq_iff h2]
  linear_combination ((16)*q^1*I^1*r^2 + (-32)*q^1*I^1*r^1 + (16)*q^0*I^2*r^3 + (-32)*q^0*I^2*r^2 + (4)*q^0*I^0*r^3 + (-24)*q^0*I^0*r^2 + (16)*q^0*I^0*r^1 + (32)*q^0*I^0*r^0) * hq + ((-8)*q^1*I^1*r^3 + (4)*q^1*I^1*r^4 + (-24)*q^0*I^0*r^2 + (-12)*q^0*I^0*r^3 + (10)*q^0*I^0*r^4 + (1)*q^0*I^0*r^5) * hI

lemma j8_id2 {ρ : ℝ} (h : 0 ≤ ρ) :
    j8 ρ * (((√(1 + ρ) : ℝ) : ℂ) - Complex.I) ^ 3 = -4 * Complex.I * ρ := by
  have hq := qsq h
  have h2 := pow_ne_zero 3 (two_ne h)
  have hI := Complex.I_sq
  rw [j8]
  generalize ((√(1 + ρ) : ℝ) : ℂ) = q at *
  generalize (ρ : ℂ) = r at *
  generalize Complex.I = I at *
  rw [div_mul_eq_mul_div, div_eq_iff h2]
  linear_combination ((-4)*q^2*I^1*r^2 + (8)*q^2*I^1*r^1 + (12)*q^1*I^2*r^2 + (-24)*q^1*I^2*r^1 + (12)*q^1*I^0*r^2 + (8)*q^1*I^0*r^1 + (-12)*q^0*I^3*r^2 + (24)*q^0*I^3*r^1 + (-4)*q^0*I^1*r^3 + (-32)*q^0*I^1*r^2 + (-16)*q^0*I^1*r^1) * hq + ((-8)*q^1*I^2*r^1 + (4)*q^1*I^2*r^2 + (16)*q^0*I^1*r^1 + (-12)*q^0*I^1*r^3 + (20)*q^1*I^0*r^2 + (12)*q^1*I^0*r^3 + (8)*q^1*I^0*r^1) * hI

lemma j8_norm_sq {ρ : ℝ} (h : 0 ≤ ρ) : ‖j8 ρ‖ ^ 2 = 16 * ρ ^ 2 / (2 + ρ) ^ 3 := by
  have hs : √(1 + ρ) ^ 2 = 1 + ρ := Real.sq_sqrt (by linarith)
  have e : j8 ρ = ((4 * ρ / (2 + ρ) ^ 3 : ℝ) : ℂ) * (((3 * ρ + 2 : ℝ) : ℂ)
      + ((√(1 + ρ) * (2 - ρ) : ℝ) : ℂ) * Complex.I) := by
    rw [j8]; push_cast; ring
  have h2 : (0 : ℝ) < 2 + ρ := by linarith
  rw [e, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_add_mul_I]
  have : (3 * ρ + 2) ^ 2 + (√(1 + ρ) * (2 - ρ)) ^ 2 = (2 + ρ) ^ 3 := by rw [mul_pow, hs]; ring
  rw [this]; field_simp; try ring

lemma j8_le {ρ : ℝ} (h : 0 ≤ ρ) (h1 : ρ ≤ 1) : ‖j8 ρ‖ ≤ 4 / 5 ∧ ‖j8 ρ‖ ≤ 3 / 2 * ρ := by
  have e := j8_norm_sq h
  have h2 : (0 : ℝ) < (2 + ρ) ^ 3 := by positivity
  constructor
  · apply le_of_sq_le_sq _ (by norm_num)
    rw [e, div_le_iff₀ h2]
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (by nlinarith : (0 : ℝ) ≤ 8 + 20 * ρ - ρ ^ 2), sq_nonneg ρ]
  · apply le_of_sq_le_sq _ (by positivity)
    rw [e, div_le_iff₀ h2]
    have : (8 : ℝ) ≤ (2 + ρ) ^ 3 := by nlinarith [pow_nonneg h 2, pow_nonneg h 3]
    nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg ρ)]

lemma one_sub_j8_re {ρ : ℝ} (h : 0 ≤ ρ) (h1 : ρ ≤ 1) : 0 < (1 - j8 ρ).re := by
  have := (Complex.re_le_norm (j8 ρ)).trans (j8_le h h1).1
  rw [Complex.sub_re, Complex.one_re]; linarith

/-- **The phase error is exponentially small in `n`, and of order `ρ^{n+1}` in the forward direction.** -/
theorem eps_le (n : ℕ) {ρ : ℝ} (h : 0 ≤ ρ) (h1 : ρ ≤ 1) : ‖eps n ρ‖ ≤ 5 / 2 * ‖j8 ρ‖ ^ (n + 1) := by
  have hz := (j8_le h h1).1
  have hl : ‖-j8 ρ‖ < 1 := by rw [norm_neg]; linarith
  have ht := Complex.norm_log_sub_logTaylor_le n hl
  have e : Complex.logTaylor (n + 1) (-j8 ρ)
      = -∑ k ∈ Finset.range n, (j8 ρ) ^ (k + 1) / ((k : ℂ) + 1) := by
    rw [Complex.logTaylor, Finset.sum_range_succ', ← Finset.sum_neg_distrib]
    simp only [Nat.cast_zero, div_zero, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : (-1 : ℂ) ^ (k + 1 + 1) * (-j8 ρ) ^ (k + 1) = -(j8 ρ) ^ (k + 1) := by
      rw [neg_pow (j8 ρ), ← mul_assoc, ← pow_add, show k + 1 + 1 + (k + 1) = 2 * (k + 1) + 1 by ring,
        pow_succ, pow_mul]; norm_num
    rw [this]; push_cast; ring
  rw [e, norm_neg, ← sub_eq_add_neg] at ht
  have e2 : eps n ρ = -(1 / 2) * (Complex.log (1 - j8 ρ)
      - -∑ k ∈ Finset.range n, (j8 ρ) ^ (k + 1) / ((k : ℂ) + 1)) := by rw [eps]; ring
  have hn : ‖(-(1 / 2) : ℂ)‖ = 1 / 2 := by rw [norm_neg]; norm_num
  rw [e2, norm_mul, hn]
  have hp : 0 < 1 - ‖j8 ρ‖ := by linarith
  have h5 : (1 - ‖j8 ρ‖)⁻¹ ≤ 5 := by
    rw [inv_le_comm₀ hp (by norm_num)]; linarith
  have h6 : ‖j8 ρ‖ ^ (n + 1) * (1 - ‖j8 ρ‖)⁻¹ / ((n : ℝ) + 1) ≤ ‖j8 ρ‖ ^ (n + 1) * 5 := by
    refine (div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])).trans ?_
    gcongr
  linarith

/-! ## The physical point -/

lemma arg_half {z : ℂ} (h : 0 < z.re) : |z.arg| < Real.pi / 2 :=
  Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl h)

lemma int_zero_of {V : ℂ} (h : Complex.exp V = 1) (h1 : V.im < 2 * Real.pi) (h2 : -(2 * Real.pi) < V.im) :
    V = 0 := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h
  have hk2 : V.im = k * (2 * Real.pi) := by rw [hk]; simp
  have hpi := Real.pi_pos
  have c1 : (k : ℝ) < 1 := by by_contra h'; push_neg at h'; nlinarith
  have c2 : (-1 : ℝ) < k := by by_contra h'; push_neg at h'; nlinarith
  have d1 : k < 1 := by exact_mod_cast c1
  have d2 : -1 < k := by exact_mod_cast c2
  have : k = 0 := by omega
  rw [hk, this]; simp

/-- **Lemma E of the paper as an exact identity.** -/
theorem phys_logs (n : ℕ) {s x : ℝ} (hs : 0 < s) (hx : |x| < 1) :
    lnEr n (rphys s x) = ((Real.log (s * √(1 - √(1 - x ^ 2) ^ 2 / 4)) : ℝ) : ℂ)
      - ((Real.pi / 2 : ℝ) : ℂ) * Complex.I + eps n (√(1 - x ^ 2)) ∧
    lnXr n (rphys s x) = ((Real.log (s * √(1 - x ^ 2) ^ 2 / (4 - √(1 - x ^ 2) ^ 2)) : ℝ) : ℂ)
      - 2 * eps n (√(1 - x ^ 2)) := by
  obtain ⟨hx1, hx2⟩ := abs_lt.1 hx
  have hy : 0 < 1 - x ^ 2 := by nlinarith
  set ρ := √(1 - x ^ 2) with hρ
  have ρ0 : 0 < ρ := Real.sqrt_pos.2 hy
  have ρs : ρ ^ 2 = 1 - x ^ 2 := Real.sq_sqrt hy.le
  have ρ1 : ρ ≤ 1 := by nlinarith [sq_nonneg x]
  set q := √(1 + ρ) with hq
  have q0 : 0 < q := Real.sqrt_pos.2 (by linarith)
  have qs : q ^ 2 = 1 + ρ := Real.sq_sqrt (by linarith)
  set S := √s with hS
  have S0 : 0 < S := Real.sqrt_pos.2 hs
  have Ss : S ^ 2 = s := Real.sq_sqrt hs.le
  have ha : 0 < s / 2 * (1 - x) := mul_pos (by linarith) (by linarith)
  have hb : 0 < s / 2 * (1 + x) := mul_pos (by linarith) (by linarith)
  set B := √(s / 2 * (1 - x)) with hB
  set C := √(s / 2 * (1 + x)) with hC
  have B0 : 0 < B := Real.sqrt_pos.2 ha
  have C0 : 0 < C := Real.sqrt_pos.2 hb
  have hBC : B * C = s * ρ / 2 := by
    rw [hB, hC, ← Real.sqrt_mul ha.le, show s / 2 * (1 - x) * (s / 2 * (1 + x)) = (s / 2) ^ 2 * (1 - x ^ 2) by
      ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith), ← hρ]; ring
  have hsum : B + C = S * q := by
    have h1 : (B + C) ^ 2 = (S * q) ^ 2 := by
      have b2 : B ^ 2 = s / 2 * (1 - x) := Real.sq_sqrt ha.le
      have c2 : C ^ 2 = s / 2 * (1 + x) := Real.sq_sqrt hb.le
      rw [mul_pow, Ss, qs]; nlinarith
    exact (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).1 h1
  have cBC : (B : ℂ) * C = s * ρ / 2 := by exact_mod_cast hBC
  have csum : (B : ℂ) + C = S * q := by exact_mod_cast hsum
  have cS : (S : ℂ) ^ 2 = s := by exact_mod_cast Ss
  have cS0 : (S : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 S0.ne'
  have cρ0 : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ρ0.ne'
  have cB0 : (B : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 B0.ne'
  have cC0 : (C : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 C0.ne'
  have hI := Complex.I_sq
  have id1 := j8_id1 ρ0.le
  have id2 := j8_id2 ρ0.le
  rw [← hq] at id1 id2
  have jr := one_sub_j8_re ρ0.le ρ1
  have jne := ne_of_re_pos jr
  have k2 : ∀ z : ℂ, Complex.exp (2 * z) = Complex.exp z ^ 2 := fun z => by
    rw [← Complex.exp_nat_mul]; norm_num
  have e1 : (rphys s x).1 + (rphys s x).2.1 + (rphys s x).2.2 = S * ((q : ℂ) - Complex.I) := by
    simp only [rphys, ← hB, ← hC, ← hS]; linear_combination csum
  have qI : ((q : ℂ) - Complex.I) ≠ 0 := ne_of_re_pos (by simpa using q0)
  have hJ : 8 * Jr (rphys s x) = j8 ρ := by
    rw [Jr, e1]
    have e3 : (rphys s x).1 * (rphys s x).2.1 * (rphys s x).2.2 = -Complex.I * S * (s * ρ / 2) := by
      simp only [rphys, ← hB, ← hC, ← hS]; linear_combination (-Complex.I * S) * cBC
    rw [e3, mul_div_assoc', div_eq_iff (pow_ne_zero 3 (mul_ne_zero cS0 qI)), mul_pow]
    linear_combination (-(S : ℂ) ^ 3) * id2 + (4 * Complex.I * S * ρ) * cS
  have hP : Pr n (rphys s x) = -(1 / 2 * Complex.log (1 - j8 ρ)) - eps n ρ := by
    rw [Pr, hJ, eps]; ring
  have a1 := abs_lt.1 (arg_half jr)
  have hpi := Real.pi_pos
  constructor
  · have r1 : 0 < ((S : ℂ) * ((q : ℂ) - Complex.I)).re := by
      rw [Complex.re_ofReal_mul]; simpa using mul_pos S0 q0
    have r2 : ((S : ℂ) * ((q : ℂ) - Complex.I)).im < 0 := by
      rw [Complex.im_ofReal_mul]; simpa using S0
    have a2 := abs_lt.1 (arg_half r1)
    have a3 : ((S : ℂ) * ((q : ℂ) - Complex.I)).arg < 0 := Complex.arg_neg_iff.2 r2
    have hpos : 0 < 1 - ρ ^ 2 / 4 := by nlinarith
    set E := s * √(1 - ρ ^ 2 / 4) with hE
    have E0 : 0 < E := mul_pos hs (Real.sqrt_pos.2 hpos)
    have Es : (E : ℂ) ^ 2 = s ^ 2 * (1 - ρ ^ 2 / 4) := by
      have : E ^ 2 = s ^ 2 * (1 - ρ ^ 2 / 4) := by rw [hE, mul_pow, Real.sq_sqrt hpos.le]
      exact_mod_cast this
    have hexp : Complex.exp (2 * (2 * Complex.log ((S : ℂ) * ((q : ℂ) - Complex.I)) - Complex.log 2)
        + Complex.log (1 - j8 ρ) - 2 * ((Real.log E : ℝ) : ℂ) + Real.pi * Complex.I) = 1 := by
      rw [Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_sub, Complex.exp_add, k2, k2,
        Complex.exp_sub, k2, Complex.exp_log (ne_of_re_pos r1), Complex.exp_log two_ne_zero,
        Complex.exp_log jne, ← Complex.ofReal_exp, Real.exp_log E0, Es]
      have hd : ((s : ℂ) ^ 2 * (1 - ρ ^ 2 / 4)) ≠ 0 := by
        rw [← Es]; exact pow_ne_zero 2 (Complex.ofReal_ne_zero.2 E0.ne')
      rw [div_mul_eq_mul_div, div_eq_iff hd]
      have e4 : (2 * (q : ℂ) + Complex.I * ρ) ^ 2 = -((q : ℂ) - Complex.I) ^ 4 := by
        have cq : (q : ℂ) ^ 2 = 1 + ρ := by exact_mod_cast qs
        have hr : (ρ : ℂ) = (q : ℂ) ^ 2 - 1 := by rw [cq]; ring
        have e5 : 2 * (q : ℂ) + Complex.I * ((q : ℂ) ^ 2 - 1) = Complex.I * ((q : ℂ) - Complex.I) ^ 2 := by
          linear_combination (2 * (q : ℂ) - Complex.I) * hI
        rw [hr, e5]; linear_combination ((q : ℂ) - Complex.I) ^ 4 * hI
      rw [e4] at id1
      linear_combination ((S : ℂ) ^ 4 / 4) * id1 + ((S : ℂ) ^ 2 + s) * (4 - (ρ : ℂ) ^ 2) / 4 * cS
    have l2 : (Complex.log 2).im = 0 := by
      rw [Complex.log_im, show (2 : ℂ) = ((2 : ℝ) : ℂ) by push_cast; rfl]
      exact Complex.arg_ofReal_of_nonneg (by norm_num)
    have l3 : (2 : ℂ).arg = 0 := by rw [← Complex.log_im]; exact l2
    have him : (2 * (2 * Complex.log ((S : ℂ) * ((q : ℂ) - Complex.I)) - Complex.log 2)
        + Complex.log (1 - j8 ρ) - 2 * ((Real.log E : ℝ) : ℂ) + Real.pi * Complex.I).im
        = 4 * ((S : ℂ) * ((q : ℂ) - Complex.I)).arg + (1 - j8 ρ).arg + Real.pi := by
      simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.log_im, l3, Complex.ofReal_im,
        Complex.ofReal_re, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]; ring
    have h0 := int_zero_of hexp (by rw [him]; linarith [a1.2]) (by rw [him]; linarith [a1.1, a2.1])
    rw [lnEr, e1, hP]
    push_cast
    linear_combination (1 / 2 : ℂ) * h0
  · have hinv : (rphys s x).1⁻¹ + (rphys s x).2.1⁻¹ + (rphys s x).2.2⁻¹
        = (2 * q + Complex.I * ρ) / (S * ρ) := by
      have h1 : ((B : ℂ))⁻¹ + (C : ℂ)⁻¹ = (S * q) / (s * ρ / 2) := by
        rw [← csum, ← cBC]; field_simp; ring
      have h2 : (-Complex.I * (S : ℂ))⁻¹ = Complex.I / S := by
        rw [mul_inv, inv_neg, Complex.inv_I, neg_neg]; rfl
      simp only [rphys, ← hB, ← hC, ← hS]
      rw [add_assoc, h1, h2, ← cS]; field_simp; ring
    have d1 : (2 * (q : ℂ) + Complex.I * ρ) ≠ 0 := ne_of_re_pos (by simpa using q0)
    have rv : 0 < ((2 * (q : ℂ) + Complex.I * ρ) / (S * ρ)).re := by
      rw [show (S : ℂ) * ρ = ((S * ρ : ℝ) : ℂ) by push_cast; ring, Complex.div_ofReal_re]
      exact div_pos (by simpa using q0) (mul_pos S0 ρ0)
    have rv' := inv_re_pos rv
    have a2 := abs_lt.1 (arg_half rv')
    have hden : 0 < 4 - ρ ^ 2 := by nlinarith
    have hden' : (4 - (ρ : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hden.ne'
    have X0 : 0 < s * ρ ^ 2 / (4 - ρ ^ 2) := by positivity
    have hexp : Complex.exp (2 * Complex.log ((2 * (q : ℂ) + Complex.I * ρ) / (S * ρ))⁻¹
        - Complex.log (1 - j8 ρ) - ((Real.log (s * ρ ^ 2 / (4 - ρ ^ 2)) : ℝ) : ℂ)) = 1 := by
      rw [Complex.exp_sub, Complex.exp_sub, k2, Complex.exp_log (ne_of_re_pos rv'),
        Complex.exp_log jne, ← Complex.ofReal_exp, Real.exp_log X0, inv_div]
      have e6 : ((s * ρ ^ 2 / (4 - ρ ^ 2) : ℝ) : ℂ)
          = (S : ℂ) ^ 2 * ρ ^ 2 / ((1 - j8 ρ) * (2 * (q : ℂ) + Complex.I * ρ) ^ 2) := by
        rw [id1, cS]; push_cast; ring
      rw [e6]
      clear e6 id1 a2 rv' rv hinv
      generalize 1 - j8 ρ = w at jne ⊢
      generalize 2 * (q : ℂ) + Complex.I * ρ = z at d1 ⊢
      field_simp
    have him : (2 * Complex.log ((2 * (q : ℂ) + Complex.I * ρ) / (S * ρ))⁻¹
        - Complex.log (1 - j8 ρ) - ((Real.log (s * ρ ^ 2 / (4 - ρ ^ 2)) : ℝ) : ℂ)).im
        = 2 * (((2 * (q : ℂ) + Complex.I * ρ) / (S * ρ))⁻¹).arg - (1 - j8 ρ).arg := by
      simp only [Complex.sub_im, Complex.mul_im, Complex.log_im, Complex.ofReal_im, Complex.re_ofNat,
        Complex.im_ofNat]; ring
    have h0 := int_zero_of hexp (by rw [him]; linarith [a1.1, a2.2]) (by rw [him]; linarith [a1.2, a2.1])
    rw [lnXr, hinv, hP]
    linear_combination h0

end QGRf

#print axioms QGRf.eps_le
#print axioms QGRf.phys_logs
