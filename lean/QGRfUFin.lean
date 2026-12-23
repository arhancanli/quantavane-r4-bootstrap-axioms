import QGRfUTay
import QGRfUSer
import Mathlib.Analysis.Complex.Schwarz

/-! # From `n = ∞` to finite `n`: the Taylor coefficients of the difference are small (PROOF.md, (5.1), (6.1)) -/

open Metric Set Filter Topology

set_option maxHeartbeats 1000000

namespace QGRf

/-- `eps` as a function of `w = 8J` -/
noncomputable def eG (n : ℕ) (w : ℂ) : ℂ :=
  -(1 / 2 * Complex.log (1 - w)) - 1 / 2 * ∑ k ∈ Finset.range n, w ^ (k + 1) / ((k : ℂ) + 1)

lemma eG_le (n : ℕ) {w : ℂ} (hw : ‖w‖ < 1) : ‖eG n w‖ ≤ ‖w‖ ^ (n + 1) * (1 - ‖w‖)⁻¹ := by
  have hl : ‖-w‖ < 1 := by rw [norm_neg]; exact hw
  have ht := Complex.norm_log_sub_logTaylor_le n hl
  have e : Complex.logTaylor (n + 1) (-w) = -∑ k ∈ Finset.range n, w ^ (k + 1) / ((k : ℂ) + 1) := by
    rw [Complex.logTaylor, Finset.sum_range_succ', ← Finset.sum_neg_distrib]
    simp only [Nat.cast_zero, div_zero, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : (-1 : ℂ) ^ (k + 1 + 1) * (-w) ^ (k + 1) = -w ^ (k + 1) := by
      rw [neg_pow w, ← mul_assoc, ← pow_add, show k + 1 + 1 + (k + 1) = 2 * (k + 1) + 1 by ring, pow_succ, pow_mul]; norm_num
    rw [this]; push_cast; ring
  rw [e, norm_neg, ← sub_eq_add_neg] at ht
  have e2 : eG n w = -(1 / 2) * (Complex.log (1 - w) - -∑ k ∈ Finset.range n, w ^ (k + 1) / ((k : ℂ) + 1)) := by rw [eG]; ring
  have hn : ‖(-(1 / 2) : ℂ)‖ = 1 / 2 := by rw [norm_neg]; norm_num
  rw [e2, norm_mul, hn]
  have hp : 0 < 1 - ‖w‖ := by linarith
  have h6 : ‖w‖ ^ (n + 1) * (1 - ‖w‖)⁻¹ / ((n : ℝ) + 1) ≤ ‖w‖ ^ (n + 1) * (1 - ‖w‖)⁻¹ :=
    div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have h7 : 0 ≤ ‖w‖ ^ (n + 1) * (1 - ‖w‖)⁻¹ := by positivity
  linarith

noncomputable def rh (z : ℂ) : ℂ := root (z - 1)
noncomputable def jz (z : ℂ) : ℂ := -4 * Complex.I * rh z / (qr (rh z) - Complex.I) ^ 3

lemma rh_sq (z : ℂ) : rh z ^ 2 = 1 - z := by rw [rh, root_sq]; ring

lemma jz_bound {d q0 : ℝ} (hq : 0 < q0) (H : ∀ ρ : ℂ, 0 ≤ ρ.re → ‖1 - ρ ^ 2‖ ≤ 1 + d →
    1 / 2 ≤ ‖qr ρ - Complex.I‖ ^ 2 ∧ 16 * ‖ρ‖ ^ 2 ≤ q0 ^ 2 * (‖qr ρ - Complex.I‖ ^ 2) ^ 3) {z : ℂ} (hz : z ∈ Ud d) :
    ‖jz z‖ ≤ q0 ∧ ‖jz z‖ ≤ 12 * ‖rh z‖ ∧ qr (rh z) - Complex.I ≠ 0 := by
  have hr := root_re_pos hz.2
  obtain ⟨h1, h2⟩ := H (rh z) hr.le (by rw [rh_sq, show 1 - (1 - z) = z by ring]; exact hz.1.le)
  obtain ⟨m, hm⟩ : ∃ m, m = ‖qr (rh z) - Complex.I‖ := ⟨_, rfl⟩
  have m0 : 0 ≤ m := by rw [hm]; exact norm_nonneg _
  rw [← hm] at h1 h2
  have m1 : 0 < m := by rcases m0.eq_or_lt with h | h
                        · rw [← h] at h1; norm_num at h1
                        · exact h
  have e : ‖jz z‖ = 4 * ‖rh z‖ / m ^ 3 := by
    rw [jz, norm_div, norm_mul, norm_mul, Complex.norm_I, norm_pow, ← hm, norm_neg]; norm_num
  have r0 := norm_nonneg (rh z)
  have m3 : 1 / 3 ≤ m ^ 3 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have := pow_le_pow_left₀ (by norm_num) h1 3
    calc (1 / 3 : ℝ) ^ 2 ≤ (1 / 2) ^ 3 := by norm_num
      _ ≤ _ := this
      _ = _ := by ring
  refine ⟨?_, ?_, fun h => ?_⟩
  · rw [e, div_le_iff₀ (by positivity)]
    refine le_of_sq_le_sq ?_ (by positivity)
    calc _ = 16 * ‖rh z‖ ^ 2 := by ring
      _ ≤ _ := h2
      _ = _ := by ring
  · rw [e, div_le_iff₀ (by positivity)]; nlinarith
  · rw [h, norm_zero] at hm; linarith

lemma jz_diff {d : ℝ} {z : ℂ} (hz : z ∈ Ud d) (h : qr (rh z) - Complex.I ≠ 0) : DifferentiableAt ℂ jz z := by
  have hr : 0 < (rh z).re := root_re_pos hz.2
  have s1 : -(z - 1) ∈ Complex.slitPlane := (cut_slit _).1 hz.2
  have d1 : DifferentiableAt ℂ rh z := by
    have : DifferentiableAt ℂ (fun z : ℂ => -(z - 1)) z := by fun_prop
    exact this.cpow_const s1
  have d2 : DifferentiableAt ℂ (fun z => qr (rh z)) z := by
    have : DifferentiableAt ℂ (fun z : ℂ => 1 + rh z) z := (differentiableAt_const _).add d1
    exact this.cpow_const (Or.inl (by rw [Complex.add_re, Complex.one_re]; linarith))
  exact (d1.const_mul _).div ((d2.sub_const _).pow 3) (pow_ne_zero 3 h)

lemma jz_real {z : ℝ} (h1 : z < 1) : jz (z : ℂ) = j8 √(1 - z) := by
  have h : 0 < 1 - z := by linarith
  have r : rh (z : ℂ) = ((√(1 - z) : ℝ) : ℂ) :=
    root_unique h.le (by rw [rh_sq]; push_cast; ring) (root_re_nonneg _)
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = √(1 - z) := ⟨_, rfl⟩
  have ρ0 : 0 ≤ ρ := by rw [hρ]; exact Real.sqrt_nonneg _
  rw [← hρ] at r ⊢
  have q : qr (ρ : ℂ) = ((√(1 + ρ) : ℝ) : ℂ) := by
    rw [qr, Real.sqrt_eq_rpow, Complex.ofReal_cpow (by linarith)]; norm_num
  have ne : ((√(1 + ρ) : ℝ) : ℂ) - Complex.I ≠ 0 := fun h => by
    have := congrArg Complex.im h; simp at this
  rw [jz, r, q]
  exact (eq_div_of_mul_eq (pow_ne_zero 3 ne) (j8_id2 ρ0)).symm

/-! ## The average under a small shift `(δ, -2δ)` -/

lemma avg_shift {Φ : ℝ × ℝ → ℝ} (hm : Measurable Φ) (h1 : ∀ h, |Φ h| ≤ 1) {y1 y2 : ℂ} {M : ℝ}
    (hb : ∀ δ : ℂ, ‖δ‖ ≤ 1 → ‖avg 16 Φ (y1 + δ) (y2 - 2 * δ) - avg 16 Φ y1 y2‖ ≤ M) {δ : ℂ} (hδ : ‖δ‖ < 1) :
    ‖avg 16 Φ (y1 + δ) (y2 - 2 * δ) - avg 16 Φ y1 y2‖ ≤ M * ‖δ‖ := by
  let f : ℂ → ℂ := fun δ => avg 16 Φ (y1 + δ) (y2 - 2 * δ)
  have f0 : f 0 = avg 16 Φ y1 y2 := by simp only [f, add_zero, mul_zero, sub_zero]
  have hd : Differentiable ℂ f := fun δ => by
    have a := (avg_analytic (v := 16) (by norm_num) hm h1 (y1 + δ, y2 - 2 * δ) (mem_univ _)).differentiableAt
    have b : DifferentiableAt ℂ (fun δ : ℂ => (y1 + δ, y2 - 2 * δ)) δ := by fun_prop
    exact DifferentiableAt.comp (g := fun p : ℂ × ℂ => avg 16 Φ p.1 p.2) (f := fun δ : ℂ => (y1 + δ, y2 - 2 * δ)) δ a b
  have := Complex.dist_le_div_mul_dist_of_mapsTo_ball (f := f) (c := 0) (R₁ := 1) (R₂ := M) hd.differentiableOn
    (fun z hz => by
      rw [mem_closedBall, dist_eq_norm, f0]
      exact hb z (mem_ball_zero_iff.1 hz).le) (z := δ) (mem_ball_zero_iff.2 hδ)
  rw [dist_eq_norm, dist_eq_norm, f0, div_one, sub_zero] at this
  exact this

lemma avg_S {Ψ : ℝ × ℝ → ℝ} (hm : Measurable Ψ) (S : Finset (ℝ × ℝ)) {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ h : ℝ × ℝ, |Ψ h| ≤ ∑ e ∈ S, K * Real.exp (e.1 * h.1 + e.2 * h.2)) {y1 y2 : ℂ}
    (i1 : |y1.im| ≤ 10) (i2 : |y2.im| ≤ 10) :
    ‖avg 16 Ψ y1 y2‖ ≤ ∑ e ∈ S, K * Real.exp (8 + 8 * (e.1 ^ 2 + e.2 ^ 2) + (e.1 * y1.re + e.2 * y2.re)) := by
  refine (avg_norm_le (v := 16) (by norm_num) hm S hb y1 y2).2.trans (Finset.sum_le_sum fun e _ => ?_)
  rw [← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK
  have a1 : y1.im ^ 2 ≤ 10 ^ 2 := sq_le_sq' (by linarith [(abs_le.1 i1).1]) (abs_le.1 i1).2
  have a2 : y2.im ^ 2 ≤ 10 ^ 2 := sq_le_sq' (by linarith [(abs_le.1 i2).1]) (abs_le.1 i2).2
  linarith

/-- the two logarithms at `n = ∞`, for complex `z` -/
noncomputable def Y1 (s : ℝ) (z : ℂ) : ℂ := (Real.log s : ℂ) + Complex.log ((3 + z) / 4) / 2 - ((Real.pi / 2 : ℝ) : ℂ) * Complex.I
noncomputable def Y2 (s : ℝ) (z : ℂ) : ℂ := (Real.log s : ℂ) + Complex.log (1 - z) - Complex.log (3 + z)

lemma Y_im (s : ℝ) (z : ℂ) {δ : ℂ} (hδ : ‖δ‖ ≤ 1) : |(Y1 s z + δ).im| ≤ 10 ∧ |(Y2 s z - 2 * δ).im| ≤ 10 := by
  have p := Real.pi_lt_d2
  have p0 := Real.pi_pos
  have d := abs_le.1 ((Complex.abs_im_le_norm δ).trans hδ)
  have a := abs_le.1 (Complex.abs_arg_le_pi ((3 + z) / 4))
  have a' := abs_le.1 (Complex.abs_arg_le_pi (1 - z))
  have a'' := abs_le.1 (Complex.abs_arg_le_pi (3 + z))
  have e1 : (Y1 s z + δ).im = ((3 + z) / 4).arg / 2 - Real.pi / 2 + δ.im := by
    rw [Y1, Complex.add_im, Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im,
      show Complex.log ((3 + z) / 4) / 2 = Complex.log ((3 + z) / 4) / ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_im, Complex.log_im]
    ring
  have e2 : (Y2 s z - 2 * δ).im = (1 - z).arg - (3 + z).arg - 2 * δ.im := by
    rw [Y2, Complex.sub_im, Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.log_im, Complex.log_im,
      show (2 : ℂ) * δ = ((2 : ℝ) : ℂ) * δ by norm_num, Complex.im_ofReal_mul]
    ring
  rw [e1, e2, abs_le, abs_le]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [d.1, d.2, a.1, a.2, a'.1, a'.2, a''.1, a''.2]

lemma Y_re (s : ℝ) {d : ℝ} (hd1 : d ≤ 1 / 4) {z : ℂ} (hz : z ∈ Ud d) {δ : ℂ} (hδ : ‖δ‖ ≤ 1) :
    (Real.log s - 2 ≤ (Y1 s z + δ).re ∧ (Y1 s z + δ).re ≤ Real.log s + 2) ∧
    (Real.log s + Real.log ‖1 - z‖ - 4 ≤ (Y2 s z - 2 * δ).re ∧ (Y2 s z - 2 * δ).re ≤ Real.log s + Real.log ‖1 - z‖ + 2) := by
  have d' := abs_le.1 ((Complex.abs_re_le_norm δ).trans hδ)
  have z1 : ‖z‖ < 5 / 4 := by linarith [hz.1]
  have l1 : 7 / 4 ≤ ‖3 + z‖ := by
    have := norm_sub_norm_le (3 : ℂ) (-z)
    rw [sub_neg_eq_add, norm_neg] at this; norm_num at this; linarith
  have l2 : ‖3 + z‖ ≤ 17 / 4 := by
    have := norm_add_le (3 : ℂ) z
    norm_num at this; linarith
  have n4 : ‖(3 + z) / 4‖ = ‖3 + z‖ / 4 := by rw [norm_div]; norm_num
  have x1 : Real.log (‖3 + z‖ / 4) ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (x := ‖3 + z‖ / 4) (by linarith); linarith
  have x2 : -2 ≤ Real.log (‖3 + z‖ / 4) := by
    have := Real.one_sub_inv_le_log_of_pos (x := ‖3 + z‖ / 4) (by linarith)
    have h : (‖3 + z‖ / 4)⁻¹ ≤ 3 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    linarith
  have x3 : 0 ≤ Real.log ‖3 + z‖ := Real.log_nonneg (by linarith)
  have x4 : Real.log ‖3 + z‖ ≤ 2 := by
    rw [Real.log_le_iff_le_exp (by linarith)]
    have : (1 + 1) ^ 2 ≤ Real.exp 1 ^ 2 := pow_le_pow_left₀ (by norm_num) (Real.add_one_le_exp 1) 2
    have h27 := Real.exp_one_gt_d9
    calc ‖3 + z‖ ≤ 17 / 4 := l2
      _ ≤ (2.7 : ℝ) ^ 2 := by norm_num
      _ ≤ Real.exp 1 ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
      _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
  have e1 : (Y1 s z + δ).re = Real.log s + Real.log (‖3 + z‖ / 4) / 2 + δ.re := by
    rw [Y1, Complex.add_re, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re,
      show Complex.log ((3 + z) / 4) / 2 = Complex.log ((3 + z) / 4) / ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re, Complex.log_re, n4]
    ring
  have e2 : (Y2 s z - 2 * δ).re = Real.log s + Real.log ‖1 - z‖ - Real.log ‖3 + z‖ - 2 * δ.re := by
    rw [Y2, Complex.sub_re, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.log_re, Complex.log_re,
      show (2 : ℂ) * δ = ((2 : ℝ) : ℂ) * δ by norm_num, Complex.re_ofReal_mul]
  rw [e1, e2]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [d'.1, d'.2]

/-- size in energy of the finite-`n` error -/
noncomputable def mm (s : ℝ) : ℝ := if s ≤ 1 then √s else (s ^ 8)⁻¹

lemma mm_pos {s : ℝ} (hs : 0 < s) : 0 < mm s := by
  unfold mm; split_ifs
  · exact Real.sqrt_pos.2 hs
  · positivity

/-- (6.1) before dividing by `P`: the average changes by at most `C ‖δ‖ s³ m(s) ‖1-z‖^{-4 or 1}` -/
theorem avg_diff {N b : ℝ} (hN : 6 ≤ N) (hb : 0 < b) : ∃ C : ℝ, 0 < C ∧ ∀ (s d : ℝ) (z δ : ℂ), 0 < s → d ≤ 1 / 4 → z ∈ Ud d →
    ‖δ‖ < 1 → ‖avg 16 (HR N 1 b) (Y1 s z + δ) (Y2 s z - 2 * δ) - avg 16 (HR N 1 b) (Y1 s z) (Y2 s z)‖ * ‖1 - z‖ ^ 4 ≤
      C * (s ^ 3 * mm s) * ‖δ‖ := by
  have hN0 : 0 < N := by linarith
  have hG : (1 : ℝ) * (N / 3) ^ (-(7 / 2) : ℝ) ≤ 1 := by
    rw [one_mul]; exact (cn_facts hN le_rfl).2.trans (by norm_num)
  obtain ⟨hP, ⟨K1, hK1, hd⟩, K2, hK2, hl⟩ := profile_HR hN0 one_pos hb hG
  obtain ⟨a0, ha0⟩ : ∃ a0, a0 = 2 * 1 * b ^ 2 * ∫ ν, ν ^ (-(3 / 2) : ℝ) ∂(muN N) := ⟨_, rfl⟩
  rw [← ha0] at hl
  refine ⟨2 * K1 * Real.exp 200 + 6 * K2 * Real.exp 200 * 250 + 1, by positivity, fun s d z δ hs hd1 hz hδ => ?_⟩
  have n0 : 0 < ‖1 - z‖ := norm_pos_iff.2 fun h => hz.2 (by
    have : z = 1 := by linear_combination -h
    rw [this]; simp)
  have n1 : ‖1 - z‖ ≤ 9 / 4 := by
    have := norm_sub_le (1 : ℂ) z; rw [norm_one] at this; linarith [hz.1]
  obtain ⟨X, hX⟩ : ∃ X, X = ‖1 - z‖ := ⟨_, rfl⟩
  rw [← hX] at n0 n1 ⊢
  have ls := Real.exp_log hs
  have lX := Real.exp_log n0
  have δ0 := norm_nonneg δ
  have m0 := mm_pos hs
  have big : 0 < Real.exp 200 := Real.exp_pos _
  rcases le_or_gt s 1 with h1 | h1
  · -- low energy: only the rest of the profile sees the shift
    have ls0 : Real.log s ≤ 0 := Real.log_nonpos hs.le h1
    have lX1 : Real.log X ≤ 5 / 4 := by have := Real.log_le_sub_one_of_pos n0; linarith
    have hm : Measurable (lowRest a0 (HR N 1 b)) := by
      unfold lowRest; exact (hP.meas.sub measurable_const).add (by fun_prop)
    have G : ∀ δ : ℂ, ‖δ‖ ≤ 1 → ‖avg 16 (lowRest a0 (HR N 1 b)) (Y1 s z + δ) (Y2 s z - 2 * δ)‖ ≤ 3 * K2 * Real.exp 200 * (√s ^ 7 * X) := fun δ hδ => by
      obtain ⟨i1, i2⟩ := Y_im s z hδ
      obtain ⟨⟨r1, r2⟩, r3, r4⟩ := Y_re s hd1 hz hδ
      rw [← hX] at r3 r4
      refine (avg_S hm _ hK2 (fun h => hl h) i1 i2).trans ?_
      have t : ∀ e ∈ ({(5 / 2, 1), (2, 3 / 2), (0, 4)} : Finset (ℝ × ℝ)), K2 * Real.exp (8 + 8 * (e.1 ^ 2 + e.2 ^ 2) +
          (e.1 * (Y1 s z + δ).re + e.2 * (Y2 s z - 2 * δ).re)) ≤ K2 * Real.exp 200 * (√s ^ 7 * X) := fun e he => by
        have ex : √s ^ 7 * X = Real.exp (7 / 2 * Real.log s + Real.log X) := by
          rw [Real.exp_add, lX, show 7 / 2 * Real.log s = ((7 : ℕ) : ℝ) * (Real.log s / 2) by push_cast; ring, Real.exp_nat_mul,
            ← Real.log_sqrt hs.le, Real.exp_log (Real.sqrt_pos.2 hs)]
        rw [ex, mul_assoc, ← Real.exp_add]
        generalize (Y1 s z + δ).re = ρ1 at r1 r2 ⊢
        generalize (Y2 s z - 2 * δ).re = ρ2 at r3 r4 ⊢
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK2
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl <;> norm_num <;> linarith
      calc _ ≤ ∑ _e ∈ ({(5 / 2, 1), (2, 3 / 2), (0, 4)} : Finset (ℝ × ℝ)), K2 * Real.exp 200 * (√s ^ 7 * X) := Finset.sum_le_sum t
        _ ≤ 3 * (K2 * Real.exp 200 * (√s ^ 7 * X)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast Finset.card_le_three
        _ = _ := by ring
    have D : ∀ δ : ℂ, avg 16 (HR N 1 b) (Y1 s z + δ) (Y2 s z - 2 * δ) - avg 16 (HR N 1 b) (Y1 s z) (Y2 s z) =
        avg 16 (lowRest a0 (HR N 1 b)) (Y1 s z + δ) (Y2 s z - 2 * δ) - avg 16 (lowRest a0 (HR N 1 b)) (Y1 s z + 0) (Y2 s z - 2 * 0) := fun δ => by
      rw [avg_split (by norm_num) hP.meas hP.bound a0 (Y1 s z + δ), avg_split (by norm_num) hP.meas hP.bound a0 (Y1 s z)]
      have : Complex.exp (Y1 s z + δ) ^ 2 * Complex.exp (Y2 s z - 2 * δ) = Complex.exp (Y1 s z) ^ 2 * Complex.exp (Y2 s z) := by
        rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
      rw [this, add_zero, mul_zero, sub_zero]; ring
    have R := avg_shift hP.meas hP.bound (y1 := Y1 s z) (y2 := Y2 s z) (M := 6 * K2 * Real.exp 200 * (√s ^ 7 * X)) (fun δ hδ => by
      rw [D δ]
      refine (norm_sub_le _ _).trans ?_
      have g1 := G δ hδ
      have g2 := G 0 (by simp)
      linarith) hδ
    have em : mm s = √s := by rw [mm, if_pos h1]
    have e7 : √s ^ 7 = s ^ 3 * √s := by
      calc √s ^ 7 = (√s ^ 2) ^ 3 * √s := by ring
        _ = _ := by rw [Real.sq_sqrt hs.le]
    have X5 : X ^ 5 ≤ 250 := by
      calc X ^ 5 ≤ (9 / 4 : ℝ) ^ 5 := pow_le_pow_left₀ n0.le n1 5
        _ ≤ _ := by norm_num
    rw [em]
    have rs := Real.sqrt_nonneg s
    calc _ ≤ 6 * K2 * Real.exp 200 * (√s ^ 7 * X) * ‖δ‖ * X ^ 4 := by gcongr
      _ = 6 * K2 * Real.exp 200 * X ^ 5 * (s ^ 3 * √s) * ‖δ‖ := by rw [e7]; ring
      _ ≤ 6 * K2 * Real.exp 200 * 250 * (s ^ 3 * √s) * ‖δ‖ := by gcongr
      _ ≤ _ := by gcongr; nlinarith [mul_nonneg hK1 big.le]
  · -- high energy: decay of the profile
    have ls0 : 0 ≤ Real.log s := Real.log_nonneg h1.le
    have G : ∀ δ : ℂ, ‖δ‖ ≤ 1 → ‖avg 16 (HR N 1 b) (Y1 s z + δ) (Y2 s z - 2 * δ)‖ ≤ K1 * Real.exp 200 * ((s ^ 5)⁻¹ * (X ^ 4)⁻¹) := fun δ hδ => by
      obtain ⟨i1, i2⟩ := Y_im s z hδ
      obtain ⟨⟨r1, r2⟩, r3, r4⟩ := Y_re s hd1 hz hδ
      rw [← hX] at r3 r4
      refine (avg_S hP.meas {((-1 : ℝ), (-4 : ℝ))} hK1 (fun h => by simpa using hd h) i1 i2).trans ?_
      rw [Finset.sum_singleton]
      have ex : (s ^ 5)⁻¹ * (X ^ 4)⁻¹ = Real.exp (-(5 * Real.log s) + -(4 * Real.log X)) := by
        rw [Real.exp_add, Real.exp_neg, Real.exp_neg, show 5 * Real.log s = ((5 : ℕ) : ℝ) * Real.log s by norm_num,
          show 4 * Real.log X = ((4 : ℕ) : ℝ) * Real.log X by norm_num, Real.exp_nat_mul, Real.exp_nat_mul, ls, lX]
      rw [ex, mul_assoc, ← Real.exp_add]
      generalize (Y1 s z + δ).re = ρ1 at r1 r2 ⊢
      generalize (Y2 s z - 2 * δ).re = ρ2 at r3 r4 ⊢
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK1
      norm_num; linarith
    have R := avg_shift hP.meas hP.bound (y1 := Y1 s z) (y2 := Y2 s z) (M := 2 * K1 * Real.exp 200 * ((s ^ 5)⁻¹ * (X ^ 4)⁻¹)) (fun δ hδ => by
      refine (norm_sub_le _ _).trans ?_
      have g1 := G δ hδ
      have g2 := G 0 (by simp)
      rw [add_zero, mul_zero, sub_zero] at g2
      linarith) hδ
    have em : mm s = (s ^ 8)⁻¹ := by rw [mm, if_neg (not_le.2 h1)]
    rw [em]
    calc _ ≤ 2 * K1 * Real.exp 200 * ((s ^ 5)⁻¹ * (X ^ 4)⁻¹) * ‖δ‖ * X ^ 4 := by gcongr
      _ = 2 * K1 * Real.exp 200 * (s ^ 3 * (s ^ 8)⁻¹) * ‖δ‖ := by field_simp
      _ ≤ _ := by gcongr; nlinarith [mul_nonneg hK2 big.le]

end QGRf

#print axioms QGRf.jz_bound
#print axioms QGRf.jz_real
#print axioms QGRf.avg_diff
