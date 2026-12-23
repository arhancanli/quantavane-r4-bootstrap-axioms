import QGRfUFin

/-! # Finite `n`: `M_n - M_∞ = Σ c_k z^k` with `|c_k| ≤ η m(s) (k+1)^{-3}`, uniformly in the energy -/

open Metric Set Filter Topology

set_option maxHeartbeats 1000000

namespace QGRf

/-- the value at `n = ∞`, the right side of `rep` -/
noncomputable def Minf (N b s x : ℝ) : ℂ :=
  avg 16 (HR N 1 b) (((Real.log (s * √(1 - √(1 - x ^ 2) ^ 2 / 4)) : ℝ) : ℂ) - ((Real.pi / 2 : ℝ) : ℂ) * Complex.I)
    ((Real.log (s * √(1 - x ^ 2) ^ 2 / (4 - √(1 - x ^ 2) ^ 2)) : ℝ) : ℂ) / ((s ^ 3 * (1 - x ^ 2) / 4 : ℝ) : ℂ)

lemma eG_diff (n : ℕ) {w : ℂ} (hw : ‖w‖ < 1) : DifferentiableAt ℂ (eG n) w := by
  have h : 1 - w ∈ Complex.slitPlane := Or.inl (by
    rw [Complex.sub_re, Complex.one_re]; linarith [Complex.re_le_norm w])
  have h1 : DifferentiableAt ℂ (fun w : ℂ => Complex.log (1 - w)) w := DifferentiableAt.clog (by fun_prop) h
  have h2 : DifferentiableAt ℂ (fun w : ℂ => ∑ k ∈ Finset.range n, w ^ (k + 1) / ((k : ℂ) + 1)) w := by fun_prop
  have h3 := ((h1.const_mul (1 / 2)).neg).sub (h2.const_mul (1 / 2))
  exact h3

lemma Y_real {s z : ℝ} (hs : 0 < s) (h0 : 0 ≤ z) (h1 : z < 1) :
    (((Real.log (s * √(1 - (1 - z) / 4)) : ℝ) : ℂ) - ((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Y1 s (z : ℂ) ∧
    ((Real.log (s * (1 - z) / (4 - (1 - z))) : ℝ) : ℂ) = Y2 s (z : ℂ) := by
  have h2 : 0 < 1 - z := by linarith
  have h3 : 0 < 3 + z := by linarith
  constructor
  · have e : 1 - (1 - z) / 4 = (3 + z) / 4 := by ring
    have h4 : 0 < (3 + z) / 4 := by positivity
    rw [e, Real.log_mul hs.ne' (Real.sqrt_pos.2 h4).ne', Real.log_sqrt h4.le, Y1, Complex.ofReal_add, Complex.ofReal_div,
      Complex.ofReal_log h4.le]
    push_cast; ring
  · have e : 4 - (1 - z) = 3 + z := by ring
    rw [e, Real.log_div (by positivity) h3.ne', Real.log_mul hs.ne' h2.ne', Y2, Complex.ofReal_sub, Complex.ofReal_add,
      Complex.ofReal_log h2.le, Complex.ofReal_log h3.le]
    push_cast; ring

theorem fin {N b : ℝ} (hN : 6 ≤ N) (hb : 0 < b) {η : ℝ} (hη : 0 < η) : ∃ n : ℕ, ∀ s : ℝ, 0 < s → ∃ c : ℕ → ℂ,
    (∀ k, ‖c k‖ ≤ η * mm s / ((k : ℝ) + 1) ^ 3) ∧ ∀ x : ℝ, |x| < 1 →
      HasSum (fun k => c k * (x : ℂ) ^ (2 * k)) (dampPhys n 16 (HR N 1 b) s x - Minf N b s x) := by
  have hN0 : 0 < N := by linarith
  have hG : (1 : ℝ) * (N / 3) ^ (-(7 / 2) : ℝ) ≤ 1 := by
    rw [one_mul]; exact (cn_facts hN le_rfl).2.trans (by norm_num)
  have hP := (profile_HR hN0 one_pos hb hG).1
  obtain ⟨d, q0, hd, hd1, hq, hq1, H⟩ := disc
  obtain ⟨C, hC, hD⟩ := avg_diff hN hb
  obtain ⟨Ct, hCt, hT⟩ := coeff3 hd hd1
  have hp : 0 < 1 - q0 := by linarith
  obtain ⟨C5, hC5⟩ : ∃ C5 : ℝ, C5 = 12 ^ 16 * (1 - q0)⁻¹ := ⟨_, rfl⟩
  have C50 : 0 < C5 := by rw [hC5]; positivity
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show 0 < min (1 / (700 * C5)) (η / (4 * Ct * C * C5)) by positivity) hq1
  have hm1 : q0 ^ m * C5 * 700 < 1 := by
    have := lt_of_lt_of_le hm (min_le_left _ _)
    rw [lt_div_iff₀ (by positivity)] at this; linarith
  have hm2 : Ct * (4 * C * (q0 ^ m * C5)) ≤ η := by
    have := (lt_of_lt_of_le hm (min_le_right _ _)).le
    rw [le_div_iff₀ (by positivity)] at this; linarith
  -- the phase error on the slit disc
  have small : ∀ z ∈ Ud d, ‖eG (m + 15) (jz z)‖ ≤ q0 ^ m * C5 * ‖1 - z‖ ^ 8 ∧ ‖jz z‖ < 1 := fun z hz => by
    obtain ⟨j1, j2, -⟩ := jz_bound hq H hz
    have j3 : ‖jz z‖ < 1 := by linarith
    refine ⟨(eG_le _ j3).trans ?_, j3⟩
    have r : ‖rh z‖ ^ 2 = ‖1 - z‖ := by rw [← norm_pow, rh_sq]
    have a1 : (1 - ‖jz z‖)⁻¹ ≤ (1 - q0)⁻¹ := inv_anti₀ hp (by linarith)
    calc ‖jz z‖ ^ (m + 15 + 1) * (1 - ‖jz z‖)⁻¹ = ‖jz z‖ ^ m * ‖jz z‖ ^ 16 * (1 - ‖jz z‖)⁻¹ := by rw [← pow_add]
      _ ≤ q0 ^ m * (12 * ‖rh z‖) ^ 16 * (1 - q0)⁻¹ := by gcongr
      _ = q0 ^ m * (12 ^ 16 * (1 - q0)⁻¹) * (‖rh z‖ ^ 2) ^ 8 := by ring
      _ = _ := by rw [r, hC5]
  have X94 : ∀ z ∈ Ud d, ‖1 - z‖ ≤ 9 / 4 := fun z hz => by
    have := norm_sub_le (1 : ℂ) z; rw [norm_one] at this; linarith [hz.1]
  refine ⟨m + 15, fun s hs => ?_⟩
  have m0 := mm_pos hs
  let f : ℂ → ℂ := fun z => (avg 16 (HR N 1 b) (Y1 s z + eG (m + 15) (jz z)) (Y2 s z - 2 * eG (m + 15) (jz z)) -
    avg 16 (HR N 1 b) (Y1 s z) (Y2 s z)) / (((s ^ 3 : ℝ) : ℂ) * (1 - z) / 4)
  have ne1 : ∀ z ∈ Ud d, 1 - z ≠ 0 := fun z hz h => hz.2 (by
    have : z = 1 := by linear_combination -h
    rw [this]; simp)
  have hf : DifferentiableOn ℂ f (Ud d) := fun z hz => by
    have z1 : ‖z‖ < 5 / 4 := by linarith [hz.1]
    have zr : -(5 / 4) < z.re := by linarith [neg_le_of_abs_le (Complex.abs_re_le_norm z)]
    have s3 : 3 + z ∈ Complex.slitPlane := Or.inl (by rw [Complex.add_re]; norm_num; linarith)
    have s4 : (3 + z) / 4 ∈ Complex.slitPlane := Or.inl (by
      rw [show (3 + z) / 4 = (3 + z) / ((4 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re, Complex.add_re]; norm_num; linarith)
    have s1 : 1 - z ∈ Complex.slitPlane := by
      have := (cut_slit _).1 hz.2; rwa [neg_sub] at this
    have g1 : DifferentiableAt ℂ (Y1 s) z := by
      have := DifferentiableAt.clog (f := fun z : ℂ => (3 + z) / 4) (x := z) (by fun_prop) s4
      exact ((this.div_const 2).const_add _).sub_const _
    have g2 : DifferentiableAt ℂ (Y2 s) z := by
      have a := DifferentiableAt.clog (f := fun z : ℂ => 1 - z) (x := z) (by fun_prop) s1
      have b := DifferentiableAt.clog (f := fun z : ℂ => 3 + z) (x := z) (by fun_prop) s3
      exact (a.const_add _).sub b
    have g3 : DifferentiableAt ℂ (fun z => eG (m + 15) (jz z)) z :=
      DifferentiableAt.comp (g := eG (m + 15)) (f := jz) z (eG_diff _ (small z hz).2) (jz_diff hz (jz_bound hq H hz).2.2)
    have an := fun p : ℂ × ℂ => (avg_analytic (v := 16) (by norm_num) hP.meas hP.bound p (mem_univ _)).differentiableAt
    have k1 : DifferentiableAt ℂ (fun z => avg 16 (HR N 1 b) (Y1 s z + eG (m + 15) (jz z)) (Y2 s z - 2 * eG (m + 15) (jz z))) z :=
      DifferentiableAt.comp (g := fun p : ℂ × ℂ => avg 16 (HR N 1 b) p.1 p.2)
        (f := fun z : ℂ => (Y1 s z + eG (m + 15) (jz z), Y2 s z - 2 * eG (m + 15) (jz z))) z
        (an (Y1 s z + eG (m + 15) (jz z), Y2 s z - 2 * eG (m + 15) (jz z))) ((g1.add g3).prodMk (g2.sub (g3.const_mul 2)))
    have k2 : DifferentiableAt ℂ (fun z => avg 16 (HR N 1 b) (Y1 s z) (Y2 s z)) z :=
      DifferentiableAt.comp (g := fun p : ℂ × ℂ => avg 16 (HR N 1 b) p.1 p.2) (f := fun z : ℂ => (Y1 s z, Y2 s z)) z (an (Y1 s z, Y2 s z)) (g1.prodMk g2)
    have k3 : DifferentiableAt ℂ (fun z : ℂ => ((s ^ 3 : ℝ) : ℂ) * (1 - z) / 4) z := by fun_prop
    have s30 : ((s ^ 3 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos hs 3).ne'
    exact ((k1.sub k2).div k3 (div_ne_zero (mul_ne_zero s30 (ne1 z hz)) (by norm_num))).differentiableWithinAt
  have hfb : ∀ z ∈ Ud d, ‖f z‖ ≤ 4 * C * (q0 ^ m * C5) * mm s * ‖1 - z‖ ^ 3 := fun z hz => by
    have X0 : 0 < ‖1 - z‖ := norm_pos_iff.2 (ne1 z hz)
    obtain ⟨e1, -⟩ := small z hz
    have δ1 : ‖eG (m + 15) (jz z)‖ < 1 := by
      have : ‖1 - z‖ ^ 8 ≤ 700 := by
        calc _ ≤ (9 / 4 : ℝ) ^ 8 := pow_le_pow_left₀ X0.le (X94 z hz) 8
          _ ≤ _ := by norm_num
      calc _ ≤ q0 ^ m * C5 * 700 := e1.trans (by gcongr)
        _ < 1 := hm1
    have key := hD s d z _ hs hd1 hz δ1
    obtain ⟨X, hX⟩ : ∃ X, X = ‖1 - z‖ := ⟨_, rfl⟩
    rw [← hX] at X0 e1 key ⊢
    have nf : ‖f z‖ = ‖avg 16 (HR N 1 b) (Y1 s z + eG (m + 15) (jz z)) (Y2 s z - 2 * eG (m + 15) (jz z)) -
        avg 16 (HR N 1 b) (Y1 s z) (Y2 s z)‖ / (s ^ 3 * X / 4) := by
      simp only [f]
      rw [norm_div, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), ← hX]; norm_num
    rw [nf, div_le_iff₀ (by positivity)]
    refine le_of_mul_le_mul_right ?_ (pow_pos X0 4)
    calc _ ≤ C * (s ^ 3 * mm s) * (q0 ^ m * C5 * X ^ 8) := key.trans (by gcongr)
      _ = _ := by ring
  obtain ⟨c, hc1, hc2⟩ := hT f hf (4 * C * (q0 ^ m * C5) * mm s) (by positivity) hfb
  refine ⟨c, fun k => (hc1 k).trans ?_, fun x hx => ?_⟩
  · have : Ct * (4 * C * (q0 ^ m * C5) * mm s) ≤ η * mm s := by nlinarith
    gcongr
  · obtain ⟨z, hz⟩ : ∃ z, z = x ^ 2 := ⟨_, rfl⟩
    have h0 : 0 ≤ z := by rw [hz]; positivity
    have h1 : z < 1 := by rw [hz]; exact (sq_lt_one_iff_abs_lt_one x).2 hx
    have S := hc2 (z : ℂ) (by rw [Complex.norm_real, Real.norm_of_nonneg h0]; exact h1)
    have ef : (fun k => c k * (x : ℂ) ^ (2 * k)) = fun k => c k * (z : ℂ) ^ k := by
      funext k; rw [pow_mul, hz]; push_cast; ring
    rw [ef]
    obtain ⟨l1, l2⟩ := phys_logs (m + 15) hs hx
    obtain ⟨y1, y2⟩ := Y_real hs h0 h1
    have r2 : √(1 - x ^ 2) ^ 2 = 1 - z := by rw [← hz, Real.sq_sqrt (by linarith)]
    have ee : eps (m + 15) √(1 - x ^ 2) = eG (m + 15) (jz (z : ℂ)) := by rw [jz_real h1, hz]; rfl
    rw [r2, y1, ee] at l1
    rw [r2, y2, ee] at l2
    have hv : dampPhys (m + 15) 16 (HR N 1 b) s x - Minf N b s x = f (z : ℂ) := by
      rw [dampPhys, l1, l2, Minf, r2, y1, y2, ← sub_div, ← hz]
      simp only [f]; congr 1; push_cast; ring
    rw [hv]; exact S

end QGRf

#print axioms QGRf.fin
