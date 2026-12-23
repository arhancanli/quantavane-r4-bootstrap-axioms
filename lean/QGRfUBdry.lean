import QGRfUW
import QGRfPhys

/-! # The energy factor up to the imaginary axis (PROOF.md, representation at `n = ∞`)

`sq y = -i √(-(1+y²))` is the square root of `1+y²` with non-negative real part, continuous on the CLOSED
quadrant `Re y ≥ 0`, `Im y ≤ 0`. -/

open Set Filter Topology

namespace QGRf

noncomputable def sq (y : ℂ) : ℂ := -Complex.I * (-(1 + y ^ 2)) ^ (1 / 2 : ℂ)
def Quad : Set ℂ := {y | 0 ≤ y.re ∧ y.im ≤ 0}

lemma sq_sq (y : ℂ) : sq y ^ 2 = 1 + y ^ 2 := by
  have h : ((-(1 + y ^ 2)) ^ (1 / 2 : ℂ)) ^ 2 = -(1 + y ^ 2) := by rw [← Complex.cpow_nat_mul]; norm_num
  rw [sq, mul_pow, h, neg_sq, Complex.I_sq]; ring

lemma arg_im {y : ℂ} (hy : y ∈ Quad) : 0 ≤ (-(1 + y ^ 2)).im := by
  have : (-(1 + y ^ 2)).im = -(2 * (y.re * y.im)) := by simp [pow_two]; ring
  rw [this]; nlinarith [mul_nonneg hy.1 (neg_nonneg.2 hy.2)]

lemma sq_re {y : ℂ} (hy : y ∈ Quad) : 0 ≤ (sq y).re := by
  have hu := arg_im hy
  rw [sq]
  set u := -(1 + y ^ 2)
  have e : (-Complex.I * u ^ (1 / 2 : ℂ)).re = (u ^ (1 / 2 : ℂ)).im := by simp
  rw [e]
  rcases eq_or_ne u 0 with h | h
  · rw [h, Complex.zero_cpow (by norm_num)]; simp
  · rw [Complex.cpow_def_of_ne_zero h, Complex.exp_im]
    have a0 := Complex.arg_nonneg_iff.2 hu
    have a1 := Complex.arg_le_pi u
    have e2 : (Complex.log u * (1 / 2)).im = u.arg / 2 := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.im_mul_ofReal, Complex.log_im]; ring
    rw [e2]
    exact mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))

/-- the root with non-negative real part is unique when the square is a non-negative real number -/
lemma root_unique {w : ℂ} {r : ℝ} (hr : 0 ≤ r) (h : w ^ 2 = (r : ℂ)) (h0 : 0 ≤ w.re) : w = ((√r : ℝ) : ℂ) := by
  have e : w ^ 2 = ((√r : ℝ) : ℂ) ^ 2 := by rw [h, ← Complex.ofReal_pow, Real.sq_sqrt hr]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 e with h1 | h1
  · exact h1
  · have h2 : w.re = -√r := by rw [h1]; simp
    have h3 : √r = 0 := le_antisymm (by linarith) (Real.sqrt_nonneg r)
    rw [h1, h3]; simp

lemma sq_real {y : ℝ} (hy : 0 ≤ y) : sq y = ((√(1 + y ^ 2) : ℝ) : ℂ) :=
  root_unique (by positivity) (by rw [sq_sq]; push_cast; ring) (sq_re ⟨by simpa using hy, by simp⟩)

lemma sq_imag_low {T : ℝ} (h0 : 0 ≤ T) (h1 : T ≤ 1) : sq (-Complex.I * T) = ((√(1 - T ^ 2) : ℝ) : ℂ) :=
  root_unique (by nlinarith) (by rw [sq_sq, mul_pow, neg_sq, Complex.I_sq]; push_cast; ring)
    (sq_re ⟨by simp, by simpa using h0⟩)

lemma sq_imag_high {T : ℝ} (h1 : 1 ≤ T) : sq (-Complex.I * T) = -Complex.I * ((√(T ^ 2 - 1) : ℝ) : ℂ) := by
  have h : 0 ≤ T ^ 2 - 1 := by nlinarith
  have e : -(1 + (-Complex.I * (T : ℂ)) ^ 2) = ((T ^ 2 - 1 : ℝ) : ℂ) := by
    rw [mul_pow, neg_sq, Complex.I_sq]; push_cast; ring
  rw [sq, e, Real.sqrt_eq_rpow, Complex.ofReal_cpow h]; norm_num

lemma sq_cont : ContinuousOn sq Quad := by
  intro y hy
  have hu := arg_im hy
  have hc : ContinuousWithinAt (fun y : ℂ => -(1 + y ^ 2)) Quad y := by fun_prop
  have hm : MapsTo (fun y : ℂ => -(1 + y ^ 2)) Quad {z | 0 ≤ z.im} := fun y hy => arg_im hy
  have key : ContinuousWithinAt (fun z : ℂ => z ^ (1 / 2 : ℂ)) {z | 0 ≤ z.im} (-(1 + y ^ 2)) := by
    set u := -(1 + y ^ 2)
    rcases eq_or_ne u 0 with h | h
    · rw [h]
      exact ((Complex.continuousAt_cpow_zero_of_re_pos (by norm_num : 0 < (1 / 2 : ℂ).re)).comp
        (f := fun z : ℂ => (z, (1 / 2 : ℂ))) (by fun_prop)).continuousWithinAt
    · by_cases hs : u ∈ Complex.slitPlane
      · exact (continuousAt_id.cpow continuousAt_const hs).continuousWithinAt
      · have h1 : u.re ≤ 0 ∧ u.im = 0 := by
          rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at hs; exact hs
        have h2 : u.re < 0 := lt_of_le_of_ne h1.1 fun h3 => h (Complex.ext h3 h1.2)
        have hl := Complex.continuousWithinAt_log_of_re_neg_of_im_zero h2 h1.2
        have hE : ContinuousWithinAt (fun z : ℂ => Complex.exp (Complex.log z * (1 / 2))) {z | 0 ≤ z.im} u :=
          (hl.mul_const _).cexp
        refine hE.congr_of_eventuallyEq ?_ (Complex.cpow_def_of_ne_zero h _)
        filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds h)] with z hz
        exact Complex.cpow_def_of_ne_zero hz _
  have hh := ContinuousWithinAt.comp (g := fun z : ℂ => z ^ (1 / 2 : ℂ)) (f := fun y : ℂ => -(1 + y ^ 2))
    (t := {z : ℂ | 0 ≤ z.im}) key hc hm
  exact continuousWithinAt_const.mul hh

/-- the energy factor for complex `y = b ν E` -/
noncomputable def wC (c : ℝ) (y : ℂ) : ℂ := 1 / (1 + c * (sq y - 1))

lemma wC_den {c : ℝ} (h0 : 0 ≤ c) (hc : c ≤ 1 / 10) {y : ℂ} (hy : y ∈ Quad) :
    9 / 10 ≤ ‖1 + (c : ℂ) * (sq y - 1)‖ := by
  refine le_trans ?_ ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  have : (1 + (c : ℂ) * (sq y - 1)).re = 1 + c * ((sq y).re - 1) := by simp
  rw [this]; nlinarith [mul_nonneg h0 (sq_re hy)]

lemma wC_le {c : ℝ} (h0 : 0 ≤ c) (hc : c ≤ 1 / 10) {y : ℂ} (hy : y ∈ Quad) : ‖wC c y‖ ≤ 10 / 9 := by
  have h := wC_den h0 hc hy
  rw [wC, norm_div, norm_one, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith

lemma wC_cont {c : ℝ} (h0 : 0 ≤ c) (hc : c ≤ 1 / 10) : ContinuousOn (wC c) Quad := by
  refine continuousOn_const.div (continuousOn_const.add (continuousOn_const.mul (sq_cont.sub continuousOn_const)))
    fun y hy h => ?_
  have := wC_den h0 hc hy
  simp only [h, norm_zero] at this; norm_num at this

lemma wC_diff {c : ℝ} (h0 : 0 ≤ c) (hc : c ≤ 1 / 10) {y : ℂ} (h1 : 0 < y.re) (h2 : y.im < 0) :
    DifferentiableAt ℂ (wC c) y := by
  have hs : -(1 + y ^ 2) ∈ Complex.slitPlane := by
    refine Or.inr ?_
    have : (-(1 + y ^ 2)).im = -(2 * (y.re * y.im)) := by simp [pow_two]; ring
    rw [this]; have := mul_neg_of_pos_of_neg h1 h2; exact (by linarith : (0 : ℝ) < _).ne'
  have d1 : DifferentiableAt ℂ sq y := by
    have : DifferentiableAt ℂ (fun y : ℂ => -(1 + y ^ 2)) y := by fun_prop
    exact (this.cpow_const hs).const_mul _
  have hd : 1 + (c : ℂ) * (sq y - 1) ≠ 0 := fun h => by
    have := wC_den h0 hc (y := y) ⟨h1.le, h2.le⟩
    rw [h, norm_zero] at this; norm_num at this
  exact (differentiableAt_const _).div ((differentiableAt_const _).add ((d1.sub_const 1).const_mul _)) hd

/-- the three boundary values: real energies give the real factor, imaginary energies give `wI` above threshold -/
theorem wC_values {c : ℝ} :
    (∀ y : ℝ, 0 ≤ y → wC c y = ((1 / (1 + c * (√(1 + y ^ 2) - 1)) : ℝ) : ℂ)) ∧
    (∀ T : ℝ, 0 ≤ T → T ≤ 1 → wC c (-Complex.I * T) = ((1 / (1 + c * (√(1 - T ^ 2) - 1)) : ℝ) : ℂ)) ∧
    (∀ T : ℝ, 1 ≤ T → wC c (-Complex.I * T) = wI c √(T ^ 2 - 1)) := by
  refine ⟨fun y hy => ?_, fun T h0 h1 => ?_, fun T h1 => ?_⟩
  · rw [wC, sq_real hy]; push_cast; ring_nf
  · rw [wC, sq_imag_low h0 h1]; push_cast; ring_nf
  · rw [wC, sq_imag_high h1, wI]; congr 1; ring

end QGRf

#print axioms QGRf.wC_cont
#print axioms QGRf.wC_diff
#print axioms QGRf.wC_values
