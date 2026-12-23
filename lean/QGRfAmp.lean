import QGRfBound

/-! # Crossing symmetric, analytic, unitary amplitudes with a small `R⁴` coefficient

Units: ten dimensions, `ℓ_P = 1`, `8πG = 64π⁷`, `T = 8πG s⁴ M(s,t,u)`.  At low energy
`M = 1/(stu) + α + …`; the first term is graviton exchange, `α` is the coefficient of `R⁴`. -/

open Set MeasureTheory Filter Topology

namespace QGRf

/-! ## Definitions -/

/-- The complex plane without the half-line `[0,∞)` (the cut of one channel). -/
def CutPlane : Set ℂ := {z | ¬ (0 ≤ z.re ∧ z.im = 0)}

/-- The cut domain: `(s,t)` such that none of `s`, `t`, `u = -s-t` lies on its cut `[0,∞)`.
Non-real values are included. -/
def CutDomain : Set (ℂ × ℂ) := {p | p.1 ∈ CutPlane ∧ p.2 ∈ CutPlane ∧ -p.1 - p.2 ∈ CutPlane}

/-- Spin `ℓ` projection in ten dimensions: weight `(1-x²)³`, `x = cos θ`, Gegenbauer `C_ℓ^{(7/2)}`
normalised to `1` at `x = 1`. -/
noncomputable def partialWave (l : ℕ) (f : ℝ → ℂ) : ℂ :=
  ∫ x in (-1 : ℝ)..1, (((1 - x ^ 2) ^ 3 * G l x : ℝ) : ℂ) * f x

/-- The normalisation constant `π³/12288`. -/
noncomputable def CG : ℝ := Real.pi ^ 3 / 12288

/-- `S_ℓ(s) = 1 + i a_ℓ(s)`, `a_ℓ(s) = (π³/12288) s⁷ ∫(1-x²)³ G_ℓ(x) M(s+i0,x) dx`, where `F s x` is the
value of `M` in the physical region of the `s` channel. -/
noncomputable def SMatrix (F : ℝ → ℝ → ℂ) (l : ℕ) (s : ℝ) : ℂ :=
  1 + Complex.I * (((CG * s ^ 7 : ℝ) : ℂ) * partialWave l (F s))

/-- `F s x` is the boundary value `M(s+i0, t, u)` in the physical region `s > 0`, `-1 < x < 1`,
`t = -s(1-x)/2`, `u = -s(1+x)/2`: the limit from all points of the cut domain with `Im s > 0`. -/
def IsPhysicalValue (M : ℂ → ℂ → ℂ → ℂ) (F : ℝ → ℝ → ℂ) : Prop :=
  ∀ s x : ℝ, 0 < s → |x| < 1 →
    Tendsto (fun p : ℂ × ℂ => M p.1 p.2 (-p.1 - p.2))
      (𝓝[CutDomain ∩ {p | 0 < p.1.im}] ((s : ℂ), ((-(s / 2 * (1 - x)) : ℝ) : ℂ))) (𝓝 (F s x))

/-- The conditions proved here.  `M` is the amplitude, `F` its value in the physical region, `α` the
coefficient of `R⁴`.  NOT included: the one-loop term (A5); the growth conditions (A3) at complex
momenta; the boundary values in the unphysical window (two of `s, t, u` positive). -/
structure SmallR4Amplitude (M : ℂ → ℂ → ℂ → ℂ) (F : ℝ → ℝ → ℂ) (α : ℝ) : Prop where
  /-- full crossing symmetry -/
  crossing : ∀ s t u, M s t u = M t s u ∧ M s t u = M s u t
  /-- reality -/
  real : ∀ p ∈ CutDomain, M (star p.1) (star p.2) (star (-p.1 - p.2)) = star (M p.1 p.2 (-p.1 - p.2))
  /-- analyticity in the cut domain, in both variables jointly -/
  analytic : AnalyticOnNhd ℂ (fun p : ℂ × ℂ => M p.1 p.2 (-p.1 - p.2)) CutDomain
  /-- graviton exchange `1/(stu)` is the only singularity: the rest is bounded on every bounded part of
  the cut domain, in particular near `s = 0` at fixed `t` -/
  pole : ∀ R : ℝ, ∃ C : ℝ, ∀ p ∈ CutDomain, ‖p.1‖ ≤ R → ‖p.2‖ ≤ R →
    ‖M p.1 p.2 (-p.1 - p.2) - 1 / (p.1 * p.2 * (-p.1 - p.2))‖ ≤ C
  /-- `α` is the `R⁴` coefficient: `M - 1/(stu) → α` as `s, t → 0` in the cut domain -/
  r4 : Tendsto (fun p : ℂ × ℂ => M p.1 p.2 (-p.1 - p.2) - 1 / (p.1 * p.2 * (-p.1 - p.2)))
    (𝓝[CutDomain] 0) (𝓝 (α : ℂ))
  /-- `F` is the boundary value at `s + i0` -/
  physical : IsPhysicalValue M F
  /-- the growth bound `|M| ≤ 1 + 1/|stu|`, in the physical region only -/
  growth_physical : ∀ s x : ℝ, 0 < s → |x| < 1 → ‖F s x‖ ≤ 1 + 1 / (s ^ 3 * (1 - x ^ 2) / 4)
  /-- `T/s² → 0`, i.e. `s² M → 0`, as `s → ∞` at fixed `t < 0`, in the physical region only -/
  regge_physical : ∀ t : ℝ, t < 0 →
    Tendsto (fun s : ℝ => (s : ℂ) ^ 2 * F s (1 + 2 * t / s)) atTop (𝓝 0)
  /-- the partial wave integrals converge (so that `SMatrix` is what it should be) -/
  integrable : ∀ l : ℕ, ∀ s : ℝ, 0 < s → IntervalIntegrable
    (fun x : ℝ => (((1 - x ^ 2) ^ 3 * G l x : ℝ) : ℂ) * F s x) volume (-1) 1
  /-- **unitarity** for every energy and every even spin -/
  unitarity : ∀ l : ℕ, Even l → ∀ s : ℝ, 0 < s → ‖SMatrix F l s‖ ≤ 1

/-! ## The amplitude -/

/-- `√(-z)`, with positive real part on the cut plane. -/
noncomputable def root (z : ℂ) : ℂ := (-z) ^ (1 / 2 : ℂ)

/-- The explicit amplitude: a damped graviton pole plus a damped absorber. -/
noncomputable def amp (K mu lam : ℝ) (s t u : ℂ) : ℂ :=
  (1 + lam * (s * t * u)) * Complex.exp (-(lam * (s * t * u))) / (s * t * u)
    + K * Complex.exp (-(lam * (s * t * u)))
      / ((1 + mu * root s) * (1 + mu * root t) * (1 + mu * root u))

/-- Its value in the physical region of the `s` channel. -/
noncomputable def phys (K mu lam : ℝ) (s x : ℝ) : ℂ :=
  (((1 + lam * (s ^ 3 * (1 - x ^ 2) / 4)) * Real.exp (-(lam * (s ^ 3 * (1 - x ^ 2) / 4)))
      / (s ^ 3 * (1 - x ^ 2) / 4) : ℝ) : ℂ)
    + ((K * Real.exp (-(lam * (s ^ 3 * (1 - x ^ 2) / 4)))
      / ((1 + mu * √(s / 2 * (1 - x))) * (1 + mu * √(s / 2 * (1 + x)))) : ℝ) : ℂ)
      * (1 / (1 - Complex.I * ((mu * √s : ℝ) : ℂ)))

/-! ## Square roots -/

lemma neg_mem_slit {z : ℂ} (h : z ∈ CutPlane) : -z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_contra hc; push Not at hc
  simp only [Complex.neg_re, Complex.neg_im] at hc
  exact h ⟨by linarith [hc.1], by simpa using hc.2⟩

lemma ne_zero_of_cut {z : ℂ} (h : z ∈ CutPlane) : z ≠ 0 := by
  rintro rfl; exact h (by simp)

lemma root_re_nonneg (z : ℂ) : 0 ≤ (root z).re := by
  unfold root
  by_cases h : -z = 0
  · rw [h, Complex.zero_cpow (by norm_num)]; simp
  · rw [Complex.cpow_def_of_ne_zero h, Complex.exp_re]
    have e : (Complex.log (-z) * (1 / 2)).im = (-z).arg / 2 := by
      have : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.im_mul_ofReal, Complex.log_im]; ring
    rw [e]
    refine mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_neg_pi_div_two_le_of_le ?_ ?_)
    · linarith [Complex.neg_pi_lt_arg (-z)]
    · linarith [Complex.arg_le_pi (-z)]

lemma one_le_fac {mu : ℝ} (hmu : 0 ≤ mu) (z : ℂ) : 1 ≤ ‖1 + (mu : ℂ) * root z‖ := by
  refine le_trans ?_ (Complex.re_le_norm _)
  rw [Complex.add_re, Complex.re_ofReal_mul, Complex.one_re]
  linarith [mul_nonneg hmu (root_re_nonneg z)]

lemma fac_ne {mu : ℝ} (hmu : 0 ≤ mu) (z : ℂ) : 1 + (mu : ℂ) * root z ≠ 0 := by
  intro h; have := one_le_fac hmu z; rw [h, norm_zero] at this; linarith

lemma ofReal_half {r : ℝ} (hr : 0 ≤ r) : (r : ℂ) ^ (1 / 2 : ℂ) = ((√r : ℝ) : ℂ) := by
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hr]; push_cast; rfl

lemma root_star {z : ℂ} (h : z ∈ CutPlane) : root (star z) = star (root z) := by
  have h1 := Complex.cpow_conj (-(star z)) (1 / 2 : ℂ) (by
    have : -(star z) = (starRingEnd ℂ) (-z) := by simp
    rw [this]
    have h2 := neg_mem_slit h
    rw [Complex.mem_slitPlane_iff_arg] at h2
    rw [Complex.arg_conj, if_neg h2.1]
    intro h3
    have := Complex.neg_pi_lt_arg (-z)
    linarith)
  have h2 : (starRingEnd ℂ) (1 / 2 : ℂ) = 1 / 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.conj_ofReal]
  rw [h2] at h1
  unfold root
  rw [h1]; simp

lemma root_upper_eq {z : ℂ} (hz : 0 < z.im) : root z = -Complex.I * z ^ (1 / 2 : ℂ) := by
  have h0 : z ≠ 0 := by rintro rfl; simp at hz
  have e : Complex.log (-z) = Complex.log z + (-(Real.pi : ℂ)) * Complex.I := by
    simp only [Complex.log, norm_neg, Complex.arg_neg_eq_arg_sub_pi_of_im_pos hz]
    push_cast; ring
  unfold root
  rw [Complex.cpow_def_of_ne_zero (neg_ne_zero.2 h0), Complex.cpow_def_of_ne_zero h0, e]
  have e2 : (Complex.log z + (-(Real.pi : ℂ)) * Complex.I) * (1 / 2)
      = -(Real.pi : ℂ) / 2 * Complex.I + Complex.log z * (1 / 2) := by ring
  rw [e2, Complex.exp_add, Complex.exp_neg_pi_div_two_mul_I]

lemma root_upper {s : ℝ} (hs : 0 < s) :
    Tendsto root (𝓝[{z : ℂ | 0 < z.im}] (s : ℂ)) (𝓝 (-Complex.I * ((√s : ℝ) : ℂ))) := by
  have h1 : Tendsto (fun z : ℂ => -Complex.I * z ^ (1 / 2 : ℂ)) (𝓝[{z : ℂ | 0 < z.im}] (s : ℂ))
      (𝓝 (-Complex.I * ((√s : ℝ) : ℂ))) := by
    rw [← ofReal_half hs.le]
    exact ((continuousAt_cpow_const (Complex.ofReal_mem_slitPlane.2 hs)).tendsto.mono_left
      nhdsWithin_le_nhds).const_mul _
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (root_upper_eq hz).symm

lemma root_neg_real {r : ℝ} (hr : 0 < r) :
    ContinuousAt root ((-r : ℝ) : ℂ) ∧ root ((-r : ℝ) : ℂ) = ((√r : ℝ) : ℂ) := by
  have e : -(((-r : ℝ) : ℂ)) = (r : ℂ) := by push_cast; ring
  constructor
  · have h : ContinuousAt (fun z : ℂ => z ^ (1 / 2 : ℂ)) (-(((-r : ℝ) : ℂ))) := by
      rw [e]; exact continuousAt_cpow_const (Complex.ofReal_mem_slitPlane.2 hr)
    exact ContinuousAt.comp (f := fun z : ℂ => -z) h continuous_neg.continuousAt
  · unfold root; rw [e, ofReal_half hr.le]

/-! ## The conditions at complex momenta -/

lemma stu_ne {p : ℂ × ℂ} (hp : p ∈ CutDomain) : p.1 * p.2 * (-p.1 - p.2) ≠ 0 :=
  mul_ne_zero (mul_ne_zero (ne_zero_of_cut hp.1) (ne_zero_of_cut hp.2.1)) (ne_zero_of_cut hp.2.2)

lemma amp_crossing (K mu lam : ℝ) (s t u : ℂ) :
    amp K mu lam s t u = amp K mu lam t s u ∧ amp K mu lam s t u = amp K mu lam s u t := by
  have e1 : s * t * u = t * s * u := by ring
  have e2 : s * t * u = s * u * t := by ring
  constructor
  · unfold amp
    rw [e1, mul_comm (1 + (mu : ℂ) * root s) (1 + (mu : ℂ) * root t)]
  · unfold amp
    rw [e2, mul_right_comm (1 + (mu : ℂ) * root s) (1 + (mu : ℂ) * root t)]

lemma amp_real (K mu lam : ℝ) {p : ℂ × ℂ} (hp : p ∈ CutDomain) :
    amp K mu lam (star p.1) (star p.2) (star (-p.1 - p.2)) = star (amp K mu lam p.1 p.2 (-p.1 - p.2)) := by
  unfold amp
  rw [root_star hp.1, root_star hp.2.1, root_star hp.2.2]
  generalize -p.1 - p.2 = u
  simp only [Complex.star_def, map_add, map_mul, map_div₀, map_one, Complex.conj_ofReal,
    ← Complex.exp_conj, map_neg]

lemma amp_analytic (K : ℝ) {mu : ℝ} (hmu : 0 ≤ mu) (lam : ℝ) :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ => amp K mu lam p.1 p.2 (-p.1 - p.2)) CutDomain := by
  intro p hp
  have hs : AnalyticAt ℂ (fun p : ℂ × ℂ => p.1) p := analyticAt_fst
  have ht : AnalyticAt ℂ (fun p : ℂ × ℂ => p.2) p := analyticAt_snd
  have hu : AnalyticAt ℂ (fun p : ℂ × ℂ => -p.1 - p.2) p := hs.neg.sub ht
  have hr : ∀ L : ℂ × ℂ → ℂ, AnalyticAt ℂ L p → L p ∈ CutPlane →
      AnalyticAt ℂ (fun p => 1 + (mu : ℂ) * root (L p)) p := fun L hL h =>
    analyticAt_const.add (analyticAt_const.mul (hL.neg.cpow analyticAt_const (neg_mem_slit h)))
  have hP : AnalyticAt ℂ (fun p : ℂ × ℂ => p.1 * p.2 * (-p.1 - p.2)) p := (hs.mul ht).mul hu
  have hlP : AnalyticAt ℂ (fun p : ℂ × ℂ => (lam : ℂ) * (p.1 * p.2 * (-p.1 - p.2))) p :=
    analyticAt_const.mul hP
  have hE : AnalyticAt ℂ
      (fun p : ℂ × ℂ => Complex.exp (-((lam : ℂ) * (p.1 * p.2 * (-p.1 - p.2))))) p := hlP.neg.cexp'
  exact (((analyticAt_const.add hlP).mul hE).div hP (stu_ne hp)).add
    ((analyticAt_const.mul hE).div (((hr _ hs hp.1).mul (hr _ ht hp.2.1)).mul (hr _ hu hp.2.2))
      (mul_ne_zero (mul_ne_zero (fac_ne hmu _) (fac_ne hmu _)) (fac_ne hmu _)))

lemma tree_diff (w : ℂ) : ‖(1 + w) * Complex.exp (-w) - 1‖ ≤ ‖w‖ ^ 2 * Real.exp (2 * ‖w‖) := by
  have h1 := Complex.norm_exp_sub_sum_le_norm_mul_exp w 2
  have h2 : ‖Complex.exp (-w)‖ ≤ Real.exp ‖w‖ := by
    have := Complex.norm_exp_le_exp_norm (-w); rwa [norm_neg] at this
  have e : (1 + w) * Complex.exp (-w) - 1
      = -(Complex.exp (-w) * (Complex.exp w - ∑ m ∈ Finset.range 2, w ^ m / m.factorial)) := by
    have : Complex.exp (-w) * Complex.exp w = 1 := by rw [← Complex.exp_add]; simp
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    push_cast
    linear_combination this
  rw [e, norm_neg, norm_mul]
  calc _ ≤ Real.exp ‖w‖ * (‖w‖ ^ 2 * Real.exp ‖w‖) := by gcongr
    _ = _ := by rw [two_mul, Real.exp_add]; ring

/-- the absorber -/
noncomputable def absorber (K mu lam : ℝ) (s t u : ℂ) : ℂ :=
  K * Complex.exp (-(lam * (s * t * u))) / ((1 + mu * root s) * (1 + mu * root t) * (1 + mu * root u))

lemma amp_sub {K mu lam : ℝ} (hl : 0 ≤ lam) {s t u : ℂ} (hP : s * t * u ≠ 0) :
    ‖amp K mu lam s t u - 1 / (s * t * u) - absorber K mu lam s t u‖
      ≤ lam ^ 2 * ‖s * t * u‖ * Real.exp (2 * (lam * ‖s * t * u‖)) := by
  have e : amp K mu lam s t u - 1 / (s * t * u) - absorber K mu lam s t u
      = ((1 + lam * (s * t * u)) * Complex.exp (-(lam * (s * t * u))) - 1) / (s * t * u) := by
    unfold amp absorber; field_simp; ring
  have h := tree_diff ((lam : ℂ) * (s * t * u))
  have hn : ‖(lam : ℂ) * (s * t * u)‖ = lam * ‖s * t * u‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hl]
  rw [hn] at h
  have hp : 0 < ‖s * t * u‖ := norm_pos_iff.2 hP
  rw [e, norm_div, div_le_iff₀ hp]
  calc _ ≤ _ := h
    _ = _ := by ring

lemma absorber_norm {K mu lam : ℝ} (hK : 0 ≤ K) (hmu : 0 ≤ mu) (hl : 0 ≤ lam) (s t u : ℂ) :
    ‖absorber K mu lam s t u‖ ≤ K * Real.exp (lam * ‖s * t * u‖) := by
  unfold absorber
  have h1 := one_le_fac hmu s
  have h2 := one_le_fac hmu t
  have h3 := one_le_fac hmu u
  have hd : 1 ≤ ‖(1 + (mu : ℂ) * root s) * (1 + mu * root t) * (1 + mu * root u)‖ := by
    rw [norm_mul, norm_mul]; exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
  have he : ‖Complex.exp (-(lam * (s * t * u)))‖ ≤ Real.exp (lam * ‖s * t * u‖) := by
    have := Complex.norm_exp_le_exp_norm (-((lam : ℂ) * (s * t * u)))
    rwa [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hl] at this
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hK]
  calc _ ≤ K * ‖Complex.exp (-(lam * (s * t * u)))‖ / 1 := by gcongr
    _ ≤ _ := by rw [div_one]; gcongr

lemma amp_pole {K mu lam : ℝ} (hK : 0 ≤ K) (hmu : 0 ≤ mu) (hl : 0 ≤ lam) (R : ℝ) :
    ∃ C : ℝ, ∀ p ∈ CutDomain, ‖p.1‖ ≤ R → ‖p.2‖ ≤ R →
      ‖amp K mu lam p.1 p.2 (-p.1 - p.2) - 1 / (p.1 * p.2 * (-p.1 - p.2))‖ ≤ C := by
  refine ⟨lam ^ 2 * (R * R * (R + R)) * Real.exp (2 * (lam * (R * R * (R + R))))
    + K * Real.exp (lam * (R * R * (R + R))), fun p hp h1 h2 => ?_⟩
  have hR : 0 ≤ R := (norm_nonneg _).trans h1
  have hb : ‖p.1 * p.2 * (-p.1 - p.2)‖ ≤ R * R * (R + R) := by
    rw [norm_mul, norm_mul]
    have : ‖-p.1 - p.2‖ ≤ R + R := by
      refine (norm_sub_le _ _).trans ?_; rw [norm_neg]; linarith
    gcongr
  have a := amp_sub (K := K) (mu := mu) hl (stu_ne hp)
  have b := absorber_norm hK hmu hl p.1 p.2 (-p.1 - p.2)
  have c := norm_add_le (amp K mu lam p.1 p.2 (-p.1 - p.2) - 1 / (p.1 * p.2 * (-p.1 - p.2))
    - absorber K mu lam p.1 p.2 (-p.1 - p.2)) (absorber K mu lam p.1 p.2 (-p.1 - p.2))
  rw [sub_add_cancel] at c
  refine c.trans (add_le_add (a.trans ?_) (b.trans ?_)) <;> gcongr

lemma root_zero : ContinuousAt root 0 ∧ root 0 = 0 := by
  constructor
  · have h : ContinuousAt (fun z : ℂ => z ^ (1 / 2 : ℂ)) (-(0 : ℂ)) :=
      Complex.continuousAt_cpow_const_of_re_pos (by simp) (by norm_num)
    exact ContinuousAt.comp (f := fun z : ℂ => -z) h continuous_neg.continuousAt
  · unfold root; rw [neg_zero, Complex.zero_cpow (by norm_num)]

lemma amp_r4 (K : ℝ) {mu lam : ℝ} (hl : 0 ≤ lam) :
    Tendsto (fun p : ℂ × ℂ => amp K mu lam p.1 p.2 (-p.1 - p.2) - 1 / (p.1 * p.2 * (-p.1 - p.2)))
      (𝓝[CutDomain] 0) (𝓝 (K : ℂ)) := by
  obtain ⟨hc, h0⟩ := root_zero
  have cP : Continuous fun p : ℂ × ℂ => p.1 * p.2 * (-p.1 - p.2) := by fun_prop
  have hP : Tendsto (fun p : ℂ × ℂ => p.1 * p.2 * (-p.1 - p.2)) (𝓝 0) (𝓝 0) := by
    simpa using cP.tendsto 0
  have hr : ∀ L : ℂ × ℂ → ℂ, Continuous L → L 0 = 0 →
      Tendsto (fun p => 1 + (mu : ℂ) * root (L p)) (𝓝 0) (𝓝 1) := by
    intro L hL hL0
    have h1 : Tendsto (fun p => root (L p)) (𝓝 0) (𝓝 0) := by
      have h2 : Tendsto L (𝓝 0) (𝓝 0) := by simpa [hL0] using hL.tendsto 0
      have h3 := hc.tendsto; rw [h0] at h3
      exact h3.comp h2
    simpa using (h1.const_mul (mu : ℂ)).const_add 1
  have hE : Tendsto (fun p : ℂ × ℂ => Complex.exp (-((lam : ℂ) * (p.1 * p.2 * (-p.1 - p.2)))))
      (𝓝 0) (𝓝 1) := by
    have h1 : Continuous fun p : ℂ × ℂ => Complex.exp (-((lam : ℂ) * (p.1 * p.2 * (-p.1 - p.2)))) := by
      fun_prop
    simpa using h1.tendsto 0
  have hA : Tendsto (fun p : ℂ × ℂ => absorber K mu lam p.1 p.2 (-p.1 - p.2)) (𝓝 0) (𝓝 (K : ℂ)) := by
    have h1 := (hE.const_mul (K : ℂ)).div (((hr (fun p => p.1) continuous_fst rfl).mul
      (hr (fun p => p.2) continuous_snd rfl)).mul (hr (fun p => -p.1 - p.2) (by fun_prop) (by simp)))
      (by norm_num)
    have e : (K : ℂ) * 1 / (1 * 1 * 1) = K := by norm_num
    rw [e] at h1
    unfold absorber
    exact h1
  have hT : Tendsto (fun p : ℂ × ℂ => amp K mu lam p.1 p.2 (-p.1 - p.2)
      - 1 / (p.1 * p.2 * (-p.1 - p.2)) - absorber K mu lam p.1 p.2 (-p.1 - p.2)) (𝓝[CutDomain] 0)
      (𝓝 0) := by
    have h1 : Tendsto (fun p : ℂ × ℂ => lam ^ 2 * ‖p.1 * p.2 * (-p.1 - p.2)‖
        * Real.exp (2 * (lam * ‖p.1 * p.2 * (-p.1 - p.2)‖))) (𝓝[CutDomain] 0) (𝓝 0) := by
      have h2 : Continuous fun p : ℂ × ℂ => lam ^ 2 * ‖p.1 * p.2 * (-p.1 - p.2)‖
        * Real.exp (2 * (lam * ‖p.1 * p.2 * (-p.1 - p.2)‖)) := by fun_prop
      have h3 := h2.tendsto 0
      simp only [Prod.fst_zero, Prod.snd_zero, zero_mul, norm_zero, mul_zero] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [self_mem_nhdsWithin] with p hp
    exact amp_sub hl (stu_ne hp)
  have := hT.add (hA.mono_left nhdsWithin_le_nhds)
  simpa using this

end QGRf
