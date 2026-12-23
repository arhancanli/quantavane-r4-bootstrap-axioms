import QGRfGauss

/-! # Amplitudes with a Gaussian-averaged damping factor: crossing, analyticity, pole, `R⁴`, growth

`M = avg Φ (ln E_n, ln X_n) / (stu)`, with one real function `Φ` of `ln E`, `ln X`, `|Φ| ≤ 1`.
There is no other term.  Every condition except unitarity follows from three elementary properties of
`Φ` (`Profile`), and the growth bound holds on the whole cut domain. -/

open MeasureTheory Filter Topology Set

namespace QGRf

/-- The conditions (A1), (A2), (A3) of the paper; `F` is the value in the physical region.
Not included: unitarity (A4); the one-loop term (A5); boundary values in the unphysical window. -/
structure GrowthAmplitude (M : ℂ → ℂ → ℂ → ℂ) (F : ℝ → ℝ → ℂ) (α : ℝ) : Prop where
  crossing : ∀ s t u, M s t u = M t s u ∧ M s t u = M s u t
  real : ∀ p ∈ CutDomain, M (star p.1) (star p.2) (star (-p.1 - p.2)) = star (M p.1 p.2 (-p.1 - p.2))
  analytic : AnalyticOnNhd ℂ (fun p : ℂ × ℂ => M p.1 p.2 (-p.1 - p.2)) CutDomain
  pole : ∀ R : ℝ, ∃ C : ℝ, ∀ p ∈ CutDomain, ‖p.1‖ ≤ R → ‖p.2‖ ≤ R →
    ‖M p.1 p.2 (-p.1 - p.2) - 1 / (p.1 * p.2 * (-p.1 - p.2))‖ ≤ C
  r4 : Tendsto (fun p : ℂ × ℂ => M p.1 p.2 (-p.1 - p.2) - 1 / (p.1 * p.2 * (-p.1 - p.2)))
    (𝓝[CutDomain] 0) (𝓝 (α : ℂ))
  physical : IsPhysicalValue M F
  /-- (A3), first half: `|M| ≤ C (1 + 1/|stu|)` on the whole cut domain, at complex momenta too -/
  growth : ∃ C : ℝ, ∀ p ∈ CutDomain,
    ‖M p.1 p.2 (-p.1 - p.2)‖ ≤ C * (1 + 1 / ‖p.1 * p.2 * (-p.1 - p.2)‖)
  /-- (A3), second half: `T/s² → 0`, i.e. `s² M → 0`, as `|s| → ∞` in the cut domain, uniformly for
  `m ≤ |t| ≤ R`; this contains every compact set of `t` in the cut plane -/
  regge : ∀ m R : ℝ, 0 < m → ∀ ε : ℝ, 0 < ε → ∃ S : ℝ, ∀ p ∈ CutDomain, m ≤ ‖p.2‖ → ‖p.2‖ ≤ R →
    S ≤ ‖p.1‖ → ‖p.1 ^ 2 * M p.1 p.2 (-p.1 - p.2)‖ ≤ ε

/-- What is asked of the damping function, in the variables `h = (ln E, ln X)`. -/
structure Profile (Φ : ℝ × ℝ → ℝ) (a0 : ℝ) : Prop where
  meas : Measurable Φ
  bound : ∀ h, |Φ h| ≤ 1
  /-- decay at high energy: `|Φ| ≤ K E⁻¹ (1 + X^{-q})` -/
  decay : ∃ K q : ℝ, 0 ≤ K ∧ 0 < q ∧ ∀ h : ℝ × ℝ,
    |Φ h| ≤ K * Real.exp (-1 * h.1 + 0 * h.2) + K * Real.exp (-1 * h.1 + -q * h.2)
  /-- low energy: `Φ = 1 - a₀ E² X + O(Σ E^p X^q)` with `q ≥ 1`, `p + q > 3` -/
  low : ∃ (S : Finset (ℝ × ℝ)) (K : ℝ), 0 ≤ K ∧ (∀ e ∈ S, 1 ≤ e.2 ∧ 3 < e.1 + e.2) ∧ ∀ h : ℝ × ℝ,
    |Φ h - 1 + a0 * Real.exp (2 * h.1 + 1 * h.2)| ≤ ∑ e ∈ S, K * Real.exp (e.1 * h.1 + e.2 * h.2)

/-- **The amplitude.** -/
noncomputable def dampAmp (n : ℕ) (v : ℝ) (Φ : ℝ × ℝ → ℝ) (s t u : ℂ) : ℂ :=
  avg v Φ (lnE n s t u) (lnX n s t u) / (s * t * u)

/-! ## The logarithms as functions of the three roots -/

noncomputable def Jr (r : ℂ × ℂ × ℂ) : ℂ := r.1 * r.2.1 * r.2.2 / (r.1 + r.2.1 + r.2.2) ^ 3
noncomputable def Pr (n : ℕ) (r : ℂ × ℂ × ℂ) : ℂ :=
  1 / 2 * ∑ k ∈ Finset.range n, (8 * Jr r) ^ (k + 1) / ((k : ℂ) + 1)
noncomputable def lnEr (n : ℕ) (r : ℂ × ℂ × ℂ) : ℂ :=
  2 * Complex.log (r.1 + r.2.1 + r.2.2) - Complex.log 2 - Pr n r
noncomputable def lnXr (n : ℕ) (r : ℂ × ℂ × ℂ) : ℂ :=
  2 * Complex.log ((r.1⁻¹ + r.2.1⁻¹ + r.2.2⁻¹)⁻¹) + 2 * Pr n r

lemma lnE_eq (n : ℕ) (s t u : ℂ) : lnE n s t u = lnEr n (root s, root t, root u) := rfl
lemma lnX_eq (n : ℕ) (s t u : ℂ) : lnX n s t u = lnXr n (root s, root t, root u) := rfl

lemma lnr_continuous (n : ℕ) {r : ℂ × ℂ × ℂ} (h1 : r.1 ≠ 0) (h2 : r.2.1 ≠ 0) (h3 : r.2.2 ≠ 0)
    (hs : 0 < (r.1 + r.2.1 + r.2.2).re) (hi : 0 < (r.1⁻¹ + r.2.1⁻¹ + r.2.2⁻¹).re) :
    ContinuousAt (lnEr n) r ∧ ContinuousAt (lnXr n) r := by
  have c1 : ContinuousAt (fun r : ℂ × ℂ × ℂ => r.1) r := continuousAt_fst
  have c2 : ContinuousAt (fun r : ℂ × ℂ × ℂ => r.2.1) r := by fun_prop
  have c3 : ContinuousAt (fun r : ℂ × ℂ × ℂ => r.2.2) r := by fun_prop
  have cs := (c1.add c2).add c3
  have cJ : ContinuousAt Jr r := ((c1.mul c2).mul c3).div (cs.pow 3) (pow_ne_zero 3 (ne_of_re_pos hs))
  have cP : ContinuousAt (Pr n) r := by
    refine continuousAt_const.mul (tendsto_finset_sum _ fun k _ => ?_)
    exact ((continuousAt_const.mul cJ).pow (k + 1)).div_const _
  refine ⟨((continuousAt_const.mul (cs.clog (Or.inl hs))).sub continuousAt_const).sub cP, ?_⟩
  have ci := ((c1.inv₀ h1).add (c2.inv₀ h2)).add (c3.inv₀ h3)
  exact (continuousAt_const.mul ((ci.inv₀ (ne_of_re_pos hi)).clog (Or.inl (inv_re_pos hi)))).add
    (continuousAt_const.mul cP)

/-- the three roots at `s + i0` -/
noncomputable def rphys (s x : ℝ) : ℂ × ℂ × ℂ :=
  (-Complex.I * ((√s : ℝ) : ℂ), ((√(s / 2 * (1 - x)) : ℝ) : ℂ), ((√(s / 2 * (1 + x)) : ℝ) : ℂ))

/-- **The value of the amplitude in the physical region.** -/
noncomputable def dampPhys (n : ℕ) (v : ℝ) (Φ : ℝ × ℝ → ℝ) (s x : ℝ) : ℂ :=
  avg v Φ (lnEr n (rphys s x)) (lnXr n (rphys s x)) / ((s ^ 3 * (1 - x ^ 2) / 4 : ℝ) : ℂ)

lemma dampAmp_physical (n : ℕ) {v : ℝ} (hv : 0 < v) {Φ : ℝ × ℝ → ℝ} (hm : Measurable Φ)
    (h1 : ∀ h, |Φ h| ≤ 1) : IsPhysicalValue (dampAmp n v Φ) (dampPhys n v Φ) := by
  intro s x hs hx
  obtain ⟨hx1, hx2⟩ := abs_lt.1 hx
  have ha : 0 < s / 2 * (1 - x) := by have : 0 < 1 - x := by linarith
                                      positivity
  have hb : 0 < s / 2 * (1 + x) := by have : 0 < 1 + x := by linarith
                                      positivity
  set l := 𝓝[CutDomain ∩ {p : ℂ × ℂ | 0 < p.1.im}] ((s : ℂ), ((-(s / 2 * (1 - x)) : ℝ) : ℂ)) with hl
  have hle : l ≤ 𝓝 ((s : ℂ), ((-(s / 2 * (1 - x)) : ℝ) : ℂ)) := nhdsWithin_le_nhds
  have hr1 : Tendsto (fun p : ℂ × ℂ => root p.1) l (𝓝 (-Complex.I * ((√s : ℝ) : ℂ))) := by
    refine (root_upper hs).comp (tendsto_nhdsWithin_iff.2
      ⟨(continuous_fst.tendsto ((s : ℂ), ((-(s / 2 * (1 - x)) : ℝ) : ℂ))).mono_left hle, ?_⟩)
    filter_upwards [self_mem_nhdsWithin] with p hp using hp.2
  obtain ⟨c2, v2⟩ := root_neg_real ha
  obtain ⟨c3, v3⟩ := root_neg_real hb
  have hr2 : Tendsto (fun p : ℂ × ℂ => root p.2) l (𝓝 ((√(s / 2 * (1 - x)) : ℝ) : ℂ)) := by
    have h := c2.tendsto; rw [v2] at h
    exact h.comp ((continuous_snd.tendsto ((s : ℂ), ((-(s / 2 * (1 - x)) : ℝ) : ℂ))).mono_left hle)
  have hu : -(s : ℂ) - ((-(s / 2 * (1 - x)) : ℝ) : ℂ) = ((-(s / 2 * (1 + x)) : ℝ) : ℂ) := by
    push_cast; ring
  have hr3 : Tendsto (fun p : ℂ × ℂ => root (-p.1 - p.2)) l (𝓝 ((√(s / 2 * (1 + x)) : ℝ) : ℂ)) := by
    have h := c3.tendsto; rw [v3, ← hu] at h
    have hc : Continuous fun p : ℂ × ℂ => -p.1 - p.2 := by fun_prop
    exact h.comp ((hc.tendsto ((s : ℂ), ((-(s / 2 * (1 - x)) : ℝ) : ℂ))).mono_left hle)
  have hPpos : 0 < s ^ 3 * (1 - x ^ 2) / 4 := by
    have : 0 < 1 - x ^ 2 := by nlinarith
    positivity
  have hP : Tendsto (fun p : ℂ × ℂ => p.1 * p.2 * (-p.1 - p.2)) l
      (𝓝 ((s ^ 3 * (1 - x ^ 2) / 4 : ℝ) : ℂ)) := by
    have hc : Continuous fun p : ℂ × ℂ => p.1 * p.2 * (-p.1 - p.2) := by fun_prop
    have h := (hc.tendsto ((s : ℂ), ((-(s / 2 * (1 - x)) : ℝ) : ℂ))).mono_left hle
    have e : (s : ℂ) * ((-(s / 2 * (1 - x)) : ℝ) : ℂ) * (-(s : ℂ) - ((-(s / 2 * (1 - x)) : ℝ) : ℂ))
        = ((s ^ 3 * (1 - x ^ 2) / 4 : ℝ) : ℂ) := by push_cast; ring
    rw [← e]; exact h
  have q1 : 0 < √s := Real.sqrt_pos.2 hs
  have q2 : 0 < √(s / 2 * (1 - x)) := Real.sqrt_pos.2 ha
  have q3 : 0 < √(s / 2 * (1 + x)) := Real.sqrt_pos.2 hb
  have hr : Tendsto (fun p : ℂ × ℂ => (root p.1, root p.2, root (-p.1 - p.2))) l (𝓝 (rphys s x)) :=
    hr1.prodMk_nhds (hr2.prodMk_nhds hr3)
  have hc := lnr_continuous n (r := rphys s x)
    (mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) (Complex.ofReal_ne_zero.2 q1.ne'))
    (Complex.ofReal_ne_zero.2 q2.ne') (Complex.ofReal_ne_zero.2 q3.ne')
    (by simp only [rphys, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.neg_re,
          Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_im]; linarith)
    (by
      have e : (-Complex.I * ((√s : ℝ) : ℂ))⁻¹ = Complex.I * (((√s)⁻¹ : ℝ) : ℂ) := by
        rw [mul_inv, Complex.ofReal_inv, inv_neg, Complex.inv_I, neg_neg]
      have i2 := inv_pos.2 q2
      have i3 := inv_pos.2 q3
      simp only [rphys]
      rw [e, ← Complex.ofReal_inv, ← Complex.ofReal_inv]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im]
      linarith)
  have hy := (hc.1.tendsto.comp hr).prodMk_nhds (hc.2.tendsto.comp hr)
  have hA := ((avg_analytic hv hm h1 (lnEr n (rphys s x), lnXr n (rphys s x))
    trivial).continuousAt.tendsto.comp hy)
  exact hA.div hP (Complex.ofReal_ne_zero.2 hPpos.ne')

/-! ## Symmetry, reality, analyticity -/

lemma ln_symm (n : ℕ) (s t u : ℂ) : lnE n s t u = lnE n t s u ∧ lnE n s t u = lnE n s u t ∧
    lnX n s t u = lnX n t s u ∧ lnX n s t u = lnX n s u t := by
  have a1 : e1 s t u = e1 t s u := by unfold e1; ring
  have a2 : e1 s t u = e1 s u t := by unfold e1; ring
  have b1 : e3 s t u = e3 t s u := by unfold e3; ring
  have b2 : e3 s t u = e3 s u t := by unfold e3; ring
  have c1 : vk s t u = vk t s u := by unfold vk; congr 1; ring
  have c2 : vk s t u = vk s u t := by unfold vk; congr 1; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold lnE Pn Jk; rw [a1, b1]
  · unfold lnE Pn Jk; rw [a2, b2]
  · unfold lnX Pn Jk; rw [a1, b1, c1]
  · unfold lnX Pn Jk; rw [a2, b2, c2]

lemma avg_star (v : ℝ) (Φ : ℝ × ℝ → ℝ) (y1 y2 : ℂ) :
    avg v Φ (star y1) (star y2) = star (avg v Φ y1 y2) := by
  have g : ∀ (h : ℝ) (y : ℂ), gk v ((h : ℂ) - (starRingEnd ℂ) y)
      = (starRingEnd ℂ) (gk v ((h : ℂ) - y)) := by
    intro h y
    simp only [gk, map_mul, map_pow, map_sub, Complex.conj_ofReal,
      ← Complex.exp_conj]
  rw [avg, avg, Complex.star_def, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun h => ?_)
  simp only [Complex.star_def, g, map_mul, Complex.conj_ofReal]

lemma log_star {z : ℂ} (h : 0 < z.re) : Complex.log (star z) = star (Complex.log z) := by
  refine Complex.log_conj z fun h' => ?_
  have := (Complex.arg_eq_pi_iff.1 h').1; linarith

lemma ln_star (n : ℕ) {s t u : ℂ} (hs : s ∈ CutPlane) (ht : t ∈ CutPlane) (hu : u ∈ CutPlane) :
    lnE n (star s) (star t) (star u) = star (lnE n s t u) ∧
    lnX n (star s) (star t) (star u) = star (lnX n s t u) := by
  have a : e1 (star s) (star t) (star u) = star (e1 s t u) := by
    unfold e1; rw [root_star hs, root_star ht, root_star hu, star_add, star_add]
  have b : e3 (star s) (star t) (star u) = star (e3 s t u) := by
    unfold e3; rw [root_star hs, root_star ht, root_star hu]
    simp only [Complex.star_def, map_mul]
  have c : vk (star s) (star t) (star u) = star (vk s t u) := by
    unfold vk; rw [root_star hs, root_star ht, root_star hu]
    simp only [Complex.star_def, map_inv₀, map_add]
  have d : Pn n (star s) (star t) (star u) = star (Pn n s t u) := by
    unfold Pn Jk; rw [a, b]
    simp only [Complex.star_def, map_mul, map_sum, map_div₀, map_pow, map_add, map_one, map_natCast,
      map_ofNat]
  have l2 : star (Complex.log 2) = Complex.log 2 := by
    have h := log_star (z := 2) (by norm_num)
    rw [← h]; congr 1; simp [Complex.star_def]
  constructor
  · unfold lnE; rw [a, d, log_star (e1_re_pos hs ht hu), star_sub, star_sub, l2]
    simp only [Complex.star_def, map_mul, map_ofNat]
  · unfold lnX; rw [c, d, log_star (vk_re_pos hs ht hu)]
    simp only [Complex.star_def, map_mul, map_add, map_ofNat]

end QGRf
