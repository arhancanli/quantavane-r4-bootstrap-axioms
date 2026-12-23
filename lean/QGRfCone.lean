import QGRfGegen

/-! # Functions with non-negative Taylor coefficients, and their partial waves

`Pos f`: on `(-1,1)` the function `f` is a limit of polynomials with non-negative coefficients.
`W ℓ q f`: spin `ℓ` projection of `exp(-q(1-x²)) f(x)` with the ten-dimensional weight `(1-x²)³`.
Main facts: `W ℓ q f ≥ 0` for `f` in the class (`W_nonneg`), and a Cauchy-Schwarz inequality between
Taylor series (`W_cs`).  This replaces all large-spin estimates: the bounds are uniform in `ℓ`. -/

open Set MeasureTheory Filter Topology Polynomial

namespace QGRf

/-- `p n` are polynomials with non-negative coefficients, below `f` on `[0,1)`, with limit `f`. -/
structure Appr (p : ℕ → ℝ[X]) (f : ℝ → ℝ) : Prop where
  coeff : ∀ n k, 0 ≤ (p n).coeff k
  le : ∀ n x, 0 ≤ x → x < 1 → (p n).eval x ≤ f x
  lim : ∀ x, |x| < 1 → Tendsto (fun n => (p n).eval x) atTop (𝓝 (f x))

def Pos (f : ℝ → ℝ) : Prop := ∃ p : ℕ → ℝ[X], Appr p f

lemma eval_nonneg' {p : ℝ[X]} (hp : ∀ k, 0 ≤ p.coeff k) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ p.eval x := by
  rw [eval_eq_sum_range]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (hp k) (pow_nonneg hx k)

lemma abs_eval_le {p : ℝ[X]} (hp : ∀ k, 0 ≤ p.coeff k) (x : ℝ) : |p.eval x| ≤ p.eval |x| := by
  rw [eval_eq_sum_range, eval_eq_sum_range]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_mul, abs_pow, abs_of_nonneg (hp k)]

lemma Appr.abs_le {p : ℕ → ℝ[X]} {f : ℝ → ℝ} (h : Appr p f) (n : ℕ) {x : ℝ} (hx : |x| < 1) :
    |(p n).eval x| ≤ f |x| :=
  (abs_eval_le (h.coeff n) x).trans (h.le n _ (abs_nonneg x) hx)

namespace Pos
variable {f g : ℝ → ℝ}

lemma nonneg (hf : Pos f) {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) : 0 ≤ f x := by
  obtain ⟨p, hp⟩ := hf
  exact (eval_nonneg' (hp.coeff 0) h0).trans (hp.le 0 x h0 h1)

lemma abs_le (hf : Pos f) {x : ℝ} (hx : |x| < 1) : |f x| ≤ f |x| := by
  obtain ⟨p, hp⟩ := hf
  exact le_of_tendsto (hp.lim x hx).abs (Eventually.of_forall fun n => hp.abs_le n hx)

lemma congr (hf : Pos f) (h : ∀ x, |x| < 1 → f x = g x) : Pos g := by
  obtain ⟨p, hp⟩ := hf
  refine ⟨p, hp.coeff, fun n x h0 h1 => ?_, fun x hx => ?_⟩
  · rw [← h x (by rwa [abs_of_nonneg h0])]; exact hp.le n x h0 h1
  · rw [← h x hx]; exact hp.lim x hx

lemma const {c : ℝ} (hc : 0 ≤ c) : Pos fun _ => c := by
  refine ⟨fun _ => C c, fun n k => ?_, fun n x _ _ => by simp, fun x _ => by simp⟩
  rw [coeff_C]; split_ifs <;> simp [hc]

lemma add (hf : Pos f) (hg : Pos g) : Pos fun x => f x + g x := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨r, hr⟩ := hg
  refine ⟨fun n => p n + r n, fun n k => ?_, fun n x h0 h1 => ?_, fun x hx => ?_⟩
  · rw [coeff_add]; exact add_nonneg (hp.coeff n k) (hr.coeff n k)
  · rw [eval_add]; exact add_le_add (hp.le n x h0 h1) (hr.le n x h0 h1)
  · simp only [eval_add]; exact (hp.lim x hx).add (hr.lim x hx)

lemma mul (hf : Pos f) (hg : Pos g) : Pos fun x => f x * g x := by
  have hf' := hf
  obtain ⟨p, hp⟩ := hf
  obtain ⟨r, hr⟩ := hg
  refine ⟨fun n => p n * r n, fun n k => ?_, fun n x h0 h1 => ?_, fun x hx => ?_⟩
  · rw [coeff_mul]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hp.coeff n _) (hr.coeff n _)
  · rw [eval_mul]
    exact mul_le_mul (hp.le n x h0 h1) (hr.le n x h0 h1) (eval_nonneg' (hr.coeff n) h0)
      (hf'.nonneg h0 h1)
  · simp only [eval_mul]; exact (hp.lim x hx).mul (hr.lim x hx)

/-- Composition with a power series that has bounded non-negative coefficients. -/
lemma series (hf : Pos f) (h1 : ∀ x, 0 ≤ x → x < 1 → f x < 1) {a : ℕ → ℝ} {A : ℝ}
    (ha : ∀ k, 0 ≤ a k) (hA : ∀ k, a k ≤ A) : Pos fun x => ∑' k, a k * f x ^ k := by
  have hf' := hf
  obtain ⟨p, hp⟩ := hf
  have hsum : ∀ x, |x| < 1 → Summable fun k => A * f |x| ^ k := fun x hx =>
    (summable_geometric_of_lt_one (hf'.nonneg (abs_nonneg x) hx) (h1 _ (abs_nonneg x) hx)).mul_left A
  have hpow : ∀ n j k, 0 ≤ ((p n) ^ j).coeff k := by
    intro n j
    induction j with
    | zero => intro k; rw [pow_zero, coeff_one]; split_ifs <;> norm_num
    | succ j ih =>
      intro k; rw [pow_succ, coeff_mul]
      exact Finset.sum_nonneg fun i _ => mul_nonneg (ih _) (hp.coeff n _)
  refine ⟨fun n => ∑ k ∈ Finset.range n, C (a k) * p n ^ k, ?_, ?_, ?_⟩
  · intro n k; rw [finset_sum_coeff]
    exact Finset.sum_nonneg fun j _ => by rw [coeff_C_mul]; exact mul_nonneg (ha j) (hpow n j k)
  · intro n x hx0 hx1
    have hx : |x| < 1 := by rwa [abs_of_nonneg hx0]
    have h0 := hf'.nonneg hx0 hx1
    have hs := hsum x hx
    rw [abs_of_nonneg hx0] at hs
    have hs' : Summable fun k => a k * f x ^ k := Summable.of_nonneg_of_le
      (fun k => mul_nonneg (ha k) (pow_nonneg h0 k))
      (fun k => mul_le_mul_of_nonneg_right (hA k) (pow_nonneg h0 k)) hs
    rw [eval_finset_sum]
    calc _ ≤ ∑ k ∈ Finset.range n, a k * f x ^ k := Finset.sum_le_sum fun k _ => by
            rw [eval_mul, eval_C, eval_pow]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (eval_nonneg' (hp.coeff n) hx0) (hp.le n x hx0 hx1) k) (ha k)
      _ ≤ _ := hs'.sum_le_tsum _ (fun k _ => mul_nonneg (ha k) (pow_nonneg h0 k))
  · intro x hx
    have key := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
      (f := fun (n k : ℕ) => if k < n then a k * (p n).eval x ^ k else 0)
      (g := fun k => a k * f x ^ k) (hsum x hx) ?_ ?_
    · refine key.congr fun n => ?_
      rw [eval_finset_sum, tsum_eq_sum (s := Finset.range n)]
      · refine Finset.sum_congr rfl fun k hk => ?_
        rw [if_pos (Finset.mem_range.1 hk), eval_mul, eval_C, eval_pow]
      · intro k hk; rw [if_neg (by simpa using hk)]
    · intro k
      refine (((hp.lim x hx).pow k).const_mul (a k)).congr' ?_
      filter_upwards [eventually_gt_atTop k] with n hn
      rw [if_pos hn]
    · refine Eventually.of_forall fun n k => ?_
      have hfx := hf'.nonneg (abs_nonneg x) hx
      have hA0 : 0 ≤ A := (ha 0).trans (hA 0)
      split_ifs
      · rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (ha k)]
        exact mul_le_mul (hA k) (pow_le_pow_left₀ (abs_nonneg _) (hp.abs_le n hx) k)
          (by positivity) hA0
      · rw [norm_zero]; positivity

end Pos

/-- Partial sums of a series in powers `x^(e k)`. -/
noncomputable def ps (c : ℕ → ℝ) (e : ℕ → ℕ) (n : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range n, C (c k) * X ^ e k

lemma ps_eval (c : ℕ → ℝ) (e : ℕ → ℕ) (n : ℕ) (x : ℝ) :
    (ps c e n).eval x = ∑ k ∈ Finset.range n, c k * x ^ e k := by
  simp [ps, eval_finset_sum]

lemma appr_of_hasSum {c : ℕ → ℝ} {e : ℕ → ℕ} {f : ℝ → ℝ} (hc : ∀ k, 0 ≤ c k)
    (h : ∀ x, |x| < 1 → HasSum (fun k => c k * x ^ e k) (f x)) : Appr (ps c e) f := by
  refine ⟨fun n k => ?_, fun n x h0 h1 => ?_, fun x hx => ?_⟩
  · rw [ps, finset_sum_coeff]
    refine Finset.sum_nonneg fun j _ => ?_
    rw [coeff_C_mul, coeff_X_pow]; split_ifs <;> simp [hc j]
  · rw [ps_eval]
    exact sum_le_hasSum _ (fun k _ => mul_nonneg (hc k) (pow_nonneg h0 _))
      (h x (by rwa [abs_of_nonneg h0]))
  · simp only [ps_eval]; exact (h x hx).tendsto_sum_nat

/-- Partial wave projection with damping `exp(-q(1-x²))`. -/
noncomputable def W (l : ℕ) (q : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ 3 * G l x * Real.exp (-(q * (1 - x ^ 2))) * f x

/-- `(1-x²)³ f` is bounded by `B` on `[0,1)`. -/
def Bdd (f : ℝ → ℝ) (B : ℝ) : Prop := ∀ x, 0 ≤ x → x < 1 → (1 - x ^ 2) ^ 3 * f x ≤ B

lemma kernel_le {l : ℕ} {q x u v B : ℝ} (hq : 0 ≤ q) (hx : |x| < 1) (hu : |u| ≤ v)
    (hv : (1 - |x| ^ 2) ^ 3 * v ≤ B) :
    ‖(1 - x ^ 2) ^ 3 * G l x * Real.exp (-(q * (1 - x ^ 2))) * u‖ ≤ B := by
  rw [sq_abs] at hv
  have h1 : 0 ≤ 1 - x ^ 2 := by nlinarith [abs_lt.1 hx]
  have h2 : Real.exp (-(q * (1 - x ^ 2))) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [mul_nonneg hq h1])
  have h3 := abs_G_le l hx.le
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg h1 3), Real.abs_exp]
  have hv0 : 0 ≤ v := (abs_nonneg u).trans hu
  calc (1 - x ^ 2) ^ 3 * |G l x| * Real.exp (-(q * (1 - x ^ 2))) * |u|
      ≤ (1 - x ^ 2) ^ 3 * 1 * 1 * v := by gcongr
    _ ≤ B := by linarith

lemma ae_lt_one : ∀ᵐ x : ℝ ∂volume, x ∈ uIoc (-1 : ℝ) 1 → |x| < 1 := by
  filter_upwards [Measure.ae_ne volume (1 : ℝ)] with x hx hI
  rw [uIoc_of_le (by norm_num)] at hI
  exact abs_lt.2 ⟨hI.1, lt_of_le_of_ne hI.2 hx⟩

lemma continuous_kernel (l : ℕ) (q : ℝ) :
    Continuous fun x : ℝ => (1 - x ^ 2) ^ 3 * G l x * Real.exp (-(q * (1 - x ^ 2))) := by
  have := continuous_G l; fun_prop

lemma W_congr {l : ℕ} {q : ℝ} {f g : ℝ → ℝ} (h : ∀ x, |x| < 1 → f x = g x) : W l q f = W l q g := by
  apply intervalIntegral.integral_congr_ae
  filter_upwards [ae_lt_one] with x hx hI
  rw [h x (hx hI)]

lemma W_tendsto {l : ℕ} {q B : ℝ} (hq : 0 ≤ q) {p : ℕ → ℝ[X]} {f : ℝ → ℝ} (h : Appr p f)
    (hB : Bdd f B) :
    Tendsto (fun n => W l q fun x => (p n).eval x) atTop (𝓝 (W l q f)) := by
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => B)
  · exact Eventually.of_forall fun n =>
      ((continuous_kernel l q).mul (p n).continuous).aestronglyMeasurable
  · refine Eventually.of_forall fun n => ?_
    filter_upwards [ae_lt_one] with x hx hI
    exact kernel_le hq (hx hI) (h.abs_le n (hx hI)) (hB _ (abs_nonneg x) (hx hI))
  · exact intervalIntegrable_const
  · filter_upwards [ae_lt_one] with x hx hI
    exact (h.lim x (hx hI)).const_mul _

lemma W_integrable {l : ℕ} {q B : ℝ} (hq : 0 ≤ q) {f : ℝ → ℝ} (hf : Pos f) (hB : Bdd f B) :
    IntervalIntegrable (fun x => (1 - x ^ 2) ^ 3 * G l x * Real.exp (-(q * (1 - x ^ 2))) * f x)
      volume (-1) 1 := by
  obtain ⟨p, h⟩ := id hf
  rw [intervalIntegrable_iff, uIoc_of_le (by norm_num)]
  have hae : ∀ᵐ x : ℝ ∂(volume.restrict (Ioc (-1 : ℝ) 1)), |x| < 1 := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    have := ae_lt_one
    rwa [uIoc_of_le (by norm_num)] at this
  have hm : AEStronglyMeasurable
      (fun x => (1 - x ^ 2) ^ 3 * G l x * Real.exp (-(q * (1 - x ^ 2))) * f x)
      (volume.restrict (Ioc (-1 : ℝ) 1)) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun n x => (1 - x ^ 2) ^ 3 * G l x * Real.exp (-(q * (1 - x ^ 2))) * (p n).eval x)
      (fun n => ((continuous_kernel l q).mul (p n).continuous).aestronglyMeasurable) ?_
    filter_upwards [hae] with x hx
    exact (h.lim x hx).const_mul _
  refine Integrable.of_bound hm B ?_
  filter_upwards [hae] with x hx
  exact kernel_le hq hx (hf.abs_le hx) (hB _ (abs_nonneg x) hx)

lemma W_add {l : ℕ} {q B B' : ℝ} (hq : 0 ≤ q) {f g : ℝ → ℝ} (hf : Pos f) (hB : Bdd f B)
    (hg : Pos g) (hB' : Bdd g B') : W l q (fun x => f x + g x) = W l q f + W l q g := by
  rw [W, W, W, ← intervalIntegral.integral_add (W_integrable hq hf hB) (W_integrable hq hg hB')]
  apply intervalIntegral.integral_congr; intro x _; ring

lemma W_smul (l : ℕ) (q c : ℝ) (f : ℝ → ℝ) : W l q (fun x => c * f x) = c * W l q f := by
  rw [W, W, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr; intro x _; ring

lemma W_ps (l : ℕ) (q : ℝ) (c : ℕ → ℝ) (e : ℕ → ℕ) (n : ℕ) :
    W l q (fun x => (ps c e n).eval x) = ∑ k ∈ Finset.range n, c k * W l q fun x => x ^ e k := by
  have hc := continuous_kernel l q
  simp only [ps_eval, ← W_smul]
  simp only [W]
  rw [← intervalIntegral.integral_finset_sum]
  · apply intervalIntegral.integral_congr; intro x _; simp only [Finset.mul_sum]
  · intro k _
    exact Continuous.intervalIntegrable (hc.mul (by fun_prop)) _ _

lemma W_zero_pow_nonneg (l k : ℕ) : 0 ≤ W l 0 fun x => x ^ k := by
  have h := mom_nonneg k l
  have e : W l 0 (fun x => x ^ k) = mom k l := by
    rw [W, mom]; apply intervalIntegral.integral_congr; intro x _; simp; ring
  rwa [e]

lemma eval_eq_ps (p : ℝ[X]) (x : ℝ) : p.eval x = (ps p.coeff id (p.natDegree + 1)).eval x := by
  rw [ps_eval, eval_eq_sum_range]; rfl

lemma pos_exp {q : ℝ} (hq : 0 ≤ q) : Pos fun x => Real.exp (-(q * (1 - x ^ 2))) := by
  refine ⟨_, appr_of_hasSum (c := fun k => Real.exp (-q) * (q ^ k / k.factorial))
    (e := fun k => 2 * k) (fun k => by positivity) fun x _ => ?_⟩
  have h := (NormedSpace.expSeries_div_hasSum_exp (q * x ^ 2)).mul_left (Real.exp (-q))
  rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add] at h
  convert h using 1
  · funext k; rw [mul_pow, ← pow_mul]; ring
  · congr 1; ring

/-- **Positivity**: a function with non-negative Taylor coefficients has non-negative partial waves,
also after damping. -/
theorem W_nonneg {l : ℕ} {q B : ℝ} (hq : 0 ≤ q) {f : ℝ → ℝ} (hf : Pos f) (hB : Bdd f B) :
    0 ≤ W l q f := by
  have hg := (pos_exp hq).mul hf
  have hBg : Bdd (fun x => Real.exp (-(q * (1 - x ^ 2))) * f x) B := by
    intro x h0 h1
    refine le_trans ?_ (hB x h0 h1)
    have h2 : 0 ≤ 1 - x ^ 2 := by nlinarith
    have h3 : Real.exp (-(q * (1 - x ^ 2))) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [mul_nonneg hq h2])
    have h4 := hf.nonneg h0 h1
    calc (1 - x ^ 2) ^ 3 * (Real.exp (-(q * (1 - x ^ 2))) * f x)
        ≤ (1 - x ^ 2) ^ 3 * (1 * f x) := by gcongr
      _ = _ := by ring
  have e : W l q f = W l 0 fun x => Real.exp (-(q * (1 - x ^ 2))) * f x := by
    rw [W, W]; apply intervalIntegral.integral_congr; intro x _; simp; ring
  rw [e]
  obtain ⟨p, hp⟩ := hg
  refine ge_of_tendsto' (W_tendsto le_rfl hp hBg) fun n => ?_
  simp only [eval_eq_ps (p n)]
  rw [W_ps]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (hp.coeff n k) (W_zero_pow_nonneg l k)

lemma W_pow_nonneg {l : ℕ} {q : ℝ} (hq : 0 ≤ q) (k : ℕ) : 0 ≤ W l q fun x => x ^ (2 * k) := by
  refine W_nonneg (B := 1) hq ⟨fun _ => X ^ (2 * k), fun n j => ?_, fun n x _ _ => by simp,
    fun x _ => by simp⟩ ?_
  · rw [coeff_X_pow]; split_ifs <;> norm_num
  · intro x h0 h1
    have h2 : 0 ≤ 1 - x ^ 2 := by nlinarith
    exact mul_le_one₀ (pow_le_one₀ h2 (by nlinarith)) (by positivity) (pow_le_one₀ h0 h1.le)

/-- **Cauchy-Schwarz between Taylor series**, uniform in the spin. -/
theorem W_cs {l : ℕ} {q : ℝ} (hq : 0 ≤ q) {c u v : ℕ → ℝ} {f g h : ℝ → ℝ} {Bf Bg Bh : ℝ}
    (hc : ∀ k, 0 ≤ c k) (hu : ∀ k, 0 ≤ u k) (hv : ∀ k, 0 ≤ v k) (hcuv : ∀ k, c k ^ 2 ≤ u k * v k)
    (hf : ∀ x, |x| < 1 → HasSum (fun k => c k * x ^ (2 * k)) (f x))
    (hg : ∀ x, |x| < 1 → HasSum (fun k => u k * x ^ (2 * k)) (g x))
    (hh : ∀ x, |x| < 1 → HasSum (fun k => v k * x ^ (2 * k)) (h x))
    (bf : Bdd f Bf) (bg : Bdd g Bg) (bh : Bdd h Bh) :
    W l q f ^ 2 ≤ W l q g * W l q h := by
  have t1 := (W_tendsto (l := l) hq (appr_of_hasSum hc hf) bf).pow 2
  have t2 := (W_tendsto (l := l) hq (appr_of_hasSum hu hg) bg).mul
    (W_tendsto (l := l) hq (appr_of_hasSum hv hh) bh)
  refine le_of_tendsto_of_tendsto' t1 t2 fun n => ?_
  rw [W_ps, W_ps, W_ps]
  have hw := fun k => W_pow_nonneg (l := l) hq k
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun k _ => mul_nonneg (hu k) (hw k))
    (fun k _ => mul_nonneg (hv k) (hw k)) fun k _ => ?_
  have := mul_le_mul_of_nonneg_right (hcuv k) (mul_nonneg (hw k) (hw k))
  nlinarith [this]

end QGRf

#print axioms QGRf.W_nonneg
#print axioms QGRf.W_cs
