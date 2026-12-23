import QGRfPhys

/-! # `|8J| < 1` for all `|z| ≤ 1`, not only for real angles (PROOF.md, Lemma 5)

`z = cos²θ = 1 - ρ²`, `q² = 1 + ρ`, `8J = -4iρ/(q - i)³`. -/

open Set Filter Topology

namespace QGRf

lemma geom_poly {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 99 / 70) :
    0 < (1728000) * t ^ 0 + (4838400) * t ^ 1 + (-787200) * t ^ 2 + (-7483712) * t ^ 3 + (-1534080) * t ^ 4 + (3038400) * t ^ 5 + (849000) * t ^ 6 + (-120000) * t ^ 7 + (112500) * t ^ 8 + (15625) * t ^ 9 := by
  rcases le_total t (7/10) with hb0 | hb0
  · have x : 0 ≤ t - 0 := by linarith
    have y : 0 ≤ (7/10) - t := by linarith
    have e : (1728000) * t ^ 0 + (4838400) * t ^ 1 + (-787200) * t ^ 2 + (-7483712) * t ^ 3 + (-1534080) * t ^ 4 + (3038400) * t ^ 5 + (849000) * t ^ 6 + (-120000) * t ^ 7 + (112500) * t ^ 8 + (15625) * t ^ 9 = (1728000000000000/40353607) * (t - 0) ^ 0 * ((7/10) - t) ^ 9 + (18938880000000000/40353607) * (t - 0) ^ 1 * ((7/10) - t) ^ 8 + (88917312000000000/40353607) * (t - 0) ^ 2 * ((7/10) - t) ^ 7 + (33531090112000000/5764801) * (t - 0) ^ 3 * ((7/10) - t) ^ 6 + (54789025728000000/5764801) * (t - 0) ^ 4 * ((7/10) - t) ^ 5 + (57353488944000000/5764801) * (t - 0) ^ 5 * ((7/10) - t) ^ 4 + (38348249879000000/5764801) * (t - 0) ^ 6 * ((7/10) - t) ^ 3 + (110107080495000000/40353607) * (t - 0) ^ 7 * ((7/10) - t) ^ 2 + (25032829588125000/40353607) * (t - 0) ^ 8 * ((7/10) - t) ^ 1 + (2401687475234375/40353607) * (t - 0) ^ 9 * ((7/10) - t) ^ 0 := by ring
    rw [e]
    rcases x.eq_or_lt with x0 | x0
    · rw [← x0]; have : 0 < (7/10) - t := by linarith
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul, add_zero, pow_zero, mul_one]; positivity
    · positivity
  rcases le_total t (21/20) with hb1 | hb1
  · have x : 0 ≤ t - (7/10) := by linarith
    have y : 0 ≤ (21/20) - t := by linarith
    have e : (1728000) * t ^ 0 + (4838400) * t ^ 1 + (-787200) * t ^ 2 + (-7483712) * t ^ 3 + (-1534080) * t ^ 4 + (3038400) * t ^ 5 + (849000) * t ^ 6 + (-120000) * t ^ 7 + (112500) * t ^ 8 + (15625) * t ^ 9 = (1229663987320000000/40353607) * (t - (7/10)) ^ 0 * ((21/20) - t) ^ 9 + (10192059454260000000/40353607) * (t - (7/10)) ^ 1 * ((21/20) - t) ^ 8 + (36795636781560000000/40353607) * (t - (7/10)) ^ 2 * ((21/20) - t) ^ 7 + (10812023578204000000/5764801) * (t - (7/10)) ^ 3 * ((21/20) - t) ^ 6 + (13905449994999000000/5764801) * (t - (7/10)) ^ 4 * ((21/20) - t) ^ 5 + (11541511870174500000/5764801) * (t - (7/10)) ^ 5 * ((21/20) - t) ^ 4 + (6154646129490500000/5764801) * (t - (7/10)) ^ 6 * ((21/20) - t) ^ 3 + (14221964145869250000/40353607) * (t - (7/10)) ^ 7 * ((21/20) - t) ^ 2 + (2672998994461218750/40353607) * (t - (7/10)) ^ 8 * ((21/20) - t) ^ 1 + (230201526514078125/40353607) * (t - (7/10)) ^ 9 * ((21/20) - t) ^ 0 := by ring
    rw [e]
    rcases x.eq_or_lt with x0 | x0
    · rw [← x0]; have : 0 < (21/20) - t := by linarith
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul, add_zero, pow_zero, mul_one]; positivity
    · positivity
  rcases le_total t (5/4) with hb2 | hb2
  · have x : 0 ≤ t - (21/20) := by linarith
    have y : 0 ≤ (5/4) - t := by linarith
    have e : (1728000) * t ^ 0 + (4838400) * t ^ 1 + (-787200) * t ^ 2 + (-7483712) * t ^ 3 + (-1534080) * t ^ 4 + (3038400) * t ^ 5 + (849000) * t ^ 6 + (-120000) * t ^ 7 + (112500) * t ^ 8 + (15625) * t ^ 9 = (230201526514078125/262144) * (t - (21/20)) ^ 0 * ((5/4) - t) ^ 9 + (1728279306721265625/262144) * (t - (21/20)) ^ 1 * ((5/4) - t) ^ 8 + (1476600151933078125/65536) * (t - (21/20)) ^ 2 * ((5/4) - t) ^ 7 + (3117454416283328125/65536) * (t - (21/20)) ^ 3 * ((5/4) - t) ^ 6 + (9295985815423171875/131072) * (t - (21/20)) ^ 4 * ((5/4) - t) ^ 5 + (10332480614450109375/131072) * (t - (21/20)) ^ 5 * ((5/4) - t) ^ 4 + (4214834023335265625/65536) * (t - (21/20)) ^ 6 * ((5/4) - t) ^ 3 + (2347637209437890625/65536) * (t - (21/20)) ^ 7 * ((5/4) - t) ^ 2 + (3131598949658203125/262144) * (t - (21/20)) ^ 8 * ((5/4) - t) ^ 1 + (465901773681640625/262144) * (t - (21/20)) ^ 9 * ((5/4) - t) ^ 0 := by ring
    rw [e]
    rcases x.eq_or_lt with x0 | x0
    · rw [← x0]; have : 0 < (5/4) - t := by linarith
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul, add_zero, pow_zero, mul_one]; positivity
    · positivity
  have x : 0 ≤ t - (5/4) := by linarith
  have y : 0 ≤ (99/70) - t := by linarith
  have e : (1728000) * t ^ 0 + (4838400) * t ^ 1 + (-787200) * t ^ 2 + (-7483712) * t ^ 3 + (-1534080) * t ^ 4 + (3038400) * t ^ 5 + (849000) * t ^ 6 + (-120000) * t ^ 7 + (112500) * t ^ 8 + (15625) * t ^ 9 = (18800817075751868896484375/1801152661463) * (t - (5/4)) ^ 0 * ((99/70) - t) ^ 9 + (204394101141405350683593750/1801152661463) * (t - (5/4)) ^ 1 * ((99/70) - t) ^ 8 + (988552927797008233143750000/1801152661463) * (t - (5/4)) ^ 2 * ((99/70) - t) ^ 7 + (2783384133813859571943500000/1801152661463) * (t - (5/4)) ^ 3 * ((99/70) - t) ^ 6 + (5018678560929356749576500000/1801152661463) * (t - (5/4)) ^ 4 * ((99/70) - t) ^ 5 + (6003354971987672734197000000/1801152661463) * (t - (5/4)) ^ 5 * ((99/70) - t) ^ 4 + (4761768470574509808652000000/1801152661463) * (t - (5/4)) ^ 6 * ((99/70) - t) ^ 3 + (2414605374109747313880000000/1801152661463) * (t - (5/4)) ^ 7 * ((99/70) - t) ^ 2 + (710312186714030597340000000/1801152661463) * (t - (5/4)) ^ 8 * ((99/70) - t) ^ 1 + (92374382066115297240000000/1801152661463) * (t - (5/4)) ^ 9 * ((99/70) - t) ^ 0 := by ring
  rw [e]
  rcases x.eq_or_lt with x0 | x0
  · rw [← x0]; have : 0 < (99/70) - t := by linarith
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul, add_zero, pow_zero, mul_one]; positivity
  · positivity

lemma geom_real {t e : ℝ} (ht : 0 ≤ t) (he : 0 ≤ e) (h : 2 * e ^ 2 * (1 + t) ^ 2 ≤ t ^ 2 * (2 - t ^ 2)) :
    e < 1 ∧ 16 * (t ^ 2 + e ^ 2) < (t + 2 - e) ^ 3 := by
  have t2 : t ^ 2 ≤ 2 := by
    by_contra hc
    push_neg at hc
    have : t ^ 2 * (2 - t ^ 2) < 0 := by nlinarith
    nlinarith [mul_nonneg (mul_nonneg zero_le_two (sq_nonneg e)) (sq_nonneg (1 + t))]
  have t1 : t ≤ 99 / 70 := by nlinarith
  have hp : 0 < 68 - 25 * t ^ 2 := by linarith
  have key : e * (60 * (1 + t)) ≤ t * (68 - 25 * t ^ 2) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    nlinarith [mul_nonneg (sq_nonneg t) (sq_nonneg (25 * t ^ 2 - 32))]
  set E := t * (68 - 25 * t ^ 2) / (60 * (1 + t)) with hE
  have hD : 0 < 60 * (1 + t) := by positivity
  have eE : e ≤ E := by rw [hE, le_div_iff₀ hD]; exact key
  have E1 : E < 1 := by rw [hE, div_lt_one hD]; nlinarith [mul_nonneg ht (sq_nonneg t)]
  refine ⟨eE.trans_lt E1, ?_⟩
  have hPoly : 16 * (t ^ 2 + E ^ 2) < (t + 2 - E) ^ 3 := by
    have h1 := geom_poly ht t1
    have h2 : (t + 2 - E) ^ 3 - 16 * (t ^ 2 + E ^ 2) = ((1728000) * t ^ 0 + (4838400) * t ^ 1 + (-787200) * t ^ 2 + (-7483712) * t ^ 3 + (-1534080) * t ^ 4 + (3038400) * t ^ 5 + (849000) * t ^ 6 + (-120000) * t ^ 7 + (112500) * t ^ 8 + (15625) * t ^ 9) / (60 * (1 + t)) ^ 3 := by
      rw [hE]; field_simp; ring
    have h3 := div_pos h1 (pow_pos hD 3)
    linarith
  have h1 : e ^ 2 ≤ E ^ 2 := pow_le_pow_left₀ he eE 2
  have h2 : (t + 2 - E) ^ 3 ≤ (t + 2 - e) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
  linarith

/-- the claim of Lemma 5, for either square root `q` of `1 + ρ` -/
theorem geom {q ρ : ℂ} (hq : q ^ 2 = 1 + ρ) (h0 : 0 ≤ ρ.re) (h1 : ‖1 - ρ ^ 2‖ ≤ 1) :
    1 ≤ ‖q - Complex.I‖ ^ 2 ∧ 16 * ‖ρ‖ ^ 2 < (‖q - Complex.I‖ ^ 2) ^ 3 := by
  have hρ : ρ = q ^ 2 - 1 := by rw [hq]; ring
  obtain ⟨a, b⟩ := q
  have r1 : ρ.re = a ^ 2 - b ^ 2 - 1 := by rw [hρ]; simp [pow_two]
  have r2 : ρ.im = 2 * a * b := by rw [hρ]; simp [pow_two]; ring
  have n1 : ‖ρ‖ ^ 2 = (a ^ 2 + b ^ 2 - 1) ^ 2 + (2 * |b|) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, r1, r2, mul_pow, sq_abs]; ring
  have n2 : ‖(⟨a, b⟩ : ℂ) - Complex.I‖ ^ 2 = a ^ 2 + b ^ 2 - 1 + 2 - 2 * b := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
  have n3 : ‖1 - ρ ^ 2‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (1 - ρ ^ 2)]
  have n4 : ‖1 - ρ ^ 2‖ ^ 2 = 1 - 2 * (ρ.re ^ 2 - ρ.im ^ 2) + (ρ.re ^ 2 + ρ.im ^ 2) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [pow_two]; ring
  rw [n4, r1, r2] at n3
  rw [r1] at h0
  have ht : 0 ≤ a ^ 2 + b ^ 2 - 1 := by nlinarith [sq_nonneg b]
  obtain ⟨g1, g2⟩ := geom_real ht (by positivity : 0 ≤ 2 * |b|) (by rw [mul_pow, sq_abs]; nlinarith [n3])
  have hb := le_abs_self b
  refine ⟨by rw [n2]; linarith, ?_⟩
  rw [n1, n2]
  exact g2.trans_le (pow_le_pow_left₀ (by linarith) (by linarith) 3)

end QGRf

#print axioms QGRf.geom
