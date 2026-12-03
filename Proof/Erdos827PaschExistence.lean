module

public import Proof.Erdos827Defs

@[expose] public section

namespace E827

noncomputable section

private def qa (a b : ℝ) := 16 * a * b * (1 + a * b)
private def qb (a b : ℝ) := 495 * a * b - 16 * (1 + a * b) * (a + b)
private def qc (a b : ℝ) := 16 * (1 + a * b)
private def quad (A B C t : ℝ) := A*t^2 - B*t + C
private def Q (a b t : ℝ) := quad (qa a b) (qb a b) (qc a b) t

private def lowerRoot (A B C : ℝ) := (B - Real.sqrt (B^2 - 4*A*C))/(2*A)
private def upperRoot (A B C : ℝ) := (B + Real.sqrt (B^2 - 4*A*C))/(2*A)
private def dRoot (b : ℝ) := lowerRoot (qa (1/2) b) (qb (1/2) b) (qc (1/2) b)
private def fRoot (b : ℝ) := upperRoot (qa 4 b) (qb 4 b) (qc 4 b)

/-- A negative test value separates the two real quadratic roots. -/
private theorem quadratic_roots {A B C t : ℝ} (hA : 0 < A) (ht : quad A B C t < 0) :
    lowerRoot A B C < t ∧ t < upperRoot A B C ∧
    (∀ x, quad A B C x = A * (x - lowerRoot A B C) * (x - upperRoot A B C)) := by
  have hD : 0 ≤ B^2 - 4*A*C := by
    unfold quad at ht
    nlinarith [mul_neg_of_pos_of_neg hA ht, sq_nonneg (2*A*t-B)]
  have hs := Real.sq_sqrt hD
  have hf (x : ℝ) : quad A B C x = A * (x - lowerRoot A B C) * (x - upperRoot A B C) := by
    unfold quad lowerRoot upperRoot
    generalize hv : Real.sqrt (B^2 - 4*A*C) = v at hs ⊢
    field_simp [ne_of_gt hA]
    linear_combination hs
  have ho : lowerRoot A B C ≤ upperRoot A B C := by
    unfold lowerRoot upperRoot
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith [Real.sqrt_nonneg (B^2 - 4*A*C)]
  rw [hf] at ht
  have hl : lowerRoot A B C < t := by
    by_contra! h
    exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos hA.le (sub_nonpos.mpr h))
      (sub_nonpos.mpr (h.trans ho)))) ht
  have hh : t < upperRoot A B C := by
    by_contra! h
    exact (not_lt_of_ge (mul_nonneg (mul_nonneg hA.le (sub_nonneg.mpr hl.le))
      (sub_nonneg.mpr h))) ht
  exact ⟨hl, hh, hf⟩

private theorem lower_bracket {A B C l u : ℝ} (hA : 0 < A) (hlu : l ≤ u)
    (hl : 0 < quad A B C l) (hu : quad A B C u < 0) :
    l ≤ lowerRoot A B C ∧ lowerRoot A B C ≤ u ∧ quad A B C (lowerRoot A B C) = 0 := by
  obtain ⟨hs, ht, hf⟩ := quadratic_roots hA hu
  refine ⟨?_, hs.le, by simp [hf]⟩
  by_contra! hn
  rw [hf] at hl
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg hA.le (sub_nonneg.mpr hn.le)) (sub_nonpos.mpr (hlu.trans ht.le)))) hl

private theorem upper_bracket {A B C l u : ℝ} (hA : 0 < A) (hlu : l ≤ u)
    (hl : quad A B C l < 0) (hu : 0 < quad A B C u) :
    l ≤ upperRoot A B C ∧ upperRoot A B C ≤ u ∧ quad A B C (upperRoot A B C) = 0 := by
  obtain ⟨hs, ht, hf⟩ := quadratic_roots hA hl
  refine ⟨ht.le, ?_, by simp [hf]⟩
  by_contra! hn
  rw [hf] at hu
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg hA.le (sub_nonneg.mpr (hs.le.trans hlu)))
    (sub_nonpos.mpr hn.le))) hu

/- The next four certificates write each boundary value, up to its sign, in
   the quadratic Bernstein basis on the interval [5/64, 2/25]. All terms
   are nonnegative and the constant remainder is strictly positive. -/
private theorem d_at_low {b : ℝ} (hb : b ∈ Set.Icc (5/64 : ℝ) (2/25)) :
    0 < Q (1/2) b (467/250) := by
  have hl : 0 ≤ b - 5/64 := sub_nonneg.mpr hb.1
  have hu : 0 ≤ 2/25 - b := sub_nonneg.mpr hb.2
  have h : Q (1/2) b (467/250) =
      (1/1000000) + (46432621/225) * (2/25-b)^2 +
      (1168014896/5625) * (2/25-b) * (b-5/64) +
      (184048576/140625) * (b-5/64)^2 := by unfold Q quad qa qb qc; ring
  have hp : 0 < (1/1000000) + (46432621/225) * (2/25-b)^2 +
      (1168014896/5625) * (2/25-b) * (b-5/64) +
      (184048576/140625) * (b-5/64)^2 := by positivity
  linarith only [h, hp]

private theorem d_at_high {b : ℝ} (hb : b ∈ Set.Icc (5/64 : ℝ) (2/25)) :
    Q (1/2) b (1969/1000) < 0 := by
  have hl : 0 ≤ b - 5/64 := sub_nonneg.mpr hb.1
  have hu : 0 ≤ 2/25 - b := sub_nonneg.mpr hb.2
  have h : -Q (1/2) b (1969/1000) =
      (1/1000000) + (5121911/3600) * (2/25-b)^2 +
      (1228148356/5625) * (2/25-b) * (b-5/64) +
      (30499238336/140625) * (b-5/64)^2 := by unfold Q quad qa qb qc; ring
  have hp : 0 < (1/1000000) + (5121911/3600) * (2/25-b)^2 +
      (1228148356/5625) * (2/25-b) * (b-5/64) +
      (30499238336/140625) * (b-5/64)^2 := by positivity
  linarith only [h, hp]

private theorem f_at_low {b : ℝ} (hb : b ∈ Set.Icc (5/64 : ℝ) (2/25)) :
    Q 4 b (10207/1000) < 0 := by
  have hl : 0 ≤ b - 5/64 := sub_nonneg.mpr hb.1
  have hu : 0 ≤ 2/25 - b := sub_nonneg.mpr hb.2
  have h : -Q 4 b (10207/1000) =
      (1/1000000) + (3936356/225) * (2/25-b)^2 +
      (19494226912/5625) * (2/25-b) * (b-5/64) +
      (481053004736/140625) * (b-5/64)^2 := by unfold Q quad qa qb qc; ring
  have hp : 0 < (1/1000000) + (3936356/225) * (2/25-b)^2 +
      (19494226912/5625) * (2/25-b) * (b-5/64) +
      (481053004736/140625) * (b-5/64)^2 := by positivity
  linarith only [h, hp]

private theorem f_at_high {b : ℝ} (hb : b ∈ Set.Icc (5/64 : ℝ) (2/25)) :
    0 < Q 4 b (10387/1000) := by
  have hl : 0 ≤ b - 5/64 := sub_nonneg.mpr hb.1
  have hu : 0 ≤ 2/25 - b := sub_nonneg.mpr hb.2
  have h : Q 4 b (10387/1000) =
      (1/1000000) + (757549916/225) * (2/25-b)^2 +
      (18819725728/5625) * (2/25-b) * (b-5/64) +
      (1001960384/140625) * (b-5/64)^2 := by unfold Q quad qa qb qc; ring
  have hp : 0 < (1/1000000) + (757549916/225) * (2/25-b)^2 +
      (18819725728/5625) * (2/25-b) * (b-5/64) +
      (1001960384/140625) * (b-5/64)^2 := by positivity
  linarith only [h, hp]

private theorem d_bounds {b : ℝ} (hb : b ∈ Set.Icc (5/64 : ℝ) (2/25)) :
    1868/1000 ≤ dRoot b ∧ dRoot b ≤ 1969/1000 ∧ Q (1/2) b (dRoot b) = 0 := by
  have hbpos : 0 < b := lt_of_lt_of_le (by norm_num) hb.1
  apply lower_bracket
  · unfold qa; positivity
  · norm_num
  · convert d_at_low hb using 1
    norm_num [Q]
  · convert d_at_high hb using 1
    norm_num [Q]

private theorem f_bounds {b : ℝ} (hb : b ∈ Set.Icc (5/64 : ℝ) (2/25)) :
    10207/1000 ≤ fRoot b ∧ fRoot b ≤ 10387/1000 ∧ Q 4 b (fRoot b) = 0 := by
  have hbpos : 0 < b := lt_of_lt_of_le (by norm_num) hb.1
  apply upper_bracket
  · unfold qa; positivity
  · norm_num
  · convert f_at_low hb using 1
    norm_num [Q]
  · convert f_at_high hb using 1
    norm_num [Q]


private theorem Q_factor (a b t : ℝ) :
    Q a b t = 16*((1+a*b)*(1+a*t)*(1+b*t)) - 495*(a*b*t) := by
  unfold Q quad qa qb qc
  ring

private theorem score_of_Q {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t)
    (h : Q a b t = 0) : score a b t = 495/16 := by
  unfold score
  apply (div_eq_iff (by positivity)).2
  rw [Q_factor] at h
  linarith

private def residual (b : ℝ) := Q (1/16) (dRoot b) (fRoot b)

private theorem left_sign : residual (5/64) ≤ 0 := by
  have hd : 1968/1000 ≤ dRoot (5/64) ∧ dRoot (5/64) ≤ 1969/1000 ∧ Q (1/2) (5/64) (dRoot (5/64)) = 0 := by
    apply lower_bracket <;> norm_num [Q, qa, qb, qc, quad]
  have hf : 10207/1000 ≤ fRoot (5/64) ∧ fRoot (5/64) ≤ 10208/1000 ∧ Q 4 (5/64) (fRoot (5/64)) = 0 := by
    apply upper_bracket <;> norm_num [Q, qa, qb, qc, quad]
  obtain ⟨hdl, hdu, _⟩ := hd
  obtain ⟨hfl, hfu, _⟩ := hf
  have hdpos : 0 ≤ dRoot (5/64) := le_trans (by norm_num) hdl
  have hfpos : 0 ≤ fRoot (5/64) := le_trans (by norm_num) hfl
  have hn : (1+1/16*(dRoot (5/64)))*(1+1/16*(fRoot (5/64)))*(1+(dRoot (5/64))*(fRoot (5/64))) ≤ (1+1/16*(1969/1000))*(1+1/16*(10208/1000))*(1+(1969/1000)*(10208/1000)) := by gcongr
  have hm : 1/16*(1968/1000)*(10207/1000) ≤ 1/16*(dRoot (5/64))*(fRoot (5/64)) := by gcongr
  unfold residual
  rw [Q_factor]
  linarith only [hn, hm]

private theorem right_sign : 0 ≤ residual (2/25) := by
  have hd : 1868/1000 ≤ dRoot (2/25) ∧ dRoot (2/25) ≤ 1869/1000 ∧ Q (1/2) (2/25) (dRoot (2/25)) = 0 := by
    apply lower_bracket <;> norm_num [Q, qa, qb, qc, quad]
  have hf : 10386/1000 ≤ fRoot (2/25) ∧ fRoot (2/25) ≤ 10387/1000 ∧ Q 4 (2/25) (fRoot (2/25)) = 0 := by
    apply upper_bracket <;> norm_num [Q, qa, qb, qc, quad]
  obtain ⟨hdl, hdu, _⟩ := hd
  obtain ⟨hfl, hfu, _⟩ := hf
  have hdpos : 0 ≤ dRoot (2/25) := le_trans (by norm_num) hdl
  have hfpos : 0 ≤ fRoot (2/25) := le_trans (by norm_num) hfl
  have hn : (1+1/16*(1868/1000))*(1+1/16*(10386/1000))*(1+(1868/1000)*(10386/1000)) ≤ (1+1/16*(dRoot (2/25)))*(1+1/16*(fRoot (2/25)))*(1+(dRoot (2/25))*(fRoot (2/25))) := by gcongr
  have hm : 1/16*(dRoot (2/25))*(fRoot (2/25)) ≤ 1/16*(1869/1000)*(10387/1000) := by gcongr
  unfold residual
  rw [Q_factor]
  linarith only [hn, hm]


/-- Six squared magnitudes realizing the four equal Pasch circumradii. -/
theorem pasch_exists :
    ∃ b d f : ℝ, 5/64 ≤ b ∧ b ≤ 2/25 ∧ (1868/1000) ≤ d ∧ d ≤ (1969/1000) ∧
    (10207/1000) ≤ f ∧ f ≤ (10387/1000) ∧ score (1/16) d f = 495/16 ∧
    score (1/2) b d = 495/16 ∧ score 4 b f = 495/16 := by
  have hne (b : ℝ) (hb : b ∈ Set.Icc (5/64 : ℝ) (2/25)) : 0 < b :=
    lt_of_lt_of_le (by norm_num) hb.1
  have hc : ContinuousOn residual (Set.Icc (5/64 : ℝ) (2/25)) := by
    intro x hx
    have hxpos : 0 < x := hne x hx
    apply ContinuousAt.continuousWithinAt
    unfold residual Q quad dRoot fRoot lowerRoot upperRoot qa qb qc
    fun_prop (disch := positivity)
  obtain ⟨b, hb, hz⟩ := intermediate_value_Icc (show (5/64 : ℝ) ≤ 2/25 by norm_num) hc
    (show (0 : ℝ) ∈ Set.Icc (residual (5/64)) (residual (2/25)) from ⟨left_sign, right_sign⟩)
  obtain ⟨hdl, hdu, hd⟩ := d_bounds hb
  obtain ⟨hfl, hfu, hf⟩ := f_bounds hb
  have hdpos : 0 < dRoot b := lt_of_lt_of_le (by norm_num) hdl
  have hfpos : 0 < fRoot b := lt_of_lt_of_le (by norm_num) hfl
  exact ⟨b, dRoot b, fRoot b, hb.1, hb.2, hdl, hdu, hfl, hfu,
    score_of_Q (by norm_num) hdpos hfpos hz,
    score_of_Q (by norm_num) (hne b hb) hdpos hd,
    score_of_Q (by norm_num) (hne b hb) hfpos hf⟩

end
end E827
