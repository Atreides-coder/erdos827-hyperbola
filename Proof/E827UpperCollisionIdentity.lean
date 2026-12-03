module

public import Proof.Erdos827Defs

@[expose] public section

/-! Exact sign information for a collision between triangles with one common vertex. -/

namespace E827

/-- Clear denominators after inserting the intermediate partner b*c/a. The first
term measures movement of the partner and the second compares equal-product pairs. -/
theorem collision_difference (t a z b c : ℝ)
    (ht : t ≠ 0) (ha : a ≠ 0) (hz : z ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    (score t a z - score t b c) * (a*t*b*c*z) =
      (1+a*t)*((a*z-b*c)*(t*b*c*z-1)) + ((1+b*c)*t*z)*((b-a)*(c-a)) := by
  unfold score
  field_simp
  ring

/-- The signs on the two sides are opposite whenever the four legs are distinct.
The four-product uses the common vertex and the three legs other than a. -/
theorem collision_leg_sign {t a z b c : ℝ} (ht : 0 < t) (ha : 0 < a)
    (hz : 0 < z) (hb : 0 < b) (hc : 0 < c) (hab : a ≠ b) (hac : a ≠ c)
    (he : score t a z = score t b c) :
    ((a*z-b*c)*(t*b*c*z-1)) * ((b-a)*(c-a)) < 0 := by
  have h := collision_difference t a z b c ht.ne' ha.ne' hz.ne' hb.ne' hc.ne'
  rw [he, sub_self, zero_mul] at h
  have hA : 0 < 1+a*t := by positivity
  have hB : 0 < (1+b*c)*t*z := by positivity
  have hL := sq_pos_of_ne_zero (mul_ne_zero (sub_ne_zero.mpr hab.symm) (sub_ne_zero.mpr hac.symm))
  have heq : (1+a*t)*(((a*z-b*c)*(t*b*c*z-1))*((b-a)*(c-a))) =
      -(((1+b*c)*t*z)*((b-a)*(c-a))^2) := by
    linear_combination -((b-a)*(c-a)) * h
  by_contra! hnon
  have hn := mul_nonneg hA.le hnon
  rw [heq] at hn
  linarith only [hn, mul_pos hB hL]

/-- Moving the common vertex from u to v changes the difference with the sign
of the difference of the two pair-products, times the sign of v-u. -/
theorem moving_apex_difference (u v a z b c : ℝ) (hu : u ≠ 0) (hv : v ≠ 0)
    (ha : a ≠ 0) (hz : z ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    ((score v a z - score v b c) - (score u a z - score u b c)) * (a*z*b*c*u*v) =
      (a*z-b*c)*(v-u)*(1+a*z*b*c*u*v) := by
  unfold score
  field_simp
  ring

end E827
