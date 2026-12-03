module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! Algebraic score identities on the rectangular hyperbola, in squared magnitudes. -/

namespace E827Upper

noncomputable def squaredScore (a b c : ℝ) : ℝ :=
  (1 + a * b) * (1 + b * c) * (1 + c * a) / (a * b * c)

noncomputable def logEdge (a b : ℝ) : ℝ :=
  Real.log (1 + a * b) - (Real.log a + Real.log b) / 2

theorem log_score (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Real.log (squaredScore a b c) = logEdge a b + logEdge a c + logEdge b c := by
  unfold squaredScore logEdge
  rw [Real.log_div (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul ha.ne' hb.ne']
  rw [mul_comm c a]
  ring

theorem logEdge_monge {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (hab : a < b) (hcd : c < d) :
    logEdge a d + logEdge b c < logEdge a c + logEdge b d := by
  have hprod : (1+a*d)*(1+b*c) < (1+a*c)*(1+b*d) := by
    nlinarith only [mul_pos (sub_pos.mpr hab) (sub_pos.mpr hcd)]
  have h := Real.log_lt_log (show 0 < (1+a*d)*(1+b*c) by positivity) hprod
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)] at h
  unfold logEdge
  linarith only [h]

theorem swap_identity {a b u v : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hu : 0 < u) (hv : 0 < v) :
    squaredScore a b v - squaredScore a b u =
      (1+a*b)*(v-u)*(a*b*u*v-1)/(a*b*u*v) := by
  unfold squaredScore
  field_simp
  <;> ring

theorem swap_lt_of_product_gt {a b u v : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hu : 0 < u) (hv : 0 < v) (huv : u < v) (h : 1 < a*b*u*v) :
    squaredScore a b u < squaredScore a b v := by
  apply sub_pos.mp
  rw [swap_identity ha hb hu hv]
  exact div_pos (mul_pos (mul_pos (by positivity) (sub_pos.mpr huv)) (sub_pos.mpr h)) (by positivity)

theorem swap_lt_of_product_lt {a b u v : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hu : 0 < u) (hv : 0 < v) (huv : u < v) (h : a*b*u*v < 1) :
    squaredScore a b v < squaredScore a b u := by
  apply sub_neg.mp
  rw [swap_identity ha hb hu hv]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (mul_pos (by positivity) (sub_pos.mpr huv)) (sub_neg.mpr h)) (by positivity)

end E827Upper
