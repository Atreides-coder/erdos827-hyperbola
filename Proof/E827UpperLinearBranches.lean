module

public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! Nine exact real-linear contradictions for the residual branches of sign mask
34293612544, using edge weights and triangle score sums. Each lemma explicitly
states the inequalities it certifies. Their combinatorial coverage is separate. -/

namespace E827Upper

def edgeScore (w : Fin 7 → Fin 7 → ℝ) (i j k : Fin 7) : ℝ := w i j + w i k + w j k

theorem residual_34293612544_0 (w : Fin 7 → Fin 7 → ℝ)
    (e0 : edgeScore w 0 1 4 = edgeScore w 0 2 3)
    (e1 : edgeScore w 0 1 6 = edgeScore w 1 2 3)
    (e2 : edgeScore w 0 1 5 = edgeScore w 0 2 4)
    (e3 : edgeScore w 0 2 6 = edgeScore w 1 2 4)
    (e4 : edgeScore w 0 3 4 = edgeScore w 1 3 5)
    (e5 : edgeScore w 0 3 4 = edgeScore w 2 4 5)
    (e6 : edgeScore w 1 3 4 = edgeScore w 2 3 5)
    (e7 : edgeScore w 1 3 6 = edgeScore w 1 4 5)
    (e8 : edgeScore w 0 3 6 = edgeScore w 1 4 6)
    (e9 : edgeScore w 1 2 3 = edgeScore w 3 5 6)
    (e10 : edgeScore w 1 2 4 = edgeScore w 3 4 6)
    (e11 : edgeScore w 0 1 4 = edgeScore w 4 5 6)
    (e12 : edgeScore w 0 4 6 = edgeScore w 2 5 6)
    (s0 : edgeScore w 0 1 6 < edgeScore w 0 1 5)
    (s1 : edgeScore w 0 3 4 < edgeScore w 0 3 5)
    (s2 : edgeScore w 0 3 4 < edgeScore w 0 3 6)
    (s3 : edgeScore w 0 3 4 < edgeScore w 0 4 5)
    (s4 : edgeScore w 0 3 5 < edgeScore w 0 5 6)
    : False := by
  unfold edgeScore at *
  have bad : (0 : ℝ) < 0 := by
    linear_combination - 2 * e0 - 6 * e1 + 7 * e2 + 5 * e3 + 3 * e4 - 6 * e5 + 1 * e6 + 3 * e7 - 2 * e8 - 7 * e9 + 6 * e10 + 1 * e11 + 5 * e12 + 1 * s0 + 4 * s1 + 2 * s2 + 2 * s3 + 1 * s4
  exact (lt_irrefl _ bad)

theorem residual_34293612544_1 (w : Fin 7 → Fin 7 → ℝ)
    (e0 : edgeScore w 0 1 6 = edgeScore w 1 2 3)
    (e1 : edgeScore w 0 1 5 = edgeScore w 0 2 4)
    (e2 : edgeScore w 0 2 6 = edgeScore w 1 2 4)
    (e3 : edgeScore w 0 4 6 = edgeScore w 3 4 5)
    (e4 : edgeScore w 0 3 4 = edgeScore w 1 3 5)
    (e5 : edgeScore w 0 3 4 = edgeScore w 2 4 5)
    (e6 : edgeScore w 1 3 6 = edgeScore w 1 4 5)
    (e7 : edgeScore w 2 5 6 = edgeScore w 3 4 5)
    (e8 : edgeScore w 0 3 6 = edgeScore w 1 4 6)
    (e9 : edgeScore w 1 2 3 = edgeScore w 3 5 6)
    (e10 : edgeScore w 1 2 4 = edgeScore w 3 4 6)
    (s0 : edgeScore w 0 3 4 < edgeScore w 0 3 5)
    (s1 : edgeScore w 0 3 4 < edgeScore w 0 4 5)
    (s2 : edgeScore w 0 3 4 < edgeScore w 0 4 6)
    : False := by
  unfold edgeScore at *
  have bad : (0 : ℝ) < 0 := by
    linear_combination - 2 * e0 + 2 * e1 + 2 * e2 + 2 * e3 + 1 * e4 - 2 * e5 + 1 * e6 - 2 * e7 - 1 * e8 - 2 * e9 + 2 * e10 + 1 * s0 + 1 * s1 + 1 * s2
  exact (lt_irrefl _ bad)

theorem residual_34293612544_2 (w : Fin 7 → Fin 7 → ℝ)
    (e0 : edgeScore w 0 1 6 = edgeScore w 1 2 3)
    (e1 : edgeScore w 0 1 5 = edgeScore w 0 2 4)
    (e2 : edgeScore w 0 2 6 = edgeScore w 1 2 4)
    (e3 : edgeScore w 0 3 4 = edgeScore w 1 3 5)
    (e4 : edgeScore w 0 3 4 = edgeScore w 2 4 5)
    (e5 : edgeScore w 1 3 6 = edgeScore w 1 4 5)
    (e6 : edgeScore w 0 3 6 = edgeScore w 1 4 6)
    (e7 : edgeScore w 1 2 3 = edgeScore w 3 5 6)
    (e8 : edgeScore w 1 2 4 = edgeScore w 3 4 6)
    (e9 : edgeScore w 0 4 6 = edgeScore w 2 5 6)
    (s0 : edgeScore w 0 3 4 < edgeScore w 0 3 5)
    (s1 : edgeScore w 0 3 4 < edgeScore w 0 4 5)
    (s2 : edgeScore w 0 3 4 < edgeScore w 0 4 6)
    : False := by
  unfold edgeScore at *
  have bad : (0 : ℝ) < 0 := by
    linear_combination - 2 * e0 + 2 * e1 + 2 * e2 + 1 * e3 - 2 * e4 + 1 * e5 - 1 * e6 - 2 * e7 + 2 * e8 + 2 * e9 + 1 * s0 + 1 * s1 + 1 * s2
  exact (lt_irrefl _ bad)

theorem residual_34293612544_3 (w : Fin 7 → Fin 7 → ℝ)
    (e0 : edgeScore w 0 1 4 = edgeScore w 0 2 3)
    (e1 : edgeScore w 0 1 5 = edgeScore w 0 2 4)
    (e2 : edgeScore w 0 5 6 = edgeScore w 1 2 5)
    (e3 : edgeScore w 1 2 3 = edgeScore w 3 5 6)
    (e4 : edgeScore w 0 3 4 = edgeScore w 1 3 5)
    (e5 : edgeScore w 0 3 6 = edgeScore w 1 4 6)
    (e6 : edgeScore w 0 3 4 = edgeScore w 2 4 5)
    (e7 : edgeScore w 0 2 6 = edgeScore w 3 4 6)
    (e8 : edgeScore w 0 2 5 = edgeScore w 3 5 6)
    (e9 : edgeScore w 2 5 6 = edgeScore w 3 4 5)
    (e10 : edgeScore w 1 3 6 = edgeScore w 1 4 5)
    (e11 : edgeScore w 0 1 6 = edgeScore w 3 5 6)
    (e12 : edgeScore w 1 3 4 = edgeScore w 2 3 5)
    (e13 : edgeScore w 0 1 4 = edgeScore w 4 5 6)
    (e14 : edgeScore w 0 4 6 = edgeScore w 2 5 6)
    (s0 : edgeScore w 0 1 6 < edgeScore w 0 1 5)
    (s1 : edgeScore w 0 3 4 < edgeScore w 0 3 5)
    (s2 : edgeScore w 0 3 4 < edgeScore w 0 3 6)
    (s3 : edgeScore w 0 3 4 < edgeScore w 0 4 5)
    : False := by
  unfold edgeScore at *
  have bad : (0 : ℝ) < 0 := by
    linear_combination - 3 * e0 + 6 * e1 - 1 * e2 - 1 * e3 + 3 * e4 - 1 * e5 - 6 * e6 + 4 * e7 - 1 * e8 + 1 * e9 + 2 * e10 - 5 * e11 + 2 * e12 + 2 * e13 + 5 * e14 + 2 * s0 + 1 * s1 + 4 * s2 + 1 * s3
  exact (lt_irrefl _ bad)

theorem residual_34293612544_4 (w : Fin 7 → Fin 7 → ℝ)
    (e0 : edgeScore w 0 1 5 = edgeScore w 0 2 4)
    (e1 : edgeScore w 0 3 4 = edgeScore w 1 3 5)
    (e2 : edgeScore w 0 3 6 = edgeScore w 1 4 6)
    (e3 : edgeScore w 0 3 4 = edgeScore w 2 4 5)
    (e4 : edgeScore w 0 2 6 = edgeScore w 3 4 6)
    (e5 : edgeScore w 2 5 6 = edgeScore w 3 4 5)
    (e6 : edgeScore w 1 3 6 = edgeScore w 1 4 5)
    (e7 : edgeScore w 0 1 6 = edgeScore w 3 5 6)
    (e8 : edgeScore w 0 4 6 = edgeScore w 3 4 5)
    (s0 : edgeScore w 0 3 4 < edgeScore w 0 3 5)
    (s1 : edgeScore w 0 3 4 < edgeScore w 0 4 5)
    (s2 : edgeScore w 0 3 4 < edgeScore w 0 4 6)
    : False := by
  unfold edgeScore at *
  have bad : (0 : ℝ) < 0 := by
    linear_combination 2 * e0 + 1 * e1 - 1 * e2 - 2 * e3 + 2 * e4 - 2 * e5 + 1 * e6 - 2 * e7 + 2 * e8 + 1 * s0 + 1 * s1 + 1 * s2
  exact (lt_irrefl _ bad)

theorem residual_34293612544_5 (w : Fin 7 → Fin 7 → ℝ)
    (e0 : edgeScore w 0 1 5 = edgeScore w 0 2 4)
    (e1 : edgeScore w 0 3 4 = edgeScore w 1 3 5)
    (e2 : edgeScore w 0 3 6 = edgeScore w 1 4 6)
    (e3 : edgeScore w 0 3 4 = edgeScore w 2 4 5)
    (e4 : edgeScore w 0 2 6 = edgeScore w 3 4 6)
    (e5 : edgeScore w 1 3 6 = edgeScore w 1 4 5)
    (e6 : edgeScore w 0 1 6 = edgeScore w 3 5 6)
    (e7 : edgeScore w 0 4 6 = edgeScore w 2 5 6)
    (s0 : edgeScore w 0 3 4 < edgeScore w 0 3 5)
    (s1 : edgeScore w 0 3 4 < edgeScore w 0 4 5)
    (s2 : edgeScore w 0 3 4 < edgeScore w 0 4 6)
    : False := by
  unfold edgeScore at *
  have bad : (0 : ℝ) < 0 := by
    linear_combination 2 * e0 + 1 * e1 - 1 * e2 - 2 * e3 + 2 * e4 + 1 * e5 - 2 * e6 + 2 * e7 + 1 * s0 + 1 * s1 + 1 * s2
  exact (lt_irrefl _ bad)

theorem residual_34293612544_6 (w : Fin 7 → Fin 7 → ℝ)
    (e0 : edgeScore w 0 1 4 = edgeScore w 0 2 3)
    (e1 : edgeScore w 0 1 5 = edgeScore w 0 2 4)
    (e2 : edgeScore w 0 5 6 = edgeScore w 1 2 6)
    (e3 : edgeScore w 0 4 6 = edgeScore w 3 4 5)
    (e4 : edgeScore w 0 3 4 = edgeScore w 1 3 5)
    (e5 : edgeScore w 0 3 4 = edgeScore w 2 4 5)
    (e6 : edgeScore w 1 3 4 = edgeScore w 2 3 5)
    (e7 : edgeScore w 1 3 6 = edgeScore w 1 4 5)
    (e8 : edgeScore w 1 2 3 = edgeScore w 3 5 6)
    (e9 : edgeScore w 0 3 6 = edgeScore w 1 4 6)
    (e10 : edgeScore w 0 2 5 = edgeScore w 3 5 6)
    (e11 : edgeScore w 1 4 5 = edgeScore w 2 4 6)
    (e12 : edgeScore w 0 1 6 = edgeScore w 3 5 6)
    (e13 : edgeScore w 0 2 6 = edgeScore w 3 4 6)
    (e14 : edgeScore w 0 1 4 = edgeScore w 4 5 6)
    (e15 : edgeScore w 0 4 6 = edgeScore w 2 5 6)
    (s0 : edgeScore w 0 1 6 < edgeScore w 0 1 5)
    (s1 : edgeScore w 0 3 4 < edgeScore w 0 3 5)
    (s2 : edgeScore w 0 3 4 < edgeScore w 0 3 6)
    (s3 : edgeScore w 0 3 4 < edgeScore w 0 4 5)
    : False := by
  unfold edgeScore at *
  have bad : (0 : ℝ) < 0 := by
    linear_combination - 3 * e0 + 9 * e1 - 1 * e2 + 1 * e3 + 5 * e4 - 10 * e5 + 2 * e6 + 4 * e7 - 1 * e8 - 2 * e9 - 1 * e10 + 1 * e11 - 8 * e12 + 7 * e13 + 2 * e14 + 7 * e15 + 1 * s0 + 2 * s1 + 5 * s2 + 4 * s3
  exact (lt_irrefl _ bad)

theorem residual_34293612544_7 (w : Fin 7 → Fin 7 → ℝ)
    (e0 : edgeScore w 0 1 4 = edgeScore w 0 2 3)
    (e1 : edgeScore w 0 1 5 = edgeScore w 0 2 4)
    (e2 : edgeScore w 0 2 6 = edgeScore w 1 2 4)
    (e3 : edgeScore w 0 5 6 = edgeScore w 1 2 6)
    (e4 : edgeScore w 0 4 6 = edgeScore w 3 4 5)
    (e5 : edgeScore w 0 3 4 = edgeScore w 1 3 5)
    (e6 : edgeScore w 0 3 4 = edgeScore w 2 4 5)
    (e7 : edgeScore w 1 3 4 = edgeScore w 2 3 5)
    (e8 : edgeScore w 1 3 6 = edgeScore w 1 4 5)
    (e9 : edgeScore w 1 2 3 = edgeScore w 3 5 6)
    (e10 : edgeScore w 0 3 6 = edgeScore w 1 4 6)
    (e11 : edgeScore w 0 2 5 = edgeScore w 3 5 6)
    (e12 : edgeScore w 1 4 5 = edgeScore w 2 4 6)
    (e13 : edgeScore w 0 1 6 = edgeScore w 3 5 6)
    (e14 : edgeScore w 0 2 6 = edgeScore w 3 4 6)
    (e15 : edgeScore w 2 5 6 = edgeScore w 3 4 5)
    (e16 : edgeScore w 0 2 4 = edgeScore w 4 5 6)
    (s0 : edgeScore w 0 1 4 < edgeScore w 0 1 3)
    (s1 : edgeScore w 0 3 4 < edgeScore w 0 3 5)
    (s2 : edgeScore w 0 3 4 < edgeScore w 0 4 5)
    (s3 : edgeScore w 0 3 5 < edgeScore w 0 5 6)
    : False := by
  unfold edgeScore at *
  have bad : (0 : ℝ) < 0 := by
    linear_combination - 3 * e0 + 14 * e1 - 4 * e2 + 2 * e3 + 8 * e4 + 5 * e5 - 10 * e6 + 1 * e7 + 8 * e8 - 2 * e9 - 5 * e10 + 1 * e11 - 1 * e12 - 11 * e13 + 15 * e14 - 10 * e15 - 1 * e16 + 2 * s0 + 13 * s1 + 4 * s2 + 5 * s3
  exact (lt_irrefl _ bad)

theorem residual_34293612544_8 (w : Fin 7 → Fin 7 → ℝ)
    (e0 : edgeScore w 0 1 4 = edgeScore w 0 2 3)
    (e1 : edgeScore w 0 1 5 = edgeScore w 0 2 4)
    (e2 : edgeScore w 0 2 6 = edgeScore w 1 2 4)
    (e3 : edgeScore w 0 5 6 = edgeScore w 1 2 6)
    (e4 : edgeScore w 0 4 6 = edgeScore w 3 4 5)
    (e5 : edgeScore w 0 3 4 = edgeScore w 1 3 5)
    (e6 : edgeScore w 0 3 4 = edgeScore w 2 4 5)
    (e7 : edgeScore w 1 3 4 = edgeScore w 2 3 5)
    (e8 : edgeScore w 1 3 6 = edgeScore w 1 4 5)
    (e9 : edgeScore w 1 2 3 = edgeScore w 3 5 6)
    (e10 : edgeScore w 0 3 6 = edgeScore w 1 4 6)
    (e11 : edgeScore w 0 2 5 = edgeScore w 3 5 6)
    (e12 : edgeScore w 1 4 5 = edgeScore w 2 4 6)
    (e13 : edgeScore w 0 1 6 = edgeScore w 3 5 6)
    (e14 : edgeScore w 0 2 6 = edgeScore w 3 4 6)
    (e15 : edgeScore w 0 1 5 = edgeScore w 4 5 6)
    (e16 : edgeScore w 0 4 6 = edgeScore w 2 5 6)
    (s0 : edgeScore w 0 1 4 < edgeScore w 0 1 3)
    (s1 : edgeScore w 0 3 4 < edgeScore w 0 3 5)
    (s2 : edgeScore w 0 3 4 < edgeScore w 0 4 5)
    (s3 : edgeScore w 0 3 5 < edgeScore w 0 5 6)
    : False := by
  unfold edgeScore at *
  have bad : (0 : ℝ) < 0 := by
    linear_combination - 3 * e0 + 15 * e1 - 4 * e2 + 2 * e3 - 2 * e4 + 5 * e5 - 10 * e6 + 1 * e7 + 8 * e8 - 2 * e9 - 5 * e10 + 1 * e11 - 1 * e12 - 11 * e13 + 15 * e14 - 1 * e15 + 10 * e16 + 2 * s0 + 13 * s1 + 4 * s2 + 5 * s3
  exact (lt_irrefl _ bad)

end E827Upper
