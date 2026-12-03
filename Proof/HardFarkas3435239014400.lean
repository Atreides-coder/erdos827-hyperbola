module

public import Proof.HardForms34352390144
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace E827Upper.Hard34352390144
set_option maxHeartbeats 0
set_option maxRecDepth 20000

/-- Falsifying clause 0 would falsify these necessary sign disjuncts. -/
theorem conflict0 (x : Fin 35 → ℝ)
    (h0 : 0 < form1765 x)
    (h1 : form1765 x < 0)
    : False := by
  unfold form1765 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1 would falsify these necessary sign disjuncts. -/
theorem conflict1 (x : Fin 35 → ℝ)
    (h0 : 0 < form1764 x)
    (h1 : form1764 x < 0)
    : False := by
  unfold form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 2 would falsify these necessary sign disjuncts. -/
theorem conflict2 (x : Fin 35 → ℝ)
    (h0 : 0 < form1752 x)
    (h1 : form1752 x < 0)
    : False := by
  unfold form1752 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 3 would falsify these necessary sign disjuncts. -/
theorem conflict3 (x : Fin 35 → ℝ)
    (h0 : 0 < form1740 x)
    (h1 : form1740 x < 0)
    : False := by
  unfold form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 4 would falsify these necessary sign disjuncts. -/
theorem conflict4 (x : Fin 35 → ℝ)
    (h0 : 0 < form1658 x)
    (h1 : form1658 x < 0)
    : False := by
  unfold form1658 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 5 would falsify these necessary sign disjuncts. -/
theorem conflict5 (x : Fin 35 → ℝ)
    (h0 : 0 < form1644 x)
    (h1 : form1644 x < 0)
    : False := by
  unfold form1644 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 6 would falsify these necessary sign disjuncts. -/
theorem conflict6 (x : Fin 35 → ℝ)
    (h0 : 0 < form1630 x)
    (h1 : form1630 x < 0)
    : False := by
  unfold form1630 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 7 would falsify these necessary sign disjuncts. -/
theorem conflict7 (x : Fin 35 → ℝ)
    (h0 : 0 < form1606 x)
    (h1 : form1606 x < 0)
    : False := by
  unfold form1606 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 8 would falsify these necessary sign disjuncts. -/
theorem conflict8 (x : Fin 35 → ℝ)
    (h0 : 0 < form1521 x)
    (h1 : form1521 x < 0)
    : False := by
  unfold form1521 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 9 would falsify these necessary sign disjuncts. -/
theorem conflict9 (x : Fin 35 → ℝ)
    (h0 : 0 < form1497 x)
    (h1 : form1497 x < 0)
    : False := by
  unfold form1497 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 10 would falsify these necessary sign disjuncts. -/
theorem conflict10 (x : Fin 35 → ℝ)
    (h0 : 0 < form1468 x)
    (h1 : form1468 x < 0)
    : False := by
  unfold form1468 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 11 would falsify these necessary sign disjuncts. -/
theorem conflict11 (x : Fin 35 → ℝ)
    (h0 : 0 < form1442 x)
    (h1 : form1442 x < 0)
    : False := by
  unfold form1442 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 12 would falsify these necessary sign disjuncts. -/
theorem conflict12 (x : Fin 35 → ℝ)
    (h0 : 0 < form1380 x)
    (h1 : form1380 x < 0)
    : False := by
  unfold form1380 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 13 would falsify these necessary sign disjuncts. -/
theorem conflict13 (x : Fin 35 → ℝ)
    (h0 : 0 < form1292 x)
    (h1 : form1292 x < 0)
    : False := by
  unfold form1292 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 14 would falsify these necessary sign disjuncts. -/
theorem conflict14 (x : Fin 35 → ℝ)
    (h0 : 0 < form1226 x)
    (h1 : form1226 x < 0)
    : False := by
  unfold form1226 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 15 would falsify these necessary sign disjuncts. -/
theorem conflict15 (x : Fin 35 → ℝ)
    (h0 : 0 < form1191 x)
    (h1 : form1191 x < 0)
    : False := by
  unfold form1191 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 16 would falsify these necessary sign disjuncts. -/
theorem conflict16 (x : Fin 35 → ℝ)
    (h0 : 0 < form1124 x)
    (h1 : form1124 x < 0)
    : False := by
  unfold form1124 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 17 would falsify these necessary sign disjuncts. -/
theorem conflict17 (x : Fin 35 → ℝ)
    (h0 : 0 < form1116 x)
    (h1 : form1116 x < 0)
    : False := by
  unfold form1116 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 18 would falsify these necessary sign disjuncts. -/
theorem conflict18 (x : Fin 35 → ℝ)
    (h0 : 0 < form1108 x)
    (h1 : form1108 x < 0)
    : False := by
  unfold form1108 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 19 would falsify these necessary sign disjuncts. -/
theorem conflict19 (x : Fin 35 → ℝ)
    (h0 : 0 < form1100 x)
    (h1 : form1100 x < 0)
    : False := by
  unfold form1100 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 20 would falsify these necessary sign disjuncts. -/
theorem conflict20 (x : Fin 35 → ℝ)
    (h0 : 0 < form1084 x)
    (h1 : form1084 x < 0)
    : False := by
  unfold form1084 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 21 would falsify these necessary sign disjuncts. -/
theorem conflict21 (x : Fin 35 → ℝ)
    (h0 : 0 < form1068 x)
    (h1 : form1068 x < 0)
    : False := by
  unfold form1068 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 22 would falsify these necessary sign disjuncts. -/
theorem conflict22 (x : Fin 35 → ℝ)
    (h0 : 0 < form1065 x)
    (h1 : form1065 x < 0)
    : False := by
  unfold form1065 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 23 would falsify these necessary sign disjuncts. -/
theorem conflict23 (x : Fin 35 → ℝ)
    (h0 : 0 < form1060 x)
    (h1 : form1060 x < 0)
    : False := by
  unfold form1060 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 24 would falsify these necessary sign disjuncts. -/
theorem conflict24 (x : Fin 35 → ℝ)
    (h0 : 0 < form1044 x)
    (h1 : form1044 x < 0)
    : False := by
  unfold form1044 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 25 would falsify these necessary sign disjuncts. -/
theorem conflict25 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : form1013 x < 0)
    : False := by
  unfold form1013 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 26 would falsify these necessary sign disjuncts. -/
theorem conflict26 (x : Fin 35 → ℝ)
    (h0 : 0 < form890 x)
    (h1 : form890 x < 0)
    : False := by
  unfold form890 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 27 would falsify these necessary sign disjuncts. -/
theorem conflict27 (x : Fin 35 → ℝ)
    (h0 : 0 < form1756 x)
    (h1 : form1234 x ≤ 0)
    (h2 : 0 ≤ form1384 x)
    : False := by
  unfold form1756 form1234 form1384 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 28 would falsify these necessary sign disjuncts. -/
theorem conflict28 (x : Fin 35 → ℝ)
    (h0 : form1752 x < 0)
    (h1 : form1154 x ≤ 0)
    (h2 : 0 ≤ form1497 x)
    : False := by
  unfold form1752 form1154 form1497 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 29 would falsify these necessary sign disjuncts. -/
theorem conflict29 (x : Fin 35 → ℝ)
    (h0 : 0 < form1740 x)
    (h1 : form1380 x < 0)
    (h2 : 0 < form1066 x)
    : False := by
  unfold form1740 form1380 form1066 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 30 would falsify these necessary sign disjuncts. -/
theorem conflict30 (x : Fin 35 → ℝ)
    (h0 : 0 < form1740 x)
    (h1 : form1084 x < 0)
    (h2 : 0 ≤ form1124 x)
    : False := by
  unfold form1740 form1084 form1124 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 31 would falsify these necessary sign disjuncts. -/
theorem conflict31 (x : Fin 35 → ℝ)
    (h0 : 0 < form1740 x)
    (h1 : 0 < form1066 x)
    (h2 : form1380 x ≤ 0)
    : False := by
  unfold form1740 form1066 form1380 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 32 would falsify these necessary sign disjuncts. -/
theorem conflict32 (x : Fin 35 → ℝ)
    (h0 : 0 < form1740 x)
    (h1 : form112 x < 0)
    (h2 : 0 ≤ form1764 x)
    : False := by
  unfold form1740 form112 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 33 would falsify these necessary sign disjuncts. -/
theorem conflict33 (x : Fin 35 → ℝ)
    (h0 : 0 < form1740 x)
    (h1 : form1084 x ≤ 0)
    (h2 : 0 ≤ form1124 x)
    : False := by
  unfold form1740 form1084 form1124 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 34 would falsify these necessary sign disjuncts. -/
theorem conflict34 (x : Fin 35 → ℝ)
    (h0 : form1740 x < 0)
    (h1 : 0 ≤ form1084 x)
    (h2 : form1124 x ≤ 0)
    : False := by
  unfold form1740 form1084 form1124 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 35 would falsify these necessary sign disjuncts. -/
theorem conflict35 (x : Fin 35 → ℝ)
    (h0 : 0 < form1700 x)
    (h1 : form60 x < 0)
    (h2 : form1740 x ≤ 0)
    : False := by
  unfold form1700 form60 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 36 would falsify these necessary sign disjuncts. -/
theorem conflict36 (x : Fin 35 → ℝ)
    (h0 : 0 < form1700 x)
    (h1 : form1044 x ≤ 0)
    (h2 : 0 ≤ form1124 x)
    : False := by
  unfold form1700 form1044 form1124 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 37 would falsify these necessary sign disjuncts. -/
theorem conflict37 (x : Fin 35 → ℝ)
    (h0 : form1700 x < 0)
    (h1 : 0 ≤ form1044 x)
    (h2 : form1124 x ≤ 0)
    : False := by
  unfold form1700 form1044 form1124 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 38 would falsify these necessary sign disjuncts. -/
theorem conflict38 (x : Fin 35 → ℝ)
    (h0 : form1700 x < 0)
    (h1 : form1066 x ≤ 0)
    (h2 : 0 ≤ form1292 x)
    : False := by
  unfold form1700 form1066 form1292 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 39 would falsify these necessary sign disjuncts. -/
theorem conflict39 (x : Fin 35 → ℝ)
    (h0 : 0 < form1644 x)
    (h1 : 0 < form1065 x)
    (h2 : form1188 x ≤ 0)
    : False := by
  unfold form1644 form1065 form1188 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 40 would falsify these necessary sign disjuncts. -/
theorem conflict40 (x : Fin 35 → ℝ)
    (h0 : 0 < form1644 x)
    (h1 : form1044 x < 0)
    (h2 : 0 ≤ form1092 x)
    : False := by
  unfold form1644 form1044 form1092 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 41 would falsify these necessary sign disjuncts. -/
theorem conflict41 (x : Fin 35 → ℝ)
    (h0 : 0 < form1644 x)
    (h1 : form1044 x ≤ 0)
    (h2 : 0 ≤ form1092 x)
    : False := by
  unfold form1644 form1044 form1092 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 42 would falsify these necessary sign disjuncts. -/
theorem conflict42 (x : Fin 35 → ℝ)
    (h0 : 0 < form1644 x)
    (h1 : form1212 x ≤ 0)
    (h2 : 0 ≤ form1468 x)
    : False := by
  unfold form1644 form1212 form1468 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 43 would falsify these necessary sign disjuncts. -/
theorem conflict43 (x : Fin 35 → ℝ)
    (h0 : form1644 x < 0)
    (h1 : 0 < form1044 x)
    (h2 : form1092 x ≤ 0)
    : False := by
  unfold form1644 form1044 form1092 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 44 would falsify these necessary sign disjuncts. -/
theorem conflict44 (x : Fin 35 → ℝ)
    (h0 : form1644 x < 0)
    (h1 : 0 ≤ form1044 x)
    (h2 : form1092 x ≤ 0)
    : False := by
  unfold form1644 form1044 form1092 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 45 would falsify these necessary sign disjuncts. -/
theorem conflict45 (x : Fin 35 → ℝ)
    (h0 : 0 < form1637 x)
    (h1 : 0 ≤ form1044 x)
    (h2 : form1212 x ≤ 0)
    : False := by
  unfold form1637 form1044 form1212 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 46 would falsify these necessary sign disjuncts. -/
theorem conflict46 (x : Fin 35 → ℝ)
    (h0 : form1637 x < 0)
    (h1 : form1044 x ≤ 0)
    (h2 : 0 ≤ form1212 x)
    : False := by
  unfold form1637 form1044 form1212 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 47 would falsify these necessary sign disjuncts. -/
theorem conflict47 (x : Fin 35 → ℝ)
    (h0 : 0 < form1606 x)
    (h1 : form295 x < 0)
    (h2 : 0 ≤ form1380 x)
    : False := by
  unfold form1606 form295 form1380 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 48 would falsify these necessary sign disjuncts. -/
theorem conflict48 (x : Fin 35 → ℝ)
    (h0 : form1584 x < 0)
    (h1 : 0 ≤ form1194 x)
    (h2 : 0 ≤ form1497 x)
    : False := by
  unfold form1584 form1194 form1497 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 49 would falsify these necessary sign disjuncts. -/
theorem conflict49 (x : Fin 35 → ℝ)
    (h0 : 0 < form1566 x)
    (h1 : 0 ≤ form1100 x)
    (h2 : form1210 x ≤ 0)
    : False := by
  unfold form1566 form1100 form1210 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 50 would falsify these necessary sign disjuncts. -/
theorem conflict50 (x : Fin 35 → ℝ)
    (h0 : form1529 x < 0)
    (h1 : 0 < form41 x)
    (h2 : 0 ≤ form1450 x)
    : False := by
  unfold form1529 form41 form1450 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 51 would falsify these necessary sign disjuncts. -/
theorem conflict51 (x : Fin 35 → ℝ)
    (h0 : 0 < form1502 x)
    (h1 : form1159 x ≤ 0)
    (h2 : 0 ≤ form1752 x)
    : False := by
  unfold form1502 form1159 form1752 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 52 would falsify these necessary sign disjuncts. -/
theorem conflict52 (x : Fin 35 → ℝ)
    (h0 : form1474 x < 0)
    (h1 : 0 ≤ form1384 x)
    (h2 : 0 ≤ form1764 x)
    : False := by
  unfold form1474 form1384 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 53 would falsify these necessary sign disjuncts. -/
theorem conflict53 (x : Fin 35 → ℝ)
    (h0 : 0 < form1473 x)
    (h1 : form944 x < 0)
    (h2 : form1060 x ≤ 0)
    : False := by
  unfold form1473 form944 form1060 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 54 would falsify these necessary sign disjuncts. -/
theorem conflict54 (x : Fin 35 → ℝ)
    (h0 : 0 < form1468 x)
    (h1 : form1212 x ≤ 0)
    (h2 : 0 ≤ form1644 x)
    : False := by
  unfold form1468 form1212 form1644 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 55 would falsify these necessary sign disjuncts. -/
theorem conflict55 (x : Fin 35 → ℝ)
    (h0 : 0 < form1444 x)
    (h1 : form1028 x ≤ 0)
    (h2 : form1159 x ≤ 0)
    : False := by
  unfold form1444 form1028 form1159 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 56 would falsify these necessary sign disjuncts. -/
theorem conflict56 (x : Fin 35 → ℝ)
    (h0 : 0 < form1359 x)
    (h1 : 0 < form111 x)
    (h2 : form1574 x ≤ 0)
    : False := by
  unfold form1359 form111 form1574 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 57 would falsify these necessary sign disjuncts. -/
theorem conflict57 (x : Fin 35 → ℝ)
    (h0 : form1313 x < 0)
    (h1 : 0 < form41 x)
    (h2 : 0 ≤ form1210 x)
    : False := by
  unfold form1313 form41 form1210 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 58 would falsify these necessary sign disjuncts. -/
theorem conflict58 (x : Fin 35 → ℝ)
    (h0 : 0 < form1295 x)
    (h1 : form196 x < 0)
    (h2 : form1191 x ≤ 0)
    : False := by
  unfold form1295 form196 form1191 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 59 would falsify these necessary sign disjuncts. -/
theorem conflict59 (x : Fin 35 → ℝ)
    (h0 : 0 < form1292 x)
    (h1 : form60 x < 0)
    (h2 : form1380 x ≤ 0)
    : False := by
  unfold form1292 form60 form1380 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 60 would falsify these necessary sign disjuncts. -/
theorem conflict60 (x : Fin 35 → ℝ)
    (h0 : form1292 x < 0)
    (h1 : 0 < form175 x)
    (h2 : 0 ≤ form1044 x)
    : False := by
  unfold form1292 form175 form1044 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 61 would falsify these necessary sign disjuncts. -/
theorem conflict61 (x : Fin 35 → ℝ)
    (h0 : form1289 x < 0)
    (h1 : 0 < form41 x)
    (h2 : 0 ≤ form1186 x)
    : False := by
  unfold form1289 form41 form1186 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 62 would falsify these necessary sign disjuncts. -/
theorem conflict62 (x : Fin 35 → ℝ)
    (h0 : 0 < form1281 x)
    (h1 : 0 < form110 x)
    (h2 : form1220 x ≤ 0)
    : False := by
  unfold form1281 form110 form1220 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 63 would falsify these necessary sign disjuncts. -/
theorem conflict63 (x : Fin 35 → ℝ)
    (h0 : 0 < form1263 x)
    (h1 : form1566 x ≤ 0)
    (h2 : form1658 x ≤ 0)
    : False := by
  unfold form1263 form1566 form1658 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 64 would falsify these necessary sign disjuncts. -/
theorem conflict64 (x : Fin 35 → ℝ)
    (h0 : 0 < form1259 x)
    (h1 : 0 < form754 x)
    (h2 : form750 x < 0)
    : False := by
  unfold form1259 form754 form750 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 65 would falsify these necessary sign disjuncts. -/
theorem conflict65 (x : Fin 35 → ℝ)
    (h0 : form1234 x < 0)
    (h1 : form61 x < 0)
    (h2 : 0 ≤ form1316 x)
    : False := by
  unfold form1234 form61 form1316 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 66 would falsify these necessary sign disjuncts. -/
theorem conflict66 (x : Fin 35 → ℝ)
    (h0 : 0 < form1226 x)
    (h1 : form1100 x ≤ 0)
    (h2 : form1502 x ≤ 0)
    : False := by
  unfold form1226 form1100 form1502 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 67 would falsify these necessary sign disjuncts. -/
theorem conflict67 (x : Fin 35 → ℝ)
    (h0 : form1226 x < 0)
    (h1 : 0 < form129 x)
    (h2 : 0 ≤ form1178 x)
    : False := by
  unfold form1226 form129 form1178 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 68 would falsify these necessary sign disjuncts. -/
theorem conflict68 (x : Fin 35 → ℝ)
    (h0 : 0 < form1220 x)
    (h1 : 0 < form39 x)
    (h2 : form1204 x ≤ 0)
    : False := by
  unfold form1220 form39 form1204 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 69 would falsify these necessary sign disjuncts. -/
theorem conflict69 (x : Fin 35 → ℝ)
    (h0 : 0 < form1212 x)
    (h1 : form60 x < 0)
    (h2 : form1228 x ≤ 0)
    : False := by
  unfold form1212 form60 form1228 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 70 would falsify these necessary sign disjuncts. -/
theorem conflict70 (x : Fin 35 → ℝ)
    (h0 : form1212 x < 0)
    (h1 : 0 ≤ form1044 x)
    (h2 : 0 ≤ form1637 x)
    : False := by
  unfold form1212 form1044 form1637 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 71 would falsify these necessary sign disjuncts. -/
theorem conflict71 (x : Fin 35 → ℝ)
    (h0 : form1210 x < 0)
    (h1 : 0 ≤ form1100 x)
    (h2 : 0 ≤ form1566 x)
    : False := by
  unfold form1210 form1100 form1566 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 72 would falsify these necessary sign disjuncts. -/
theorem conflict72 (x : Fin 35 → ℝ)
    (h0 : form1194 x < 0)
    (h1 : form1497 x ≤ 0)
    (h2 : 0 ≤ form1584 x)
    : False := by
  unfold form1194 form1497 form1584 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 73 would falsify these necessary sign disjuncts. -/
theorem conflict73 (x : Fin 35 → ℝ)
    (h0 : 0 < form1192 x)
    (h1 : 0 ≤ form943 x)
    (h2 : form1212 x ≤ 0)
    : False := by
  unfold form1192 form943 form1212 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 74 would falsify these necessary sign disjuncts. -/
theorem conflict74 (x : Fin 35 → ℝ)
    (h0 : 0 < form1188 x)
    (h1 : form1065 x ≤ 0)
    (h2 : form1644 x ≤ 0)
    : False := by
  unfold form1188 form1065 form1644 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 75 would falsify these necessary sign disjuncts. -/
theorem conflict75 (x : Fin 35 → ℝ)
    (h0 : 0 < form1167 x)
    (h1 : 0 < form92 x)
    (h2 : form1430 x ≤ 0)
    : False := by
  unfold form1167 form92 form1430 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 76 would falsify these necessary sign disjuncts. -/
theorem conflict76 (x : Fin 35 → ℝ)
    (h0 : 0 < form1159 x)
    (h1 : form411 x < 0)
    (h2 : form1422 x ≤ 0)
    : False := by
  unfold form1159 form411 form1422 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 77 would falsify these necessary sign disjuncts. -/
theorem conflict77 (x : Fin 35 → ℝ)
    (h0 : 0 < form1154 x)
    (h1 : 0 < form235 x)
    (h2 : form1226 x ≤ 0)
    : False := by
  unfold form1154 form235 form1226 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 78 would falsify these necessary sign disjuncts. -/
theorem conflict78 (x : Fin 35 → ℝ)
    (h0 : form1154 x < 0)
    (h1 : 0 ≤ form1497 x)
    (h2 : form1752 x ≤ 0)
    : False := by
  unfold form1154 form1497 form1752 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 79 would falsify these necessary sign disjuncts. -/
theorem conflict79 (x : Fin 35 → ℝ)
    (h0 : 0 < form1124 x)
    (h1 : 0 < form175 x)
    (h2 : form1066 x ≤ 0)
    : False := by
  unfold form1124 form175 form1066 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 80 would falsify these necessary sign disjuncts. -/
theorem conflict80 (x : Fin 35 → ℝ)
    (h0 : form1124 x < 0)
    (h1 : 0 < form1084 x)
    (h2 : form1740 x ≤ 0)
    : False := by
  unfold form1124 form1084 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 81 would falsify these necessary sign disjuncts. -/
theorem conflict81 (x : Fin 35 → ℝ)
    (h0 : form1124 x < 0)
    (h1 : 0 ≤ form1084 x)
    (h2 : form1740 x ≤ 0)
    : False := by
  unfold form1124 form1084 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 82 would falsify these necessary sign disjuncts. -/
theorem conflict82 (x : Fin 35 → ℝ)
    (h0 : form1109 x < 0)
    (h1 : 0 < form121 x)
    (h2 : 0 ≤ form1100 x)
    : False := by
  unfold form1109 form121 form1100 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 83 would falsify these necessary sign disjuncts. -/
theorem conflict83 (x : Fin 35 → ℝ)
    (h0 : 0 < form1100 x)
    (h1 : 0 < form41 x)
    (h2 : form1068 x ≤ 0)
    : False := by
  unfold form1100 form41 form1068 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 84 would falsify these necessary sign disjuncts. -/
theorem conflict84 (x : Fin 35 → ℝ)
    (h0 : form1092 x < 0)
    (h1 : 0 ≤ form1044 x)
    (h2 : form1644 x ≤ 0)
    : False := by
  unfold form1092 form1044 form1644 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 85 would falsify these necessary sign disjuncts. -/
theorem conflict85 (x : Fin 35 → ℝ)
    (h0 : 0 < form1084 x)
    (h1 : form1124 x ≤ 0)
    (h2 : form1740 x ≤ 0)
    : False := by
  unfold form1084 form1124 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 86 would falsify these necessary sign disjuncts. -/
theorem conflict86 (x : Fin 35 → ℝ)
    (h0 : form1084 x < 0)
    (h1 : 0 < form111 x)
    (h2 : 0 ≤ form1092 x)
    : False := by
  unfold form1084 form111 form1092 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 87 would falsify these necessary sign disjuncts. -/
theorem conflict87 (x : Fin 35 → ℝ)
    (h0 : 0 < form1069 x)
    (h1 : form1024 x < 0)
    (h2 : form1101 x ≤ 0)
    : False := by
  unfold form1069 form1024 form1101 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 88 would falsify these necessary sign disjuncts. -/
theorem conflict88 (x : Fin 35 → ℝ)
    (h0 : 0 < form1068 x)
    (h1 : 0 < form39 x)
    (h2 : form1028 x ≤ 0)
    : False := by
  unfold form1068 form39 form1028 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 89 would falsify these necessary sign disjuncts. -/
theorem conflict89 (x : Fin 35 → ℝ)
    (h0 : form1068 x < 0)
    (h1 : 0 < form41 x)
    (h2 : 0 ≤ form1100 x)
    : False := by
  unfold form1068 form41 form1100 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 90 would falsify these necessary sign disjuncts. -/
theorem conflict90 (x : Fin 35 → ℝ)
    (h0 : 0 < form1066 x)
    (h1 : form1380 x ≤ 0)
    (h2 : 0 ≤ form1740 x)
    : False := by
  unfold form1066 form1380 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 91 would falsify these necessary sign disjuncts. -/
theorem conflict91 (x : Fin 35 → ℝ)
    (h0 : 0 < form1065 x)
    (h1 : form1359 x ≤ 0)
    (h2 : 0 ≤ form1550 x)
    : False := by
  unfold form1065 form1359 form1550 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 92 would falsify these necessary sign disjuncts. -/
theorem conflict92 (x : Fin 35 → ℝ)
    (h0 : form1064 x < 0)
    (h1 : 0 ≤ form994 x)
    (h2 : 0 ≤ form1092 x)
    : False := by
  unfold form1064 form994 form1092 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 93 would falsify these necessary sign disjuncts. -/
theorem conflict93 (x : Fin 35 → ℝ)
    (h0 : form1064 x < 0)
    (h1 : 0 ≤ form1005 x)
    (h2 : 0 ≤ form1124 x)
    : False := by
  unfold form1064 form1005 form1124 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 94 would falsify these necessary sign disjuncts. -/
theorem conflict94 (x : Fin 35 → ℝ)
    (h0 : 0 < form1047 x)
    (h1 : 0 ≤ form995 x)
    (h2 : form1191 x ≤ 0)
    : False := by
  unfold form1047 form995 form1191 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 95 would falsify these necessary sign disjuncts. -/
theorem conflict95 (x : Fin 35 → ℝ)
    (h0 : 0 < form1044 x)
    (h1 : form1092 x ≤ 0)
    (h2 : form1644 x ≤ 0)
    : False := by
  unfold form1044 form1092 form1644 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 96 would falsify these necessary sign disjuncts. -/
theorem conflict96 (x : Fin 35 → ℝ)
    (h0 : 0 < form1029 x)
    (h1 : form1020 x < 0)
    (h2 : form1101 x ≤ 0)
    : False := by
  unfold form1029 form1020 form1101 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 97 would falsify these necessary sign disjuncts. -/
theorem conflict97 (x : Fin 35 → ℝ)
    (h0 : 0 < form1029 x)
    (h1 : form1013 x ≤ 0)
    (h2 : form1069 x ≤ 0)
    : False := by
  unfold form1029 form1013 form1069 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 98 would falsify these necessary sign disjuncts. -/
theorem conflict98 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 ≤ form1024 x)
    : False := by
  unfold form1020 form1013 form1024 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 99 would falsify these necessary sign disjuncts. -/
theorem conflict99 (x : Fin 35 → ℝ)
    (h0 : 0 < form904 x)
    (h1 : form890 x ≤ 0)
    (h2 : form1013 x ≤ 0)
    : False := by
  unfold form904 form890 form1013 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2
  exact (lt_irrefl _ impossible)

#print axioms conflict99
end E827Upper.Hard34352390144
