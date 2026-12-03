module

public import Proof.HardForms34327166976
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace E827Upper.Hard34327166976
set_option maxHeartbeats 0
set_option maxRecDepth 20000

/-- Falsifying clause 0 would falsify these necessary sign disjuncts. -/
theorem conflict0 (x : Fin 35 → ℝ)
    (h0 : 0 < form1734 x)
    (h1 : form1734 x < 0)
    : False := by
  unfold form1734 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1 would falsify these necessary sign disjuncts. -/
theorem conflict1 (x : Fin 35 → ℝ)
    (h0 : 0 < form1704 x)
    (h1 : form1704 x < 0)
    : False := by
  unfold form1704 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 2 would falsify these necessary sign disjuncts. -/
theorem conflict2 (x : Fin 35 → ℝ)
    (h0 : 0 < form1626 x)
    (h1 : form1626 x < 0)
    : False := by
  unfold form1626 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 3 would falsify these necessary sign disjuncts. -/
theorem conflict3 (x : Fin 35 → ℝ)
    (h0 : 0 < form1612 x)
    (h1 : form1612 x < 0)
    : False := by
  unfold form1612 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 4 would falsify these necessary sign disjuncts. -/
theorem conflict4 (x : Fin 35 → ℝ)
    (h0 : 0 < form1596 x)
    (h1 : form1596 x < 0)
    : False := by
  unfold form1596 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 5 would falsify these necessary sign disjuncts. -/
theorem conflict5 (x : Fin 35 → ℝ)
    (h0 : 0 < form1578 x)
    (h1 : form1578 x < 0)
    : False := by
  unfold form1578 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 6 would falsify these necessary sign disjuncts. -/
theorem conflict6 (x : Fin 35 → ℝ)
    (h0 : 0 < form1480 x)
    (h1 : form1480 x < 0)
    : False := by
  unfold form1480 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 7 would falsify these necessary sign disjuncts. -/
theorem conflict7 (x : Fin 35 → ℝ)
    (h0 : 0 < form1401 x)
    (h1 : form1401 x < 0)
    : False := by
  unfold form1401 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 8 would falsify these necessary sign disjuncts. -/
theorem conflict8 (x : Fin 35 → ℝ)
    (h0 : 0 < form1378 x)
    (h1 : form1378 x < 0)
    : False := by
  unfold form1378 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 9 would falsify these necessary sign disjuncts. -/
theorem conflict9 (x : Fin 35 → ℝ)
    (h0 : 0 < form1370 x)
    (h1 : form1370 x < 0)
    : False := by
  unfold form1370 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 10 would falsify these necessary sign disjuncts. -/
theorem conflict10 (x : Fin 35 → ℝ)
    (h0 : 0 < form1330 x)
    (h1 : form1330 x < 0)
    : False := by
  unfold form1330 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 11 would falsify these necessary sign disjuncts. -/
theorem conflict11 (x : Fin 35 → ℝ)
    (h0 : 0 < form1172 x)
    (h1 : form1172 x < 0)
    : False := by
  unfold form1172 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 12 would falsify these necessary sign disjuncts. -/
theorem conflict12 (x : Fin 35 → ℝ)
    (h0 : 0 < form1116 x)
    (h1 : form1116 x < 0)
    : False := by
  unfold form1116 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 13 would falsify these necessary sign disjuncts. -/
theorem conflict13 (x : Fin 35 → ℝ)
    (h0 : 0 < form1108 x)
    (h1 : form1108 x < 0)
    : False := by
  unfold form1108 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 14 would falsify these necessary sign disjuncts. -/
theorem conflict14 (x : Fin 35 → ℝ)
    (h0 : 0 < form1076 x)
    (h1 : form1076 x < 0)
    : False := by
  unfold form1076 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 15 would falsify these necessary sign disjuncts. -/
theorem conflict15 (x : Fin 35 → ℝ)
    (h0 : 0 < form1068 x)
    (h1 : form1068 x < 0)
    : False := by
  unfold form1068 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 16 would falsify these necessary sign disjuncts. -/
theorem conflict16 (x : Fin 35 → ℝ)
    (h0 : 0 < form1066 x)
    (h1 : form1066 x < 0)
    : False := by
  unfold form1066 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 17 would falsify these necessary sign disjuncts. -/
theorem conflict17 (x : Fin 35 → ℝ)
    (h0 : 0 < form1058 x)
    (h1 : form1058 x < 0)
    : False := by
  unfold form1058 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 18 would falsify these necessary sign disjuncts. -/
theorem conflict18 (x : Fin 35 → ℝ)
    (h0 : 0 < form944 x)
    (h1 : form944 x < 0)
    : False := by
  unfold form944 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 19 would falsify these necessary sign disjuncts. -/
theorem conflict19 (x : Fin 35 → ℝ)
    (h0 : 0 < form1704 x)
    (h1 : form1480 x < 0)
    (h2 : 0 < form429 x)
    : False := by
  unfold form1704 form1480 form429 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 20 would falsify these necessary sign disjuncts. -/
theorem conflict20 (x : Fin 35 → ℝ)
    (h0 : 0 < form1704 x)
    (h1 : 0 < form429 x)
    (h2 : form1480 x ≤ 0)
    : False := by
  unfold form1704 form429 form1480 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 21 would falsify these necessary sign disjuncts. -/
theorem conflict21 (x : Fin 35 → ℝ)
    (h0 : 0 < form1651 x)
    (h1 : 0 < form757 x)
    (h2 : form756 x < 0)
    : False := by
  unfold form1651 form757 form756 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 22 would falsify these necessary sign disjuncts. -/
theorem conflict22 (x : Fin 35 → ℝ)
    (h0 : form1618 x < 0)
    (h1 : 0 < form133 x)
    (h2 : 0 ≤ form1330 x)
    : False := by
  unfold form1618 form133 form1330 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 23 would falsify these necessary sign disjuncts. -/
theorem conflict23 (x : Fin 35 → ℝ)
    (h0 : 0 < form1612 x)
    (h1 : 0 < form60 x)
    (h2 : form1596 x ≤ 0)
    : False := by
  unfold form1612 form60 form1596 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 24 would falsify these necessary sign disjuncts. -/
theorem conflict24 (x : Fin 35 → ℝ)
    (h0 : 0 < form1604 x)
    (h1 : form78 x < 0)
    (h2 : form1620 x ≤ 0)
    : False := by
  unfold form1604 form78 form1620 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 25 would falsify these necessary sign disjuncts. -/
theorem conflict25 (x : Fin 35 → ℝ)
    (h0 : form1480 x < 0)
    (h1 : 0 < form429 x)
    (h2 : 0 ≤ form1704 x)
    : False := by
  unfold form1480 form429 form1704 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 26 would falsify these necessary sign disjuncts. -/
theorem conflict26 (x : Fin 35 → ℝ)
    (h0 : form1378 x < 0)
    (h1 : form1480 x ≤ 0)
    (h2 : 0 ≤ form1551 x)
    : False := by
  unfold form1378 form1480 form1551 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 27 would falsify these necessary sign disjuncts. -/
theorem conflict27 (x : Fin 35 → ℝ)
    (h0 : 0 < form1348 x)
    (h1 : 0 < form36 x)
    (h2 : form1332 x ≤ 0)
    : False := by
  unfold form1348 form36 form1332 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 28 would falsify these necessary sign disjuncts. -/
theorem conflict28 (x : Fin 35 → ℝ)
    (h0 : 0 < form1203 x)
    (h1 : 0 < form868 x)
    (h2 : form903 x ≤ 0)
    : False := by
  unfold form1203 form868 form903 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 29 would falsify these necessary sign disjuncts. -/
theorem conflict29 (x : Fin 35 → ℝ)
    (h0 : 0 < form1203 x)
    (h1 : form765 x < 0)
    (h2 : 0 ≤ form944 x)
    : False := by
  unfold form1203 form765 form944 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 30 would falsify these necessary sign disjuncts. -/
theorem conflict30 (x : Fin 35 → ℝ)
    (h0 : 0 < form1196 x)
    (h1 : 0 ≤ form1084 x)
    (h2 : form1108 x ≤ 0)
    : False := by
  unfold form1196 form1084 form1108 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 31 would falsify these necessary sign disjuncts. -/
theorem conflict31 (x : Fin 35 → ℝ)
    (h0 : form1124 x < 0)
    (h1 : form80 x < 0)
    (h2 : 0 ≤ form1092 x)
    : False := by
  unfold form1124 form80 form1092 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 32 would falsify these necessary sign disjuncts. -/
theorem conflict32 (x : Fin 35 → ℝ)
    (h0 : 0 < form1108 x)
    (h1 : 0 < form41 x)
    (h2 : form1076 x ≤ 0)
    : False := by
  unfold form1108 form41 form1076 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 33 would falsify these necessary sign disjuncts. -/
theorem conflict33 (x : Fin 35 → ℝ)
    (h0 : form1108 x < 0)
    (h1 : 0 ≤ form1084 x)
    (h2 : 0 ≤ form1196 x)
    : False := by
  unfold form1108 form1084 form1196 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 34 would falsify these necessary sign disjuncts. -/
theorem conflict34 (x : Fin 35 → ℝ)
    (h0 : form1092 x < 0)
    (h1 : form78 x < 0)
    (h2 : 0 ≤ form1052 x)
    : False := by
  unfold form1092 form78 form1052 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 35 would falsify these necessary sign disjuncts. -/
theorem conflict35 (x : Fin 35 → ℝ)
    (h0 : form1084 x < 0)
    (h1 : 0 ≤ form1108 x)
    (h2 : form1196 x ≤ 0)
    : False := by
  unfold form1084 form1108 form1196 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 36 would falsify these necessary sign disjuncts. -/
theorem conflict36 (x : Fin 35 → ℝ)
    (h0 : 0 < form1066 x)
    (h1 : 0 < form246 x)
    (h2 : form1378 x ≤ 0)
    : False := by
  unfold form1066 form246 form1378 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 37 would falsify these necessary sign disjuncts. -/
theorem conflict37 (x : Fin 35 → ℝ)
    (h0 : form1057 x < 0)
    (h1 : form116 x < 0)
    (h2 : 0 ≤ form1065 x)
    : False := by
  unfold form1057 form116 form1065 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 38 would falsify these necessary sign disjuncts. -/
theorem conflict38 (x : Fin 35 → ℝ)
    (h0 : 0 < form1047 x)
    (h1 : 0 ≤ form995 x)
    (h2 : form1340 x ≤ 0)
    : False := by
  unfold form1047 form995 form1340 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 39 would falsify these necessary sign disjuncts. -/
theorem conflict39 (x : Fin 35 → ℝ)
    (h0 : 0 < form1044 x)
    (h1 : form1108 x ≤ 0)
    (h2 : 0 ≤ form1156 x)
    : False := by
  unfold form1044 form1108 form1156 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 40 would falsify these necessary sign disjuncts. -/
theorem conflict40 (x : Fin 35 → ℝ)
    (h0 : form470 x < 0)
    (h1 : 0 ≤ form1306 x)
    (h2 : form1578 x ≤ 0)
    : False := by
  unfold form470 form1306 form1578 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 41 would falsify these necessary sign disjuncts. -/
theorem conflict41 (x : Fin 35 → ℝ)
    (h0 : form470 x < 0)
    (h1 : 0 ≤ form1401 x)
    (h2 : form1649 x ≤ 0)
    : False := by
  unfold form470 form1401 form1649 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 42 would falsify these necessary sign disjuncts. -/
theorem conflict42 (x : Fin 35 → ℝ)
    (h0 : 0 < form465 x)
    (h1 : form1330 x ≤ 0)
    (h2 : 0 ≤ form1578 x)
    : False := by
  unfold form465 form1330 form1578 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 43 would falsify these necessary sign disjuncts. -/
theorem conflict43 (x : Fin 35 → ℝ)
    (h0 : 0 < form465 x)
    (h1 : form1425 x ≤ 0)
    (h2 : 0 ≤ form1649 x)
    : False := by
  unfold form465 form1425 form1649 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 44 would falsify these necessary sign disjuncts. -/
theorem conflict44 (x : Fin 35 → ℝ)
    (h0 : 0 < form429 x)
    (h1 : 0 ≤ form1378 x)
    (h2 : form1626 x ≤ 0)
    : False := by
  unfold form429 form1378 form1626 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 45 would falsify these necessary sign disjuncts. -/
theorem conflict45 (x : Fin 35 → ℝ)
    (h0 : 0 < form429 x)
    (h1 : form1480 x ≤ 0)
    (h2 : 0 ≤ form1704 x)
    : False := by
  unfold form429 form1480 form1704 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 46 would falsify these necessary sign disjuncts. -/
theorem conflict46 (x : Fin 35 → ℝ)
    (h0 : form404 x < 0)
    (h1 : 0 ≤ form1551 x)
    (h2 : form1732 x ≤ 0)
    : False := by
  unfold form404 form1551 form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 47 would falsify these necessary sign disjuncts. -/
theorem conflict47 (x : Fin 35 → ℝ)
    (h0 : 0 < form370 x)
    (h1 : 0 ≤ form1527 x)
    (h2 : form1551 x ≤ 0)
    : False := by
  unfold form370 form1527 form1551 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 48 would falsify these necessary sign disjuncts. -/
theorem conflict48 (x : Fin 35 → ℝ)
    (h0 : 0 < form357 x)
    (h1 : 0 ≤ form1340 x)
    (h2 : form1588 x ≤ 0)
    : False := by
  unfold form357 form1340 form1588 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 49 would falsify these necessary sign disjuncts. -/
theorem conflict49 (x : Fin 35 → ℝ)
    (h0 : 0 < form246 x)
    (h1 : 0 ≤ form1066 x)
    (h2 : form1378 x ≤ 0)
    : False := by
  unfold form246 form1066 form1378 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 50 would falsify these necessary sign disjuncts. -/
theorem conflict50 (x : Fin 35 → ℝ)
    (h0 : 0 < form179 x)
    (h1 : form1058 x ≤ 0)
    (h2 : 0 ≤ form1128 x)
    : False := by
  unfold form179 form1058 form1128 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 51 would falsify these necessary sign disjuncts. -/
theorem conflict51 (x : Fin 35 → ℝ)
    (h0 : 0 < form133 x)
    (h1 : 0 ≤ form1330 x)
    (h2 : form1618 x ≤ 0)
    : False := by
  unfold form133 form1330 form1618 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 52 would falsify these necessary sign disjuncts. -/
theorem conflict52 (x : Fin 35 → ℝ)
    (h0 : 0 < form128 x)
    (h1 : form1108 x ≤ 0)
    (h2 : 0 ≤ form1124 x)
    : False := by
  unfold form128 form1108 form1124 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 53 would falsify these necessary sign disjuncts. -/
theorem conflict53 (x : Fin 35 → ℝ)
    (h0 : form116 x < 0)
    (h1 : form1057 x ≤ 0)
    (h2 : 0 ≤ form1065 x)
    : False := by
  unfold form116 form1057 form1065 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 54 would falsify these necessary sign disjuncts. -/
theorem conflict54 (x : Fin 35 → ℝ)
    (h0 : form80 x < 0)
    (h1 : 0 ≤ form1092 x)
    (h2 : form1124 x ≤ 0)
    : False := by
  unfold form80 form1092 form1124 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 55 would falsify these necessary sign disjuncts. -/
theorem conflict55 (x : Fin 35 → ℝ)
    (h0 : 0 < form62 x)
    (h1 : form1084 x ≤ 0)
    (h2 : 0 ≤ form1116 x)
    : False := by
  unfold form62 form1084 form1116 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 56 would falsify these necessary sign disjuncts. -/
theorem conflict56 (x : Fin 35 → ℝ)
    (h0 : 0 < form60 x)
    (h1 : 0 ≤ form1156 x)
    (h2 : form1196 x ≤ 0)
    : False := by
  unfold form60 form1156 form1196 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 57 would falsify these necessary sign disjuncts. -/
theorem conflict57 (x : Fin 35 → ℝ)
    (h0 : 0 < form58 x)
    (h1 : form1580 x ≤ 0)
    (h2 : 0 ≤ form1612 x)
    : False := by
  unfold form58 form1580 form1612 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 58 would falsify these necessary sign disjuncts. -/
theorem conflict58 (x : Fin 35 → ℝ)
    (h0 : form1629 x < 0)
    (h1 : 0 < form246 x)
    (h2 : 0 < form179 x)
    (h3 : 0 < form175 x)
    : False := by
  unfold form1629 form246 form179 form175 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 59 would falsify these necessary sign disjuncts. -/
theorem conflict59 (x : Fin 35 → ℝ)
    (h0 : 0 < form1579 x)
    (h1 : 0 < form757 x)
    (h2 : form756 x < 0)
    (h3 : form740 x < 0)
    : False := by
  unfold form1579 form757 form756 form740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 60 would falsify these necessary sign disjuncts. -/
theorem conflict60 (x : Fin 35 → ℝ)
    (h0 : form1551 x < 0)
    (h1 : 0 < form246 x)
    (h2 : 0 ≤ form1066 x)
    (h3 : 0 ≤ form1480 x)
    : False := by
  unfold form1551 form246 form1066 form1480 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 61 would falsify these necessary sign disjuncts. -/
theorem conflict61 (x : Fin 35 → ℝ)
    (h0 : form1480 x < 0)
    (h1 : 0 < form519 x)
    (h2 : form134 x < 0)
    (h3 : 0 ≤ form1527 x)
    : False := by
  unfold form1480 form519 form134 form1527 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 62 would falsify these necessary sign disjuncts. -/
theorem conflict62 (x : Fin 35 → ℝ)
    (h0 : 0 < form1403 x)
    (h1 : 0 < form757 x)
    (h2 : form756 x < 0)
    (h3 : form736 x < 0)
    : False := by
  unfold form1403 form757 form756 form736 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 63 would falsify these necessary sign disjuncts. -/
theorem conflict63 (x : Fin 35 → ℝ)
    (h0 : 0 < form1401 x)
    (h1 : form470 x < 0)
    (h2 : 0 < form465 x)
    (h3 : form1425 x ≤ 0)
    : False := by
  unfold form1401 form470 form465 form1425 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 64 would falsify these necessary sign disjuncts. -/
theorem conflict64 (x : Fin 35 → ℝ)
    (h0 : 0 < form1372 x)
    (h1 : 0 < form629 x)
    (h2 : 0 < form429 x)
    (h3 : form1620 x ≤ 0)
    : False := by
  unfold form1372 form629 form429 form1620 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 65 would falsify these necessary sign disjuncts. -/
theorem conflict65 (x : Fin 35 → ℝ)
    (h0 : form1068 x < 0)
    (h1 : 0 < form629 x)
    (h2 : 0 < form62 x)
    (h3 : 0 ≤ form1100 x)
    : False := by
  unfold form1068 form629 form62 form1100 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 66 would falsify these necessary sign disjuncts. -/
theorem conflict66 (x : Fin 35 → ℝ)
    (h0 : 0 < form1066 x)
    (h1 : 0 < form719 x)
    (h2 : form116 x < 0)
    (h3 : form1058 x ≤ 0)
    : False := by
  unfold form1066 form719 form116 form1058 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 67 would falsify these necessary sign disjuncts. -/
theorem conflict67 (x : Fin 35 → ℝ)
    (h0 : 0 < form1066 x)
    (h1 : 0 < form246 x)
    (h2 : 0 ≤ form1480 x)
    (h3 : form1551 x ≤ 0)
    : False := by
  unfold form1066 form246 form1480 form1551 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 68 would falsify these necessary sign disjuncts. -/
theorem conflict68 (x : Fin 35 → ℝ)
    (h0 : form1066 x < 0)
    (h1 : form247 x < 0)
    (h2 : form1401 x ≤ 0)
    (h3 : 0 ≤ form1551 x)
    : False := by
  unfold form1066 form247 form1401 form1551 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 69 would falsify these necessary sign disjuncts. -/
theorem conflict69 (x : Fin 35 → ℝ)
    (h0 : form1058 x < 0)
    (h1 : 0 < form719 x)
    (h2 : form116 x < 0)
    (h3 : 0 ≤ form1066 x)
    : False := by
  unfold form1058 form719 form116 form1066 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 70 would falsify these necessary sign disjuncts. -/
theorem conflict70 (x : Fin 35 → ℝ)
    (h0 : 0 < form944 x)
    (h1 : 0 < form794 x)
    (h2 : form765 x < 0)
    (h3 : form756 x < 0)
    : False := by
  unfold form944 form794 form765 form756 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 71 would falsify these necessary sign disjuncts. -/
theorem conflict71 (x : Fin 35 → ℝ)
    (h0 : 0 < form944 x)
    (h1 : form765 x < 0)
    (h2 : form756 x < 0)
    (h3 : 0 ≤ form794 x)
    : False := by
  unfold form944 form765 form756 form794 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 72 would falsify these necessary sign disjuncts. -/
theorem conflict72 (x : Fin 35 → ℝ)
    (h0 : 0 < form794 x)
    (h1 : form765 x < 0)
    (h2 : form756 x < 0)
    (h3 : 0 ≤ form944 x)
    : False := by
  unfold form794 form765 form756 form944 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 73 would falsify these necessary sign disjuncts. -/
theorem conflict73 (x : Fin 35 → ℝ)
    (h0 : form765 x < 0)
    (h1 : form756 x < 0)
    (h2 : 0 ≤ form794 x)
    (h3 : 0 ≤ form944 x)
    : False := by
  unfold form765 form756 form794 form944 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 74 would falsify these necessary sign disjuncts. -/
theorem conflict74 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : form116 x < 0)
    (h2 : form1058 x ≤ 0)
    (h3 : 0 ≤ form1066 x)
    : False := by
  unfold form719 form116 form1058 form1066 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 75 would falsify these necessary sign disjuncts. -/
theorem conflict75 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : form116 x < 0)
    (h2 : form1504 x ≤ 0)
    (h3 : 0 ≤ form1551 x)
    : False := by
  unfold form719 form116 form1504 form1551 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 76 would falsify these necessary sign disjuncts. -/
theorem conflict76 (x : Fin 35 → ℝ)
    (h0 : 0 < form629 x)
    (h1 : 0 < form429 x)
    (h2 : 0 ≤ form1356 x)
    (h3 : form1604 x ≤ 0)
    : False := by
  unfold form629 form429 form1356 form1604 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 77 would falsify these necessary sign disjuncts. -/
theorem conflict77 (x : Fin 35 → ℝ)
    (h0 : 0 < form629 x)
    (h1 : 0 < form62 x)
    (h2 : form1068 x ≤ 0)
    (h3 : 0 ≤ form1100 x)
    : False := by
  unfold form629 form62 form1068 form1100 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 78 would falsify these necessary sign disjuncts. -/
theorem conflict78 (x : Fin 35 → ℝ)
    (h0 : 0 < form629 x)
    (h1 : 0 < form62 x)
    (h2 : form1076 x ≤ 0)
    (h3 : 0 ≤ form1108 x)
    : False := by
  unfold form629 form62 form1076 form1108 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 79 would falsify these necessary sign disjuncts. -/
theorem conflict79 (x : Fin 35 → ℝ)
    (h0 : 0 < form624 x)
    (h1 : 0 < form429 x)
    (h2 : 0 ≤ form1436 x)
    (h3 : form1660 x ≤ 0)
    : False := by
  unfold form624 form429 form1436 form1660 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 80 would falsify these necessary sign disjuncts. -/
theorem conflict80 (x : Fin 35 → ℝ)
    (h0 : 0 < form624 x)
    (h1 : 0 < form429 x)
    (h2 : form1527 x ≤ 0)
    (h3 : 0 ≤ form1727 x)
    : False := by
  unfold form624 form429 form1527 form1727 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 81 would falsify these necessary sign disjuncts. -/
theorem conflict81 (x : Fin 35 → ℝ)
    (h0 : 0 < form519 x)
    (h1 : form116 x < 0)
    (h2 : form1340 x ≤ 0)
    (h3 : 0 ≤ form1356 x)
    : False := by
  unfold form519 form116 form1340 form1356 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 82 would falsify these necessary sign disjuncts. -/
theorem conflict82 (x : Fin 35 → ℝ)
    (h0 : form470 x < 0)
    (h1 : 0 < form465 x)
    (h2 : form247 x < 0)
    (h3 : form1098 x ≤ 0)
    : False := by
  unfold form470 form465 form247 form1098 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 83 would falsify these necessary sign disjuncts. -/
theorem conflict83 (x : Fin 35 → ℝ)
    (h0 : form470 x < 0)
    (h1 : 0 < form465 x)
    (h2 : 0 < form133 x)
    (h3 : form1276 x ≤ 0)
    : False := by
  unfold form470 form465 form133 form1276 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 84 would falsify these necessary sign disjuncts. -/
theorem conflict84 (x : Fin 35 → ℝ)
    (h0 : form470 x < 0)
    (h1 : 0 < form465 x)
    (h2 : 0 ≤ form1401 x)
    (h3 : form1425 x ≤ 0)
    : False := by
  unfold form470 form465 form1401 form1425 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 85 would falsify these necessary sign disjuncts. -/
theorem conflict85 (x : Fin 35 → ℝ)
    (h0 : 0 < form465 x)
    (h1 : 0 < form133 x)
    (h2 : 0 ≤ form1578 x)
    (h3 : form1618 x ≤ 0)
    : False := by
  unfold form465 form133 form1578 form1618 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 86 would falsify these necessary sign disjuncts. -/
theorem conflict86 (x : Fin 35 → ℝ)
    (h0 : 0 < form429 x)
    (h1 : 0 ≤ form1378 x)
    (h2 : form1551 x ≤ 0)
    (h3 : 0 ≤ form1704 x)
    : False := by
  unfold form429 form1378 form1551 form1704 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 87 would falsify these necessary sign disjuncts. -/
theorem conflict87 (x : Fin 35 → ℝ)
    (h0 : form404 x < 0)
    (h1 : 0 ≤ form1240 x)
    (h2 : form1378 x ≤ 0)
    (h3 : 0 ≤ form1551 x)
    : False := by
  unfold form404 form1240 form1378 form1551 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 88 would falsify these necessary sign disjuncts. -/
theorem conflict88 (x : Fin 35 → ℝ)
    (h0 : 0 < form246 x)
    (h1 : 0 ≤ form1066 x)
    (h2 : 0 ≤ form1480 x)
    (h3 : form1551 x ≤ 0)
    : False := by
  unfold form246 form1066 form1480 form1551 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 89 would falsify these necessary sign disjuncts. -/
theorem conflict89 (x : Fin 35 → ℝ)
    (h0 : 0 < form241 x)
    (h1 : form1196 x ≤ 0)
    (h2 : 0 ≤ form1401 x)
    (h3 : form1612 x ≤ 0)
    : False := by
  unfold form241 form1196 form1401 form1612 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 90 would falsify these necessary sign disjuncts. -/
theorem conflict90 (x : Fin 35 → ℝ)
    (h0 : 0 < form111 x)
    (h1 : form1068 x ≤ 0)
    (h2 : 0 ≤ form1330 x)
    (h3 : form1652 x ≤ 0)
    : False := by
  unfold form111 form1068 form1330 form1652 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 91 would falsify these necessary sign disjuncts. -/
theorem conflict91 (x : Fin 35 → ℝ)
    (h0 : 0 < form62 x)
    (h1 : 0 < form60 x)
    (h2 : form1044 x ≤ 0)
    (h3 : 0 ≤ form1116 x)
    : False := by
  unfold form62 form60 form1044 form1116 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 92 would falsify these necessary sign disjuncts. -/
theorem conflict92 (x : Fin 35 → ℝ)
    (h0 : 0 < form1707 x)
    (h1 : 0 < form766 x)
    (h2 : form765 x < 0)
    (h3 : 0 < form757 x)
    (h4 : form756 x < 0)
    : False := by
  unfold form1707 form766 form765 form757 form756 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 93 would falsify these necessary sign disjuncts. -/
theorem conflict93 (x : Fin 35 → ℝ)
    (h0 : form1480 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form519 x)
    (h3 : form116 x < 0)
    (h4 : 0 ≤ form1527 x)
    : False := by
  unfold form1480 form719 form519 form116 form1527 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 94 would falsify these necessary sign disjuncts. -/
theorem conflict94 (x : Fin 35 → ℝ)
    (h0 : 0 < form1427 x)
    (h1 : 0 < form766 x)
    (h2 : 0 < form757 x)
    (h3 : form756 x < 0)
    (h4 : form736 x < 0)
    : False := by
  unfold form1427 form766 form757 form756 form736 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 95 would falsify these necessary sign disjuncts. -/
theorem conflict95 (x : Fin 35 → ℝ)
    (h0 : 0 < form1307 x)
    (h1 : 0 < form757 x)
    (h2 : form756 x < 0)
    (h3 : form740 x < 0)
    (h4 : form736 x < 0)
    : False := by
  unfold form1307 form757 form756 form740 form736 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 96 would falsify these necessary sign disjuncts. -/
theorem conflict96 (x : Fin 35 → ℝ)
    (h0 : form1124 x < 0)
    (h1 : form404 x < 0)
    (h2 : form116 x < 0)
    (h3 : 0 ≤ form1092 x)
    (h4 : 0 ≤ form1551 x)
    : False := by
  unfold form1124 form404 form116 form1092 form1551 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 97 would falsify these necessary sign disjuncts. -/
theorem conflict97 (x : Fin 35 → ℝ)
    (h0 : 0 < form1096 x)
    (h1 : form404 x < 0)
    (h2 : 0 < form213 x)
    (h3 : form1378 x ≤ 0)
    (h4 : 0 ≤ form1551 x)
    : False := by
  unfold form1096 form404 form213 form1378 form1551 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 98 would falsify these necessary sign disjuncts. -/
theorem conflict98 (x : Fin 35 → ℝ)
    (h0 : 0 < form1096 x)
    (h1 : form404 x < 0)
    (h2 : 0 < form179 x)
    (h3 : form1066 x ≤ 0)
    (h4 : 0 ≤ form1551 x)
    : False := by
  unfold form1096 form404 form179 form1066 form1551 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 99 would falsify these necessary sign disjuncts. -/
theorem conflict99 (x : Fin 35 → ℝ)
    (h0 : form1066 x < 0)
    (h1 : 0 < form179 x)
    (h2 : 0 < form175 x)
    (h3 : form80 x < 0)
    (h4 : 0 ≤ form1092 x)
    : False := by
  unfold form1066 form179 form175 form80 form1092 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

#print axioms conflict99
end E827Upper.Hard34327166976
