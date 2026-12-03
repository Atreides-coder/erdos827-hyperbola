module

public import Proof.HardForms
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace E827Upper.Hard34327199744
set_option maxHeartbeats 0
set_option maxRecDepth 20000

/-- Falsifying clause 0 would falsify these necessary sign disjuncts. -/
theorem conflict0 (x : Fin 35 → ℝ)
    (h0 : 0 < form1788 x)
    (h1 : form1788 x < 0)
    : False := by
  unfold form1788 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1 would falsify these necessary sign disjuncts. -/
theorem conflict1 (x : Fin 35 → ℝ)
    (h0 : 0 < form1733 x)
    (h1 : form1733 x < 0)
    : False := by
  unfold form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 2 would falsify these necessary sign disjuncts. -/
theorem conflict2 (x : Fin 35 → ℝ)
    (h0 : 0 < form1732 x)
    (h1 : form1732 x < 0)
    : False := by
  unfold form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 3 would falsify these necessary sign disjuncts. -/
theorem conflict3 (x : Fin 35 → ℝ)
    (h0 : 0 < form1704 x)
    (h1 : form1704 x < 0)
    : False := by
  unfold form1704 at *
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
    (h0 : 0 < form1504 x)
    (h1 : form1504 x < 0)
    : False := by
  unfold form1504 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 7 would falsify these necessary sign disjuncts. -/
theorem conflict7 (x : Fin 35 → ℝ)
    (h0 : 0 < form1486 x)
    (h1 : form1486 x < 0)
    : False := by
  unfold form1486 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 8 would falsify these necessary sign disjuncts. -/
theorem conflict8 (x : Fin 35 → ℝ)
    (h0 : 0 < form1452 x)
    (h1 : form1452 x < 0)
    : False := by
  unfold form1452 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 9 would falsify these necessary sign disjuncts. -/
theorem conflict9 (x : Fin 35 → ℝ)
    (h0 : 0 < form1425 x)
    (h1 : form1425 x < 0)
    : False := by
  unfold form1425 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 10 would falsify these necessary sign disjuncts. -/
theorem conflict10 (x : Fin 35 → ℝ)
    (h0 : 0 < form1401 x)
    (h1 : form1401 x < 0)
    : False := by
  unfold form1401 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 11 would falsify these necessary sign disjuncts. -/
theorem conflict11 (x : Fin 35 → ℝ)
    (h0 : 0 < form1378 x)
    (h1 : form1378 x < 0)
    : False := by
  unfold form1378 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 12 would falsify these necessary sign disjuncts. -/
theorem conflict12 (x : Fin 35 → ℝ)
    (h0 : 0 < form1370 x)
    (h1 : form1370 x < 0)
    : False := by
  unfold form1370 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 13 would falsify these necessary sign disjuncts. -/
theorem conflict13 (x : Fin 35 → ℝ)
    (h0 : 0 < form1356 x)
    (h1 : form1356 x < 0)
    : False := by
  unfold form1356 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 14 would falsify these necessary sign disjuncts. -/
theorem conflict14 (x : Fin 35 → ℝ)
    (h0 : 0 < form1340 x)
    (h1 : form1340 x < 0)
    : False := by
  unfold form1340 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 15 would falsify these necessary sign disjuncts. -/
theorem conflict15 (x : Fin 35 → ℝ)
    (h0 : 0 < form1207 x)
    (h1 : form1207 x < 0)
    : False := by
  unfold form1207 at *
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
    (h0 : 0 < form1108 x)
    (h1 : form1108 x < 0)
    : False := by
  unfold form1108 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 18 would falsify these necessary sign disjuncts. -/
theorem conflict18 (x : Fin 35 → ℝ)
    (h0 : 0 < form1068 x)
    (h1 : form1068 x < 0)
    : False := by
  unfold form1068 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 19 would falsify these necessary sign disjuncts. -/
theorem conflict19 (x : Fin 35 → ℝ)
    (h0 : 0 < form1066 x)
    (h1 : form1066 x < 0)
    : False := by
  unfold form1066 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 20 would falsify these necessary sign disjuncts. -/
theorem conflict20 (x : Fin 35 → ℝ)
    (h0 : 0 < form1044 x)
    (h1 : form1044 x < 0)
    : False := by
  unfold form1044 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 21 would falsify these necessary sign disjuncts. -/
theorem conflict21 (x : Fin 35 → ℝ)
    (h0 : 0 < form1816 x)
    (h1 : form995 x < 0)
    (h2 : form1191 x ≤ 0)
    : False := by
  unfold form1816 form995 form1191 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 22 would falsify these necessary sign disjuncts. -/
theorem conflict22 (x : Fin 35 → ℝ)
    (h0 : 0 < form1780 x)
    (h1 : form1734 x < 0)
    (h2 : form1191 x ≤ 0)
    : False := by
  unfold form1780 form1734 form1191 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 23 would falsify these necessary sign disjuncts. -/
theorem conflict23 (x : Fin 35 → ℝ)
    (h0 : form1734 x < 0)
    (h1 : 0 ≤ form1604 x)
    (h2 : form1660 x ≤ 0)
    : False := by
  unfold form1734 form1604 form1660 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 24 would falsify these necessary sign disjuncts. -/
theorem conflict24 (x : Fin 35 → ℝ)
    (h0 : 0 < form1733 x)
    (h1 : form1356 x ≤ 0)
    (h2 : 0 ≤ form1436 x)
    : False := by
  unfold form1733 form1356 form1436 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 25 would falsify these necessary sign disjuncts. -/
theorem conflict25 (x : Fin 35 → ℝ)
    (h0 : form1733 x < 0)
    (h1 : 0 ≤ form1356 x)
    (h2 : form1436 x ≤ 0)
    : False := by
  unfold form1733 form1356 form1436 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 26 would falsify these necessary sign disjuncts. -/
theorem conflict26 (x : Fin 35 → ℝ)
    (h0 : 0 < form1732 x)
    (h1 : form1378 x < 0)
    (h2 : 0 ≤ form1240 x)
    : False := by
  unfold form1732 form1378 form1240 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 27 would falsify these necessary sign disjuncts. -/
theorem conflict27 (x : Fin 35 → ℝ)
    (h0 : 0 < form1732 x)
    (h1 : 0 ≤ form1240 x)
    (h2 : form1378 x ≤ 0)
    : False := by
  unfold form1732 form1240 form1378 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 28 would falsify these necessary sign disjuncts. -/
theorem conflict28 (x : Fin 35 → ℝ)
    (h0 : 0 < form1708 x)
    (h1 : 0 ≤ form1425 x)
    (h2 : form1596 x ≤ 0)
    : False := by
  unfold form1708 form1425 form1596 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 29 would falsify these necessary sign disjuncts. -/
theorem conflict29 (x : Fin 35 → ℝ)
    (h0 : form1693 x < 0)
    (h1 : 0 < form229 x)
    (h2 : form1733 x ≤ 0)
    : False := by
  unfold form1693 form229 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 30 would falsify these necessary sign disjuncts. -/
theorem conflict30 (x : Fin 35 → ℝ)
    (h0 : form1685 x < 0)
    (h1 : 0 < form224 x)
    (h2 : form1076 x ≤ 0)
    : False := by
  unfold form1685 form224 form1076 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 31 would falsify these necessary sign disjuncts. -/
theorem conflict31 (x : Fin 35 → ℝ)
    (h0 : 0 < form1684 x)
    (h1 : 0 ≤ form1425 x)
    (h2 : form1580 x ≤ 0)
    : False := by
  unfold form1684 form1425 form1580 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 32 would falsify these necessary sign disjuncts. -/
theorem conflict32 (x : Fin 35 → ℝ)
    (h0 : 0 < form1652 x)
    (h1 : form1486 x ≤ 0)
    (h2 : form1578 x ≤ 0)
    : False := by
  unfold form1652 form1486 form1578 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 33 would falsify these necessary sign disjuncts. -/
theorem conflict33 (x : Fin 35 → ℝ)
    (h0 : form1626 x < 0)
    (h1 : 0 < form429 x)
    (h2 : 0 ≤ form1378 x)
    : False := by
  unfold form1626 form429 form1378 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 34 would falsify these necessary sign disjuncts. -/
theorem conflict34 (x : Fin 35 → ℝ)
    (h0 : form1596 x < 0)
    (h1 : 0 ≤ form1425 x)
    (h2 : 0 ≤ form1708 x)
    : False := by
  unfold form1596 form1425 form1708 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 35 would falsify these necessary sign disjuncts. -/
theorem conflict35 (x : Fin 35 → ℝ)
    (h0 : 0 < form1577 x)
    (h1 : 0 ≤ form843 x)
    (h2 : form1612 x ≤ 0)
    : False := by
  unfold form1577 form843 form1612 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 36 would falsify these necessary sign disjuncts. -/
theorem conflict36 (x : Fin 35 → ℝ)
    (h0 : 0 < form1577 x)
    (h1 : 0 ≤ form1201 x)
    (h2 : form1401 x ≤ 0)
    : False := by
  unfold form1577 form1201 form1401 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 37 would falsify these necessary sign disjuncts. -/
theorem conflict37 (x : Fin 35 → ℝ)
    (h0 : 0 < form1577 x)
    (h1 : 0 ≤ form1225 x)
    (h2 : form1425 x ≤ 0)
    : False := by
  unfold form1577 form1225 form1425 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 38 would falsify these necessary sign disjuncts. -/
theorem conflict38 (x : Fin 35 → ℝ)
    (h0 : form1551 x < 0)
    (h1 : 0 < form1480 x)
    (h2 : 0 ≤ form1378 x)
    : False := by
  unfold form1551 form1480 form1378 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 39 would falsify these necessary sign disjuncts. -/
theorem conflict39 (x : Fin 35 → ℝ)
    (h0 : form1504 x < 0)
    (h1 : 0 ≤ form1346 x)
    (h2 : 0 ≤ form1401 x)
    : False := by
  unfold form1504 form1346 form1401 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 40 would falsify these necessary sign disjuncts. -/
theorem conflict40 (x : Fin 35 → ℝ)
    (h0 : 0 < form1486 x)
    (h1 : form464 x < 0)
    (h2 : form1684 x ≤ 0)
    : False := by
  unfold form1486 form464 form1684 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 41 would falsify these necessary sign disjuncts. -/
theorem conflict41 (x : Fin 35 → ℝ)
    (h0 : 0 < form1480 x)
    (h1 : form404 x < 0)
    (h2 : 0 ≤ form1240 x)
    : False := by
  unfold form1480 form404 form1240 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 42 would falsify these necessary sign disjuncts. -/
theorem conflict42 (x : Fin 35 → ℝ)
    (h0 : 0 < form1480 x)
    (h1 : 0 ≤ form1378 x)
    (h2 : form1551 x ≤ 0)
    : False := by
  unfold form1480 form1378 form1551 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 43 would falsify these necessary sign disjuncts. -/
theorem conflict43 (x : Fin 35 → ℝ)
    (h0 : form1449 x < 0)
    (h1 : 0 < form41 x)
    (h2 : 0 ≤ form1354 x)
    : False := by
  unfold form1449 form41 form1354 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 44 would falsify these necessary sign disjuncts. -/
theorem conflict44 (x : Fin 35 → ℝ)
    (h0 : 0 < form1436 x)
    (h1 : form1356 x ≤ 0)
    (h2 : 0 ≤ form1733 x)
    : False := by
  unfold form1436 form1356 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 45 would falsify these necessary sign disjuncts. -/
theorem conflict45 (x : Fin 35 → ℝ)
    (h0 : form1436 x < 0)
    (h1 : 0 ≤ form1356 x)
    (h2 : form1733 x ≤ 0)
    : False := by
  unfold form1436 form1356 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 46 would falsify these necessary sign disjuncts. -/
theorem conflict46 (x : Fin 35 → ℝ)
    (h0 : 0 < form1403 x)
    (h1 : 0 < form757 x)
    (h2 : form750 x < 0)
    : False := by
  unfold form1403 form757 form750 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 47 would falsify these necessary sign disjuncts. -/
theorem conflict47 (x : Fin 35 → ℝ)
    (h0 : 0 < form1378 x)
    (h1 : form1240 x < 0)
    (h2 : form1732 x ≤ 0)
    : False := by
  unfold form1378 form1240 form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 48 would falsify these necessary sign disjuncts. -/
theorem conflict48 (x : Fin 35 → ℝ)
    (h0 : 0 < form1378 x)
    (h1 : form1240 x ≤ 0)
    (h2 : form1732 x ≤ 0)
    : False := by
  unfold form1378 form1240 form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 49 would falsify these necessary sign disjuncts. -/
theorem conflict49 (x : Fin 35 → ℝ)
    (h0 : 0 < form1378 x)
    (h1 : 0 ≤ form1480 x)
    (h2 : form1551 x ≤ 0)
    : False := by
  unfold form1378 form1480 form1551 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 50 would falsify these necessary sign disjuncts. -/
theorem conflict50 (x : Fin 35 → ℝ)
    (h0 : form1378 x < 0)
    (h1 : 0 < form1066 x)
    (h2 : 0 < form246 x)
    : False := by
  unfold form1378 form1066 form246 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 51 would falsify these necessary sign disjuncts. -/
theorem conflict51 (x : Fin 35 → ℝ)
    (h0 : form1378 x < 0)
    (h1 : 0 < form246 x)
    (h2 : 0 ≤ form1066 x)
    : False := by
  unfold form1378 form246 form1066 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 52 would falsify these necessary sign disjuncts. -/
theorem conflict52 (x : Fin 35 → ℝ)
    (h0 : form1378 x < 0)
    (h1 : form1480 x ≤ 0)
    (h2 : 0 ≤ form1551 x)
    : False := by
  unfold form1378 form1480 form1551 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 53 would falsify these necessary sign disjuncts. -/
theorem conflict53 (x : Fin 35 → ℝ)
    (h0 : 0 < form1356 x)
    (h1 : form78 x < 0)
    (h2 : form1372 x ≤ 0)
    : False := by
  unfold form1356 form78 form1372 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 54 would falsify these necessary sign disjuncts. -/
theorem conflict54 (x : Fin 35 → ℝ)
    (h0 : form1356 x < 0)
    (h1 : 0 ≤ form1436 x)
    (h2 : 0 ≤ form1733 x)
    : False := by
  unfold form1356 form1436 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 55 would falsify these necessary sign disjuncts. -/
theorem conflict55 (x : Fin 35 → ℝ)
    (h0 : form1346 x < 0)
    (h1 : form1401 x ≤ 0)
    (h2 : 0 ≤ form1504 x)
    : False := by
  unfold form1346 form1401 form1504 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 56 would falsify these necessary sign disjuncts. -/
theorem conflict56 (x : Fin 35 → ℝ)
    (h0 : 0 < form1344 x)
    (h1 : 0 < form976 x)
    (h2 : form1356 x ≤ 0)
    : False := by
  unfold form1344 form976 form1356 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 57 would falsify these necessary sign disjuncts. -/
theorem conflict57 (x : Fin 35 → ℝ)
    (h0 : 0 < form1330 x)
    (h1 : 0 < form129 x)
    (h2 : form1370 x ≤ 0)
    : False := by
  unfold form1330 form129 form1370 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 58 would falsify these necessary sign disjuncts. -/
theorem conflict58 (x : Fin 35 → ℝ)
    (h0 : form1330 x < 0)
    (h1 : 0 < form463 x)
    (h2 : 0 ≤ form1306 x)
    : False := by
  unfold form1330 form463 form1306 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 59 would falsify these necessary sign disjuncts. -/
theorem conflict59 (x : Fin 35 → ℝ)
    (h0 : 0 < form1329 x)
    (h1 : 0 ≤ form955 x)
    (h2 : form1612 x ≤ 0)
    : False := by
  unfold form1329 form955 form1612 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 60 would falsify these necessary sign disjuncts. -/
theorem conflict60 (x : Fin 35 → ℝ)
    (h0 : 0 < form1252 x)
    (h1 : form1068 x ≤ 0)
    (h2 : form1486 x ≤ 0)
    : False := by
  unfold form1252 form1068 form1486 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 61 would falsify these necessary sign disjuncts. -/
theorem conflict61 (x : Fin 35 → ℝ)
    (h0 : form1192 x < 0)
    (h1 : form1356 x ≤ 0)
    (h2 : 0 ≤ form1676 x)
    : False := by
  unfold form1192 form1356 form1676 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 62 would falsify these necessary sign disjuncts. -/
theorem conflict62 (x : Fin 35 → ℝ)
    (h0 : form1116 x < 0)
    (h1 : form62 x < 0)
    (h2 : 0 ≤ form1084 x)
    : False := by
  unfold form1116 form62 form1084 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 63 would falsify these necessary sign disjuncts. -/
theorem conflict63 (x : Fin 35 → ℝ)
    (h0 : form1108 x < 0)
    (h1 : 0 < form1101 x)
    (h2 : 0 < form237 x)
    : False := by
  unfold form1108 form1101 form237 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 64 would falsify these necessary sign disjuncts. -/
theorem conflict64 (x : Fin 35 → ℝ)
    (h0 : form1077 x < 0)
    (h1 : 0 < form1068 x)
    (h2 : 0 < form101 x)
    : False := by
  unfold form1077 form1068 form101 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 65 would falsify these necessary sign disjuncts. -/
theorem conflict65 (x : Fin 35 → ℝ)
    (h0 : 0 < form1066 x)
    (h1 : 0 < form246 x)
    (h2 : form1378 x ≤ 0)
    : False := by
  unfold form1066 form246 form1378 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 66 would falsify these necessary sign disjuncts. -/
theorem conflict66 (x : Fin 35 → ℝ)
    (h0 : 0 < form1047 x)
    (h1 : 0 ≤ form995 x)
    (h2 : form1340 x ≤ 0)
    : False := by
  unfold form1047 form995 form1340 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 67 would falsify these necessary sign disjuncts. -/
theorem conflict67 (x : Fin 35 → ℝ)
    (h0 : 0 < form1035 x)
    (h1 : 0 < form925 x)
    (h2 : form765 x < 0)
    : False := by
  unfold form1035 form925 form765 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 68 would falsify these necessary sign disjuncts. -/
theorem conflict68 (x : Fin 35 → ℝ)
    (h0 : 0 < form1035 x)
    (h1 : form765 x < 0)
    (h2 : 0 ≤ form925 x)
    : False := by
  unfold form1035 form765 form925 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 69 would falsify these necessary sign disjuncts. -/
theorem conflict69 (x : Fin 35 → ℝ)
    (h0 : form464 x < 0)
    (h1 : 0 ≤ form1330 x)
    (h2 : form1578 x ≤ 0)
    : False := by
  unfold form464 form1330 form1578 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 70 would falsify these necessary sign disjuncts. -/
theorem conflict70 (x : Fin 35 → ℝ)
    (h0 : form464 x < 0)
    (h1 : 0 ≤ form1425 x)
    (h2 : form1649 x ≤ 0)
    : False := by
  unfold form464 form1425 form1649 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 71 would falsify these necessary sign disjuncts. -/
theorem conflict71 (x : Fin 35 → ℝ)
    (h0 : 0 < form463 x)
    (h1 : 0 ≤ form1306 x)
    (h2 : form1330 x ≤ 0)
    : False := by
  unfold form463 form1306 form1330 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 72 would falsify these necessary sign disjuncts. -/
theorem conflict72 (x : Fin 35 → ℝ)
    (h0 : 0 < form463 x)
    (h1 : 0 ≤ form1401 x)
    (h2 : form1425 x ≤ 0)
    : False := by
  unfold form463 form1401 form1425 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 73 would falsify these necessary sign disjuncts. -/
theorem conflict73 (x : Fin 35 → ℝ)
    (h0 : 0 < form429 x)
    (h1 : form1216 x ≤ 0)
    (h2 : 0 ≤ form1240 x)
    : False := by
  unfold form429 form1216 form1240 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 74 would falsify these necessary sign disjuncts. -/
theorem conflict74 (x : Fin 35 → ℝ)
    (h0 : 0 < form429 x)
    (h1 : 0 ≤ form1378 x)
    (h2 : form1626 x ≤ 0)
    : False := by
  unfold form429 form1378 form1626 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 75 would falsify these necessary sign disjuncts. -/
theorem conflict75 (x : Fin 35 → ℝ)
    (h0 : 0 < form429 x)
    (h1 : form1480 x ≤ 0)
    (h2 : 0 ≤ form1704 x)
    : False := by
  unfold form429 form1480 form1704 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 76 would falsify these necessary sign disjuncts. -/
theorem conflict76 (x : Fin 35 → ℝ)
    (h0 : 0 < form408 x)
    (h1 : 0 ≤ form1356 x)
    (h2 : form1604 x ≤ 0)
    : False := by
  unfold form408 form1356 form1604 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 77 would falsify these necessary sign disjuncts. -/
theorem conflict77 (x : Fin 35 → ℝ)
    (h0 : form404 x < 0)
    (h1 : 0 ≤ form1551 x)
    (h2 : form1732 x ≤ 0)
    : False := by
  unfold form404 form1551 form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 78 would falsify these necessary sign disjuncts. -/
theorem conflict78 (x : Fin 35 → ℝ)
    (h0 : 0 < form357 x)
    (h1 : 0 ≤ form1340 x)
    (h2 : form1588 x ≤ 0)
    : False := by
  unfold form357 form1340 form1588 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 79 would falsify these necessary sign disjuncts. -/
theorem conflict79 (x : Fin 35 → ℝ)
    (h0 : 0 < form267 x)
    (h1 : 0 ≤ form1183 x)
    (h2 : form1207 x ≤ 0)
    : False := by
  unfold form267 form1183 form1207 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 80 would falsify these necessary sign disjuncts. -/
theorem conflict80 (x : Fin 35 → ℝ)
    (h0 : 0 < form246 x)
    (h1 : 0 ≤ form1066 x)
    (h2 : form1378 x ≤ 0)
    : False := by
  unfold form246 form1066 form1378 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 81 would falsify these necessary sign disjuncts. -/
theorem conflict81 (x : Fin 35 → ℝ)
    (h0 : 0 < form224 x)
    (h1 : form1364 x ≤ 0)
    (h2 : 0 ≤ form1401 x)
    : False := by
  unfold form224 form1364 form1401 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 82 would falsify these necessary sign disjuncts. -/
theorem conflict82 (x : Fin 35 → ℝ)
    (h0 : 0 < form175 x)
    (h1 : form1788 x ≤ 0)
    (h2 : 0 ≤ form1804 x)
    : False := by
  unfold form175 form1788 form1804 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 83 would falsify these necessary sign disjuncts. -/
theorem conflict83 (x : Fin 35 → ℝ)
    (h0 : 0 < form129 x)
    (h1 : form1100 x ≤ 0)
    (h2 : form1684 x ≤ 0)
    : False := by
  unfold form129 form1100 form1684 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 84 would falsify these necessary sign disjuncts. -/
theorem conflict84 (x : Fin 35 → ℝ)
    (h0 : 0 < form129 x)
    (h1 : 0 ≤ form1330 x)
    (h2 : form1370 x ≤ 0)
    : False := by
  unfold form129 form1330 form1370 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 85 would falsify these necessary sign disjuncts. -/
theorem conflict85 (x : Fin 35 → ℝ)
    (h0 : 0 < form111 x)
    (h1 : form1068 x ≤ 0)
    (h2 : form1684 x ≤ 0)
    : False := by
  unfold form111 form1068 form1684 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 86 would falsify these necessary sign disjuncts. -/
theorem conflict86 (x : Fin 35 → ℝ)
    (h0 : form79 x < 0)
    (h1 : form1378 x ≤ 0)
    (h2 : 0 ≤ form1452 x)
    : False := by
  unfold form79 form1378 form1452 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 87 would falsify these necessary sign disjuncts. -/
theorem conflict87 (x : Fin 35 → ℝ)
    (h0 : form78 x < 0)
    (h1 : form1239 x ≤ 0)
    (h2 : 0 ≤ form1436 x)
    : False := by
  unfold form78 form1239 form1436 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 88 would falsify these necessary sign disjuncts. -/
theorem conflict88 (x : Fin 35 → ℝ)
    (h0 : 0 < form73 x)
    (h1 : form1332 x ≤ 0)
    (h2 : 0 ≤ form1551 x)
    : False := by
  unfold form73 form1332 form1551 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 89 would falsify these necessary sign disjuncts. -/
theorem conflict89 (x : Fin 35 → ℝ)
    (h0 : form62 x < 0)
    (h1 : 0 ≤ form1084 x)
    (h2 : form1116 x ≤ 0)
    : False := by
  unfold form62 form1084 form1116 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 90 would falsify these necessary sign disjuncts. -/
theorem conflict90 (x : Fin 35 → ℝ)
    (h0 : 0 < form61 x)
    (h1 : form1044 x ≤ 0)
    (h2 : 0 ≤ form1116 x)
    : False := by
  unfold form61 form1044 form1116 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 91 would falsify these necessary sign disjuncts. -/
theorem conflict91 (x : Fin 35 → ℝ)
    (h0 : 0 < form60 x)
    (h1 : form1044 x ≤ 0)
    (h2 : 0 ≤ form1084 x)
    : False := by
  unfold form60 form1044 form1084 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 92 would falsify these necessary sign disjuncts. -/
theorem conflict92 (x : Fin 35 → ℝ)
    (h0 : 0 < form57 x)
    (h1 : form1580 x ≤ 0)
    (h2 : 0 ≤ form1596 x)
    : False := by
  unfold form57 form1580 form1596 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 93 would falsify these necessary sign disjuncts. -/
theorem conflict93 (x : Fin 35 → ℝ)
    (h0 : 0 < form41 x)
    (h1 : form1068 x ≤ 0)
    (h2 : 0 ≤ form1100 x)
    : False := by
  unfold form41 form1068 form1100 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 94 would falsify these necessary sign disjuncts. -/
theorem conflict94 (x : Fin 35 → ℝ)
    (h0 : 0 < form41 x)
    (h1 : form1076 x ≤ 0)
    (h2 : 0 ≤ form1108 x)
    : False := by
  unfold form41 form1076 form1108 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 95 would falsify these necessary sign disjuncts. -/
theorem conflict95 (x : Fin 35 → ℝ)
    (h0 : 0 < form41 x)
    (h1 : form1132 x ≤ 0)
    (h2 : 0 ≤ form1156 x)
    : False := by
  unfold form41 form1132 form1156 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 96 would falsify these necessary sign disjuncts. -/
theorem conflict96 (x : Fin 35 → ℝ)
    (h0 : 0 < form1788 x)
    (h1 : form132 x < 0)
    (h2 : 0 ≤ form1116 x)
    (h3 : form1330 x ≤ 0)
    : False := by
  unfold form1788 form132 form1116 form1330 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 97 would falsify these necessary sign disjuncts. -/
theorem conflict97 (x : Fin 35 → ℝ)
    (h0 : 0 < form1772 x)
    (h1 : form404 x < 0)
    (h2 : form115 x < 0)
    (h3 : 0 ≤ form1065 x)
    : False := by
  unfold form1772 form404 form115 form1065 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 98 would falsify these necessary sign disjuncts. -/
theorem conflict98 (x : Fin 35 → ℝ)
    (h0 : form1734 x < 0)
    (h1 : form1191 x ≤ 0)
    (h2 : form1340 x ≤ 0)
    (h3 : 0 ≤ form1604 x)
    : False := by
  unfold form1734 form1191 form1340 form1604 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 99 would falsify these necessary sign disjuncts. -/
theorem conflict99 (x : Fin 35 → ℝ)
    (h0 : 0 < form1733 x)
    (h1 : form78 x < 0)
    (h2 : form1372 x ≤ 0)
    (h3 : 0 ≤ form1436 x)
    : False := by
  unfold form1733 form78 form1372 form1436 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

#print axioms conflict99
end E827Upper.Hard34327199744
