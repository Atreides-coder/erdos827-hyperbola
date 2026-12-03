module

public import Proof.HardForms34293612544
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace E827Upper.Hard34293612544
set_option maxHeartbeats 0
set_option maxRecDepth 20000

/-- Falsifying clause 0 would falsify these necessary sign disjuncts. -/
theorem conflict0 (x : Fin 35 → ℝ)
    (h0 : 0 < form1772 x)
    (h1 : form1772 x < 0)
    : False := by
  unfold form1772 at *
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
    (h0 : 0 < form1756 x)
    (h1 : form1756 x < 0)
    : False := by
  unfold form1756 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 3 would falsify these necessary sign disjuncts. -/
theorem conflict3 (x : Fin 35 → ℝ)
    (h0 : 0 < form1748 x)
    (h1 : form1748 x < 0)
    : False := by
  unfold form1748 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 4 would falsify these necessary sign disjuncts. -/
theorem conflict4 (x : Fin 35 → ℝ)
    (h0 : 0 < form1738 x)
    (h1 : form1738 x < 0)
    : False := by
  unfold form1738 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 5 would falsify these necessary sign disjuncts. -/
theorem conflict5 (x : Fin 35 → ℝ)
    (h0 : 0 < form1732 x)
    (h1 : form1732 x < 0)
    : False := by
  unfold form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 6 would falsify these necessary sign disjuncts. -/
theorem conflict6 (x : Fin 35 → ℝ)
    (h0 : 0 < form1730 x)
    (h1 : form1730 x < 0)
    : False := by
  unfold form1730 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 7 would falsify these necessary sign disjuncts. -/
theorem conflict7 (x : Fin 35 → ℝ)
    (h0 : 0 < form1716 x)
    (h1 : form1716 x < 0)
    : False := by
  unfold form1716 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 8 would falsify these necessary sign disjuncts. -/
theorem conflict8 (x : Fin 35 → ℝ)
    (h0 : 0 < form1686 x)
    (h1 : form1686 x < 0)
    : False := by
  unfold form1686 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 9 would falsify these necessary sign disjuncts. -/
theorem conflict9 (x : Fin 35 → ℝ)
    (h0 : 0 < form1685 x)
    (h1 : form1685 x < 0)
    : False := by
  unfold form1685 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 10 would falsify these necessary sign disjuncts. -/
theorem conflict10 (x : Fin 35 → ℝ)
    (h0 : 0 < form1640 x)
    (h1 : form1640 x < 0)
    : False := by
  unfold form1640 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 11 would falsify these necessary sign disjuncts. -/
theorem conflict11 (x : Fin 35 → ℝ)
    (h0 : 0 < form1612 x)
    (h1 : form1612 x < 0)
    : False := by
  unfold form1612 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 12 would falsify these necessary sign disjuncts. -/
theorem conflict12 (x : Fin 35 → ℝ)
    (h0 : 0 < form1554 x)
    (h1 : form1554 x < 0)
    : False := by
  unfold form1554 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 13 would falsify these necessary sign disjuncts. -/
theorem conflict13 (x : Fin 35 → ℝ)
    (h0 : 0 < form1424 x)
    (h1 : form1424 x < 0)
    : False := by
  unfold form1424 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 14 would falsify these necessary sign disjuncts. -/
theorem conflict14 (x : Fin 35 → ℝ)
    (h0 : 0 < form1400 x)
    (h1 : form1400 x < 0)
    : False := by
  unfold form1400 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 15 would falsify these necessary sign disjuncts. -/
theorem conflict15 (x : Fin 35 → ℝ)
    (h0 : 0 < form1356 x)
    (h1 : form1356 x < 0)
    : False := by
  unfold form1356 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 16 would falsify these necessary sign disjuncts. -/
theorem conflict16 (x : Fin 35 → ℝ)
    (h0 : 0 < form1321 x)
    (h1 : form1321 x < 0)
    : False := by
  unfold form1321 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 17 would falsify these necessary sign disjuncts. -/
theorem conflict17 (x : Fin 35 → ℝ)
    (h0 : 0 < form1298 x)
    (h1 : form1298 x < 0)
    : False := by
  unfold form1298 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 18 would falsify these necessary sign disjuncts. -/
theorem conflict18 (x : Fin 35 → ℝ)
    (h0 : 0 < form1292 x)
    (h1 : form1292 x < 0)
    : False := by
  unfold form1292 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 19 would falsify these necessary sign disjuncts. -/
theorem conflict19 (x : Fin 35 → ℝ)
    (h0 : 0 < form1290 x)
    (h1 : form1290 x < 0)
    : False := by
  unfold form1290 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 20 would falsify these necessary sign disjuncts. -/
theorem conflict20 (x : Fin 35 → ℝ)
    (h0 : 0 < form1260 x)
    (h1 : form1260 x < 0)
    : False := by
  unfold form1260 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 21 would falsify these necessary sign disjuncts. -/
theorem conflict21 (x : Fin 35 → ℝ)
    (h0 : 0 < form1780 x)
    (h1 : 0 ≤ form1260 x)
    (h2 : form1596 x ≤ 0)
    : False := by
  unfold form1780 form1260 form1596 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 22 would falsify these necessary sign disjuncts. -/
theorem conflict22 (x : Fin 35 → ℝ)
    (h0 : form1761 x < 0)
    (h1 : 0 < form181 x)
    (h2 : 0 ≤ form1714 x)
    : False := by
  unfold form1761 form181 form1714 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 23 would falsify these necessary sign disjuncts. -/
theorem conflict23 (x : Fin 35 → ℝ)
    (h0 : form1738 x < 0)
    (h1 : 0 < form1685 x)
    (h2 : 0 ≤ form1784 x)
    : False := by
  unfold form1738 form1685 form1784 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 24 would falsify these necessary sign disjuncts. -/
theorem conflict24 (x : Fin 35 → ℝ)
    (h0 : form1730 x < 0)
    (h1 : 0 < form252 x)
    (h2 : 0 ≤ form1226 x)
    : False := by
  unfold form1730 form252 form1226 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 25 would falsify these necessary sign disjuncts. -/
theorem conflict25 (x : Fin 35 → ℝ)
    (h0 : form1706 x < 0)
    (h1 : 0 ≤ form1400 x)
    (h2 : form1585 x ≤ 0)
    : False := by
  unfold form1706 form1400 form1585 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 26 would falsify these necessary sign disjuncts. -/
theorem conflict26 (x : Fin 35 → ℝ)
    (h0 : form1687 x < 0)
    (h1 : form881 x < 0)
    (h2 : 0 ≤ form1463 x)
    : False := by
  unfold form1687 form881 form1463 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 27 would falsify these necessary sign disjuncts. -/
theorem conflict27 (x : Fin 35 → ℝ)
    (h0 : form1687 x < 0)
    (h1 : form822 x < 0)
    (h2 : 0 ≤ form1487 x)
    : False := by
  unfold form1687 form822 form1487 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 28 would falsify these necessary sign disjuncts. -/
theorem conflict28 (x : Fin 35 → ℝ)
    (h0 : form1687 x < 0)
    (h1 : form822 x ≤ 0)
    (h2 : 0 ≤ form1487 x)
    : False := by
  unfold form1687 form822 form1487 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 29 would falsify these necessary sign disjuncts. -/
theorem conflict29 (x : Fin 35 → ℝ)
    (h0 : form1687 x < 0)
    (h1 : form881 x ≤ 0)
    (h2 : 0 ≤ form1463 x)
    : False := by
  unfold form1687 form881 form1463 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 30 would falsify these necessary sign disjuncts. -/
theorem conflict30 (x : Fin 35 → ℝ)
    (h0 : 0 < form1686 x)
    (h1 : form1540 x ≤ 0)
    (h2 : 0 ≤ form1596 x)
    : False := by
  unfold form1686 form1540 form1596 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 31 would falsify these necessary sign disjuncts. -/
theorem conflict31 (x : Fin 35 → ℝ)
    (h0 : form1686 x < 0)
    (h1 : 0 < form1556 x)
    (h2 : form1652 x ≤ 0)
    : False := by
  unfold form1686 form1556 form1652 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 32 would falsify these necessary sign disjuncts. -/
theorem conflict32 (x : Fin 35 → ℝ)
    (h0 : form1686 x < 0)
    (h1 : 0 ≤ form1540 x)
    (h2 : form1596 x ≤ 0)
    : False := by
  unfold form1686 form1540 form1596 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 33 would falsify these necessary sign disjuncts. -/
theorem conflict33 (x : Fin 35 → ℝ)
    (h0 : 0 < form1685 x)
    (h1 : form1292 x ≤ 0)
    (h2 : 0 ≤ form1436 x)
    : False := by
  unfold form1685 form1292 form1436 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 34 would falsify these necessary sign disjuncts. -/
theorem conflict34 (x : Fin 35 → ℝ)
    (h0 : 0 < form1596 x)
    (h1 : form1540 x ≤ 0)
    (h2 : 0 ≤ form1686 x)
    : False := by
  unfold form1596 form1540 form1686 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 35 would falsify these necessary sign disjuncts. -/
theorem conflict35 (x : Fin 35 → ℝ)
    (h0 : form1554 x < 0)
    (h1 : 0 < form133 x)
    (h2 : 0 ≤ form1250 x)
    : False := by
  unfold form1554 form133 form1250 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 36 would falsify these necessary sign disjuncts. -/
theorem conflict36 (x : Fin 35 → ℝ)
    (h0 : 0 < form1540 x)
    (h1 : form78 x < 0)
    (h2 : form1556 x ≤ 0)
    : False := by
  unfold form1540 form78 form1556 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 37 would falsify these necessary sign disjuncts. -/
theorem conflict37 (x : Fin 35 → ℝ)
    (h0 : form1538 x < 0)
    (h1 : 0 < form317 x)
    (h2 : 0 ≤ form1714 x)
    : False := by
  unfold form1538 form317 form1714 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 38 would falsify these necessary sign disjuncts. -/
theorem conflict38 (x : Fin 35 → ℝ)
    (h0 : form1487 x < 0)
    (h1 : 0 < form1298 x)
    (h2 : 0 ≤ form1400 x)
    : False := by
  unfold form1487 form1298 form1400 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 39 would falsify these necessary sign disjuncts. -/
theorem conflict39 (x : Fin 35 → ℝ)
    (h0 : form1487 x < 0)
    (h1 : 0 < form370 x)
    (h2 : 0 ≤ form1463 x)
    : False := by
  unfold form1487 form370 form1463 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 40 would falsify these necessary sign disjuncts. -/
theorem conflict40 (x : Fin 35 → ℝ)
    (h0 : form1487 x < 0)
    (h1 : 0 ≤ form1298 x)
    (h2 : 0 ≤ form1400 x)
    : False := by
  unfold form1487 form1298 form1400 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 41 would falsify these necessary sign disjuncts. -/
theorem conflict41 (x : Fin 35 → ℝ)
    (h0 : form1487 x < 0)
    (h1 : 0 ≤ form1562 x)
    (h2 : 0 ≤ form1640 x)
    : False := by
  unfold form1487 form1562 form1640 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 42 would falsify these necessary sign disjuncts. -/
theorem conflict42 (x : Fin 35 → ℝ)
    (h0 : 0 < form1436 x)
    (h1 : form1292 x ≤ 0)
    (h2 : 0 ≤ form1685 x)
    : False := by
  unfold form1436 form1292 form1685 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 43 would falsify these necessary sign disjuncts. -/
theorem conflict43 (x : Fin 35 → ℝ)
    (h0 : form1356 x < 0)
    (h1 : 0 ≤ form1276 x)
    (h2 : form1685 x ≤ 0)
    : False := by
  unfold form1356 form1276 form1685 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 44 would falsify these necessary sign disjuncts. -/
theorem conflict44 (x : Fin 35 → ℝ)
    (h0 : 0 < form1321 x)
    (h1 : 0 < form465 x)
    (h2 : form1345 x ≤ 0)
    : False := by
  unfold form1321 form465 form1345 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 45 would falsify these necessary sign disjuncts. -/
theorem conflict45 (x : Fin 35 → ℝ)
    (h0 : form1298 x < 0)
    (h1 : form1400 x ≤ 0)
    (h2 : 0 ≤ form1487 x)
    : False := by
  unfold form1298 form1400 form1487 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 46 would falsify these necessary sign disjuncts. -/
theorem conflict46 (x : Fin 35 → ℝ)
    (h0 : 0 < form1290 x)
    (h1 : 0 < form40 x)
    (h2 : form1364 x ≤ 0)
    : False := by
  unfold form1290 form40 form1364 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 47 would falsify these necessary sign disjuncts. -/
theorem conflict47 (x : Fin 35 → ℝ)
    (h0 : form1290 x < 0)
    (h1 : 0 < form127 x)
    (h2 : 0 ≤ form1554 x)
    : False := by
  unfold form1290 form127 form1554 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 48 would falsify these necessary sign disjuncts. -/
theorem conflict48 (x : Fin 35 → ℝ)
    (h0 : 0 < form1260 x)
    (h1 : form1540 x ≤ 0)
    (h2 : 0 ≤ form1732 x)
    : False := by
  unfold form1260 form1540 form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 49 would falsify these necessary sign disjuncts. -/
theorem conflict49 (x : Fin 35 → ℝ)
    (h0 : form1260 x < 0)
    (h1 : 0 ≤ form1540 x)
    (h2 : form1732 x ≤ 0)
    : False := by
  unfold form1260 form1540 form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 50 would falsify these necessary sign disjuncts. -/
theorem conflict50 (x : Fin 35 → ℝ)
    (h0 : form1250 x < 0)
    (h1 : 0 < form465 x)
    (h2 : 0 ≤ form1226 x)
    : False := by
  unfold form1250 form465 form1226 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 51 would falsify these necessary sign disjuncts. -/
theorem conflict51 (x : Fin 35 → ℝ)
    (h0 : 0 < form471 x)
    (h1 : form1226 x ≤ 0)
    (h2 : 0 ≤ form1514 x)
    : False := by
  unfold form471 form1226 form1514 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 52 would falsify these necessary sign disjuncts. -/
theorem conflict52 (x : Fin 35 → ℝ)
    (h0 : 0 < form471 x)
    (h1 : 0 ≤ form1266 x)
    (h2 : form1530 x ≤ 0)
    : False := by
  unfold form471 form1266 form1530 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 53 would falsify these necessary sign disjuncts. -/
theorem conflict53 (x : Fin 35 → ℝ)
    (h0 : 0 < form471 x)
    (h1 : form1321 x ≤ 0)
    (h2 : 0 ≤ form1585 x)
    : False := by
  unfold form471 form1321 form1585 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 54 would falsify these necessary sign disjuncts. -/
theorem conflict54 (x : Fin 35 → ℝ)
    (h0 : 0 < form465 x)
    (h1 : 0 ≤ form1226 x)
    (h2 : form1250 x ≤ 0)
    : False := by
  unfold form465 form1226 form1250 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 55 would falsify these necessary sign disjuncts. -/
theorem conflict55 (x : Fin 35 → ℝ)
    (h0 : 0 < form465 x)
    (h1 : 0 ≤ form1321 x)
    (h2 : form1345 x ≤ 0)
    : False := by
  unfold form465 form1321 form1345 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 56 would falsify these necessary sign disjuncts. -/
theorem conflict56 (x : Fin 35 → ℝ)
    (h0 : 0 < form429 x)
    (h1 : form1400 x ≤ 0)
    (h2 : 0 ≤ form1640 x)
    : False := by
  unfold form429 form1400 form1640 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 57 would falsify these necessary sign disjuncts. -/
theorem conflict57 (x : Fin 35 → ℝ)
    (h0 : 0 < form424 x)
    (h1 : form1424 x ≤ 0)
    (h2 : 0 ≤ form1640 x)
    : False := by
  unfold form424 form1424 form1640 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 58 would falsify these necessary sign disjuncts. -/
theorem conflict58 (x : Fin 35 → ℝ)
    (h0 : form404 x < 0)
    (h1 : 0 ≤ form1487 x)
    (h2 : form1684 x ≤ 0)
    : False := by
  unfold form404 form1487 form1684 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 59 would falsify these necessary sign disjuncts. -/
theorem conflict59 (x : Fin 35 → ℝ)
    (h0 : 0 < form375 x)
    (h1 : form1463 x ≤ 0)
    (h2 : 0 ≤ form1679 x)
    : False := by
  unfold form375 form1463 form1679 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 60 would falsify these necessary sign disjuncts. -/
theorem conflict60 (x : Fin 35 → ℝ)
    (h0 : 0 < form338 x)
    (h1 : form1540 x ≤ 0)
    (h2 : 0 ≤ form1716 x)
    : False := by
  unfold form338 form1540 form1716 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 61 would falsify these necessary sign disjuncts. -/
theorem conflict61 (x : Fin 35 → ℝ)
    (h0 : 0 < form338 x)
    (h1 : form1596 x ≤ 0)
    (h2 : 0 ≤ form1748 x)
    : False := by
  unfold form338 form1596 form1748 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 62 would falsify these necessary sign disjuncts. -/
theorem conflict62 (x : Fin 35 → ℝ)
    (h0 : 0 < form252 x)
    (h1 : 0 ≤ form1226 x)
    (h2 : form1730 x ≤ 0)
    : False := by
  unfold form252 form1226 form1730 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 63 would falsify these necessary sign disjuncts. -/
theorem conflict63 (x : Fin 35 → ℝ)
    (h0 : 0 < form177 x)
    (h1 : 0 ≤ form1761 x)
    (h2 : form1772 x ≤ 0)
    : False := by
  unfold form177 form1761 form1772 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 64 would falsify these necessary sign disjuncts. -/
theorem conflict64 (x : Fin 35 → ℝ)
    (h0 : 0 < form176 x)
    (h1 : form1740 x ≤ 0)
    (h2 : 0 ≤ form1756 x)
    : False := by
  unfold form176 form1740 form1756 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 65 would falsify these necessary sign disjuncts. -/
theorem conflict65 (x : Fin 35 → ℝ)
    (h0 : 0 < form133 x)
    (h1 : 0 ≤ form1250 x)
    (h2 : form1554 x ≤ 0)
    : False := by
  unfold form133 form1250 form1554 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 66 would falsify these necessary sign disjuncts. -/
theorem conflict66 (x : Fin 35 → ℝ)
    (h0 : 0 < form130 x)
    (h1 : 0 ≤ form1250 x)
    (h2 : form1290 x ≤ 0)
    : False := by
  unfold form130 form1250 form1290 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 67 would falsify these necessary sign disjuncts. -/
theorem conflict67 (x : Fin 35 → ℝ)
    (h0 : 0 < form77 x)
    (h1 : 0 ≤ form1487 x)
    (h2 : form1516 x ≤ 0)
    : False := by
  unfold form77 form1487 form1516 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 68 would falsify these necessary sign disjuncts. -/
theorem conflict68 (x : Fin 35 → ℝ)
    (h0 : 0 < form40 x)
    (h1 : 0 ≤ form1290 x)
    (h2 : form1364 x ≤ 0)
    : False := by
  unfold form40 form1290 form1364 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 69 would falsify these necessary sign disjuncts. -/
theorem conflict69 (x : Fin 35 → ℝ)
    (h0 : 0 < form1780 x)
    (h1 : 0 < form1260 x)
    (h2 : form1540 x ≤ 0)
    (h3 : 0 ≤ form1686 x)
    : False := by
  unfold form1780 form1260 form1540 form1686 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 70 would falsify these necessary sign disjuncts. -/
theorem conflict70 (x : Fin 35 → ℝ)
    (h0 : 0 < form1780 x)
    (h1 : 0 ≤ form1260 x)
    (h2 : form1540 x ≤ 0)
    (h3 : 0 ≤ form1686 x)
    : False := by
  unfold form1780 form1260 form1540 form1686 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 71 would falsify these necessary sign disjuncts. -/
theorem conflict71 (x : Fin 35 → ℝ)
    (h0 : form1730 x < 0)
    (h1 : 0 < form471 x)
    (h2 : 0 < form252 x)
    (h3 : 0 ≤ form1514 x)
    : False := by
  unfold form1730 form471 form252 form1514 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 72 would falsify these necessary sign disjuncts. -/
theorem conflict72 (x : Fin 35 → ℝ)
    (h0 : form1687 x < 0)
    (h1 : form822 x < 0)
    (h2 : 0 ≤ form1298 x)
    (h3 : 0 ≤ form1400 x)
    : False := by
  unfold form1687 form822 form1298 form1400 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 73 would falsify these necessary sign disjuncts. -/
theorem conflict73 (x : Fin 35 → ℝ)
    (h0 : form1687 x < 0)
    (h1 : form822 x ≤ 0)
    (h2 : 0 ≤ form1298 x)
    (h3 : 0 ≤ form1400 x)
    : False := by
  unfold form1687 form822 form1298 form1400 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 74 would falsify these necessary sign disjuncts. -/
theorem conflict74 (x : Fin 35 → ℝ)
    (h0 : form1686 x < 0)
    (h1 : form1260 x ≤ 0)
    (h2 : 0 ≤ form1540 x)
    (h3 : form1780 x ≤ 0)
    : False := by
  unfold form1686 form1260 form1540 form1780 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 75 would falsify these necessary sign disjuncts. -/
theorem conflict75 (x : Fin 35 → ℝ)
    (h0 : 0 < form1684 x)
    (h1 : 0 < form429 x)
    (h2 : 0 ≤ form1440 x)
    (h3 : form1562 x ≤ 0)
    : False := by
  unfold form1684 form429 form1440 form1562 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 76 would falsify these necessary sign disjuncts. -/
theorem conflict76 (x : Fin 35 → ℝ)
    (h0 : form1661 x < 0)
    (h1 : 0 < form252 x)
    (h2 : 0 < form181 x)
    (h3 : 0 < form179 x)
    : False := by
  unfold form1661 form252 form181 form179 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 77 would falsify these necessary sign disjuncts. -/
theorem conflict77 (x : Fin 35 → ℝ)
    (h0 : 0 < form1640 x)
    (h1 : form1400 x < 0)
    (h2 : 0 < form627 x)
    (h3 : 0 < form471 x)
    : False := by
  unfold form1640 form1400 form627 form471 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 78 would falsify these necessary sign disjuncts. -/
theorem conflict78 (x : Fin 35 → ℝ)
    (h0 : 0 < form1640 x)
    (h1 : 0 < form627 x)
    (h2 : 0 < form471 x)
    (h3 : form1400 x ≤ 0)
    : False := by
  unfold form1640 form627 form471 form1400 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 79 would falsify these necessary sign disjuncts. -/
theorem conflict79 (x : Fin 35 → ℝ)
    (h0 : 0 < form1604 x)
    (h1 : 0 < form519 x)
    (h2 : 0 < form176 x)
    (h3 : form1588 x ≤ 0)
    : False := by
  unfold form1604 form519 form176 form1588 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 80 would falsify these necessary sign disjuncts. -/
theorem conflict80 (x : Fin 35 → ℝ)
    (h0 : 0 < form1587 x)
    (h1 : form766 x < 0)
    (h2 : 0 < form757 x)
    (h3 : form735 x < 0)
    : False := by
  unfold form1587 form766 form757 form735 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 81 would falsify these necessary sign disjuncts. -/
theorem conflict81 (x : Fin 35 → ℝ)
    (h0 : 0 < form1548 x)
    (h1 : 0 < form522 x)
    (h2 : 0 < form179 x)
    (h3 : form1532 x ≤ 0)
    : False := by
  unfold form1548 form522 form179 form1532 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 82 would falsify these necessary sign disjuncts. -/
theorem conflict82 (x : Fin 35 → ℝ)
    (h0 : 0 < form1532 x)
    (h1 : 0 < form519 x)
    (h2 : 0 < form176 x)
    (h3 : form1516 x ≤ 0)
    : False := by
  unfold form1532 form519 form176 form1516 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 83 would falsify these necessary sign disjuncts. -/
theorem conflict83 (x : Fin 35 → ℝ)
    (h0 : form1400 x < 0)
    (h1 : 0 < form627 x)
    (h2 : 0 < form471 x)
    (h3 : 0 ≤ form1640 x)
    : False := by
  unfold form1400 form627 form471 form1640 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 84 would falsify these necessary sign disjuncts. -/
theorem conflict84 (x : Fin 35 → ℝ)
    (h0 : 0 < form1321 x)
    (h1 : 0 < form252 x)
    (h2 : 0 < form181 x)
    (h3 : form1724 x ≤ 0)
    : False := by
  unfold form1321 form252 form181 form1724 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 85 would falsify these necessary sign disjuncts. -/
theorem conflict85 (x : Fin 35 → ℝ)
    (h0 : 0 < form1260 x)
    (h1 : form1540 x ≤ 0)
    (h2 : 0 ≤ form1686 x)
    (h3 : 0 ≤ form1780 x)
    : False := by
  unfold form1260 form1540 form1686 form1780 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 86 would falsify these necessary sign disjuncts. -/
theorem conflict86 (x : Fin 35 → ℝ)
    (h0 : 0 < form941 x)
    (h1 : 0 < form909 x)
    (h2 : form766 x < 0)
    (h3 : form739 x < 0)
    : False := by
  unfold form941 form909 form766 form739 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 87 would falsify these necessary sign disjuncts. -/
theorem conflict87 (x : Fin 35 → ℝ)
    (h0 : 0 < form909 x)
    (h1 : form766 x < 0)
    (h2 : form739 x < 0)
    (h3 : 0 ≤ form941 x)
    : False := by
  unfold form909 form766 form739 form941 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 88 would falsify these necessary sign disjuncts. -/
theorem conflict88 (x : Fin 35 → ℝ)
    (h0 : 0 < form627 x)
    (h1 : 0 < form471 x)
    (h2 : 0 ≤ form1298 x)
    (h3 : form1562 x ≤ 0)
    : False := by
  unfold form627 form471 form1298 form1562 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 89 would falsify these necessary sign disjuncts. -/
theorem conflict89 (x : Fin 35 → ℝ)
    (h0 : 0 < form627 x)
    (h1 : 0 < form471 x)
    (h2 : form1400 x ≤ 0)
    (h3 : 0 ≤ form1640 x)
    : False := by
  unfold form627 form471 form1400 form1640 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 90 would falsify these necessary sign disjuncts. -/
theorem conflict90 (x : Fin 35 → ℝ)
    (h0 : 0 < form524 x)
    (h1 : form80 x < 0)
    (h2 : form1260 x ≤ 0)
    (h3 : 0 ≤ form1356 x)
    : False := by
  unfold form524 form80 form1260 form1356 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 91 would falsify these necessary sign disjuncts. -/
theorem conflict91 (x : Fin 35 → ℝ)
    (h0 : 0 < form522 x)
    (h1 : 0 < form465 x)
    (h2 : 0 ≤ form1400 x)
    (h3 : form1424 x ≤ 0)
    : False := by
  unfold form522 form465 form1400 form1424 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 92 would falsify these necessary sign disjuncts. -/
theorem conflict92 (x : Fin 35 → ℝ)
    (h0 : 0 < form522 x)
    (h1 : form78 x < 0)
    (h2 : 0 ≤ form1748 x)
    (h3 : form1780 x ≤ 0)
    : False := by
  unfold form522 form78 form1748 form1780 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 93 would falsify these necessary sign disjuncts. -/
theorem conflict93 (x : Fin 35 → ℝ)
    (h0 : 0 < form471 x)
    (h1 : 0 < form465 x)
    (h2 : form1250 x ≤ 0)
    (h3 : 0 ≤ form1514 x)
    : False := by
  unfold form471 form465 form1250 form1514 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 94 would falsify these necessary sign disjuncts. -/
theorem conflict94 (x : Fin 35 → ℝ)
    (h0 : 0 < form471 x)
    (h1 : 0 < form465 x)
    (h2 : form1345 x ≤ 0)
    (h3 : 0 ≤ form1585 x)
    : False := by
  unfold form471 form465 form1345 form1585 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 95 would falsify these necessary sign disjuncts. -/
theorem conflict95 (x : Fin 35 → ℝ)
    (h0 : 0 < form471 x)
    (h1 : 0 < form252 x)
    (h2 : 0 ≤ form1514 x)
    (h3 : form1730 x ≤ 0)
    : False := by
  unfold form471 form252 form1514 form1730 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 96 would falsify these necessary sign disjuncts. -/
theorem conflict96 (x : Fin 35 → ℝ)
    (h0 : 0 < form471 x)
    (h1 : 0 ≤ form1266 x)
    (h2 : form1424 x ≤ 0)
    (h3 : 0 ≤ form1585 x)
    : False := by
  unfold form471 form1266 form1424 form1585 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 97 would falsify these necessary sign disjuncts. -/
theorem conflict97 (x : Fin 35 → ℝ)
    (h0 : 0 < form465 x)
    (h1 : 0 < form133 x)
    (h2 : 0 ≤ form1226 x)
    (h3 : form1554 x ≤ 0)
    : False := by
  unfold form465 form133 form1226 form1554 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 98 would falsify these necessary sign disjuncts. -/
theorem conflict98 (x : Fin 35 → ℝ)
    (h0 : 0 < form465 x)
    (h1 : 0 < form130 x)
    (h2 : 0 ≤ form1226 x)
    (h3 : form1290 x ≤ 0)
    : False := by
  unfold form465 form130 form1226 form1290 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 99 would falsify these necessary sign disjuncts. -/
theorem conflict99 (x : Fin 35 → ℝ)
    (h0 : 0 < form429 x)
    (h1 : 0 ≤ form1298 x)
    (h2 : form1487 x ≤ 0)
    (h3 : 0 ≤ form1640 x)
    : False := by
  unfold form429 form1298 form1487 form1640 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

#print axioms conflict99
end E827Upper.Hard34293612544
