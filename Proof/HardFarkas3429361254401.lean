module

public import Proof.HardForms34293612544
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace E827Upper.Hard34293612544
set_option maxHeartbeats 0
set_option maxRecDepth 20000

/-- Falsifying clause 100 would falsify these necessary sign disjuncts. -/
theorem conflict100 (x : Fin 35 → ℝ)
    (h0 : form404 x < 0)
    (h1 : 0 ≤ form1298 x)
    (h2 : 0 ≤ form1400 x)
    (h3 : form1684 x ≤ 0)
    : False := by
  unfold form404 form1298 form1400 form1684 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 101 would falsify these necessary sign disjuncts. -/
theorem conflict101 (x : Fin 35 → ℝ)
    (h0 : 0 < form252 x)
    (h1 : 0 < form181 x)
    (h2 : 0 < form179 x)
    (h3 : form1661 x ≤ 0)
    : False := by
  unfold form252 form181 form179 form1661 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 102 would falsify these necessary sign disjuncts. -/
theorem conflict102 (x : Fin 35 → ℝ)
    (h0 : 0 < form252 x)
    (h1 : 0 < form181 x)
    (h2 : 0 ≤ form1321 x)
    (h3 : form1724 x ≤ 0)
    : False := by
  unfold form252 form181 form1321 form1724 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 103 would falsify these necessary sign disjuncts. -/
theorem conflict103 (x : Fin 35 → ℝ)
    (h0 : 0 < form176 x)
    (h1 : form1148 x ≤ 0)
    (h2 : 0 ≤ form1609 x)
    (h3 : form1772 x ≤ 0)
    : False := by
  unfold form176 form1148 form1609 form1772 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 104 would falsify these necessary sign disjuncts. -/
theorem conflict104 (x : Fin 35 → ℝ)
    (h0 : 0 < form111 x)
    (h1 : 0 < form37 x)
    (h2 : 0 ≤ form1250 x)
    (h3 : form1348 x ≤ 0)
    : False := by
  unfold form111 form37 form1250 form1348 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 105 would falsify these necessary sign disjuncts. -/
theorem conflict105 (x : Fin 35 → ℝ)
    (h0 : form78 x < 0)
    (h1 : form1556 x ≤ 0)
    (h2 : 0 ≤ form1596 x)
    (h3 : 0 ≤ form1686 x)
    : False := by
  unfold form78 form1556 form1596 form1686 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 106 would falsify these necessary sign disjuncts. -/
theorem conflict106 (x : Fin 35 → ℝ)
    (h0 : form1772 x < 0)
    (h1 : 0 < form181 x)
    (h2 : 0 < form179 x)
    (h3 : 0 < form176 x)
    (h4 : 0 ≤ form1714 x)
    : False := by
  unfold form1772 form181 form179 form176 form1714 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 107 would falsify these necessary sign disjuncts. -/
theorem conflict107 (x : Fin 35 → ℝ)
    (h0 : 0 < form1730 x)
    (h1 : 0 < form181 x)
    (h2 : 0 < form179 x)
    (h3 : 0 < form176 x)
    (h4 : form1740 x ≤ 0)
    : False := by
  unfold form1730 form181 form179 form176 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 108 would falsify these necessary sign disjuncts. -/
theorem conflict108 (x : Fin 35 → ℝ)
    (h0 : form1685 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form524 x)
    (h3 : 0 ≤ form1298 x)
    (h4 : form1436 x ≤ 0)
    : False := by
  unfold form1685 form719 form524 form1298 form1436 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 109 would falsify these necessary sign disjuncts. -/
theorem conflict109 (x : Fin 35 → ℝ)
    (h0 : 0 < form1643 x)
    (h1 : form766 x < 0)
    (h2 : 0 < form757 x)
    (h3 : form739 x < 0)
    (h4 : form735 x < 0)
    : False := by
  unfold form1643 form766 form757 form739 form735 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 110 would falsify these necessary sign disjuncts. -/
theorem conflict110 (x : Fin 35 → ℝ)
    (h0 : form1621 x < 0)
    (h1 : 0 < form252 x)
    (h2 : 0 < form181 x)
    (h3 : 0 < form179 x)
    (h4 : 0 < form176 x)
    : False := by
  unfold form1621 form252 form181 form179 form176 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 111 would falsify these necessary sign disjuncts. -/
theorem conflict111 (x : Fin 35 → ℝ)
    (h0 : 0 < form1548 x)
    (h1 : 0 < form629 x)
    (h2 : 0 < form471 x)
    (h3 : 0 < form6 x)
    (h4 : form1284 x ≤ 0)
    : False := by
  unfold form1548 form629 form471 form6 form1284 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 2 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 112 would falsify these necessary sign disjuncts. -/
theorem conflict112 (x : Fin 35 → ℝ)
    (h0 : 0 < form1540 x)
    (h1 : 0 < form624 x)
    (h2 : 0 < form519 x)
    (h3 : form116 x < 0)
    (h4 : form1524 x ≤ 0)
    : False := by
  unfold form1540 form624 form519 form116 form1524 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 113 would falsify these necessary sign disjuncts. -/
theorem conflict113 (x : Fin 35 → ℝ)
    (h0 : 0 < form1515 x)
    (h1 : form766 x < 0)
    (h2 : 0 < form757 x)
    (h3 : form740 x < 0)
    (h4 : form735 x < 0)
    : False := by
  unfold form1515 form766 form757 form740 form735 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 114 would falsify these necessary sign disjuncts. -/
theorem conflict114 (x : Fin 35 → ℝ)
    (h0 : form1487 x < 0)
    (h1 : 0 < form627 x)
    (h2 : 0 < form471 x)
    (h3 : 0 ≤ form1298 x)
    (h4 : 0 ≤ form1640 x)
    : False := by
  unfold form1487 form627 form471 form1298 form1640 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 115 would falsify these necessary sign disjuncts. -/
theorem conflict115 (x : Fin 35 → ℝ)
    (h0 : form1436 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form519 x)
    (h3 : form96 x < 0)
    (h4 : 0 ≤ form1372 x)
    : False := by
  unfold form1436 form719 form519 form96 form1372 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 116 would falsify these necessary sign disjuncts. -/
theorem conflict116 (x : Fin 35 → ℝ)
    (h0 : form1400 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form519 x)
    (h3 : form116 x < 0)
    (h4 : 0 ≤ form1463 x)
    : False := by
  unfold form1400 form719 form519 form116 form1463 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 117 would falsify these necessary sign disjuncts. -/
theorem conflict117 (x : Fin 35 → ℝ)
    (h0 : 0 < form1323 x)
    (h1 : form766 x < 0)
    (h2 : 0 < form757 x)
    (h3 : form736 x < 0)
    (h4 : form735 x < 0)
    : False := by
  unfold form1323 form766 form757 form736 form735 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 118 would falsify these necessary sign disjuncts. -/
theorem conflict118 (x : Fin 35 → ℝ)
    (h0 : 0 < form1321 x)
    (h1 : 0 < form252 x)
    (h2 : 0 < form181 x)
    (h3 : 0 < form179 x)
    (h4 : form1708 x ≤ 0)
    : False := by
  unfold form1321 form252 form181 form179 form1708 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 119 would falsify these necessary sign disjuncts. -/
theorem conflict119 (x : Fin 35 → ℝ)
    (h0 : 0 < form1292 x)
    (h1 : 0 < form629 x)
    (h2 : 0 < form627 x)
    (h3 : 0 < form471 x)
    (h4 : form1556 x ≤ 0)
    : False := by
  unfold form1292 form629 form627 form471 form1556 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 120 would falsify these necessary sign disjuncts. -/
theorem conflict120 (x : Fin 35 → ℝ)
    (h0 : 0 < form1276 x)
    (h1 : 0 < form629 x)
    (h2 : 0 < form627 x)
    (h3 : 0 < form471 x)
    (h4 : form1540 x ≤ 0)
    : False := by
  unfold form1276 form629 form627 form471 form1540 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 121 would falsify these necessary sign disjuncts. -/
theorem conflict121 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form629 x)
    (h2 : 0 ≤ form1260 x)
    (h3 : form1540 x ≤ 0)
    (h4 : 0 ≤ form1738 x)
    : False := by
  unfold form719 form629 form1260 form1540 form1738 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 122 would falsify these necessary sign disjuncts. -/
theorem conflict122 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form629 x)
    (h2 : form1686 x ≤ 0)
    (h3 : 0 ≤ form1738 x)
    (h4 : form1780 x ≤ 0)
    : False := by
  unfold form719 form629 form1686 form1738 form1780 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 123 would falsify these necessary sign disjuncts. -/
theorem conflict123 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form524 x)
    (h2 : form79 x < 0)
    (h3 : form1292 x ≤ 0)
    (h4 : 0 ≤ form1372 x)
    : False := by
  unfold form719 form524 form79 form1292 form1372 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 124 would falsify these necessary sign disjuncts. -/
theorem conflict124 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form524 x)
    (h2 : form1292 x ≤ 0)
    (h3 : form1400 x ≤ 0)
    (h4 : 0 ≤ form1487 x)
    : False := by
  unfold form719 form524 form1292 form1400 form1487 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 125 would falsify these necessary sign disjuncts. -/
theorem conflict125 (x : Fin 35 → ℝ)
    (h0 : 0 < form629 x)
    (h1 : 0 < form627 x)
    (h2 : 0 < form471 x)
    (h3 : 0 ≤ form1276 x)
    (h4 : form1540 x ≤ 0)
    : False := by
  unfold form629 form627 form471 form1276 form1540 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 126 would falsify these necessary sign disjuncts. -/
theorem conflict126 (x : Fin 35 → ℝ)
    (h0 : 0 < form629 x)
    (h1 : 0 < form627 x)
    (h2 : 0 < form471 x)
    (h3 : 0 ≤ form1292 x)
    (h4 : form1556 x ≤ 0)
    : False := by
  unfold form629 form627 form471 form1292 form1556 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 127 would falsify these necessary sign disjuncts. -/
theorem conflict127 (x : Fin 35 → ℝ)
    (h0 : 0 < form629 x)
    (h1 : 0 < form524 x)
    (h2 : form80 x < 0)
    (h3 : form1524 x ≤ 0)
    (h4 : 0 ≤ form1596 x)
    : False := by
  unfold form629 form524 form80 form1524 form1596 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 128 would falsify these necessary sign disjuncts. -/
theorem conflict128 (x : Fin 35 → ℝ)
    (h0 : 0 < form629 x)
    (h1 : 0 < form524 x)
    (h2 : form80 x < 0)
    (h3 : form1700 x ≤ 0)
    (h4 : 0 ≤ form1748 x)
    : False := by
  unfold form629 form524 form80 form1700 form1748 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 129 would falsify these necessary sign disjuncts. -/
theorem conflict129 (x : Fin 35 → ℝ)
    (h0 : 0 < form629 x)
    (h1 : 0 < form471 x)
    (h2 : 0 < form334 x)
    (h3 : 0 ≤ form1260 x)
    (h4 : form1524 x ≤ 0)
    : False := by
  unfold form629 form471 form334 form1260 form1524 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 2 * h3 + 2 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 130 would falsify these necessary sign disjuncts. -/
theorem conflict130 (x : Fin 35 → ℝ)
    (h0 : 0 < form627 x)
    (h1 : 0 < form522 x)
    (h2 : 0 < form179 x)
    (h3 : form1028 x ≤ 0)
    (h4 : 0 ≤ form1068 x)
    : False := by
  unfold form627 form522 form179 form1028 form1068 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 131 would falsify these necessary sign disjuncts. -/
theorem conflict131 (x : Fin 35 → ℝ)
    (h0 : 0 < form627 x)
    (h1 : 0 < form471 x)
    (h2 : 0 ≤ form1298 x)
    (h3 : form1487 x ≤ 0)
    (h4 : 0 ≤ form1640 x)
    : False := by
  unfold form627 form471 form1298 form1487 form1640 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 132 would falsify these necessary sign disjuncts. -/
theorem conflict132 (x : Fin 35 → ℝ)
    (h0 : 0 < form624 x)
    (h1 : 0 < form519 x)
    (h2 : form134 x < 0)
    (h3 : form1640 x ≤ 0)
    (h4 : 0 ≤ form1679 x)
    : False := by
  unfold form624 form519 form134 form1640 form1679 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 133 would falsify these necessary sign disjuncts. -/
theorem conflict133 (x : Fin 35 → ℝ)
    (h0 : 0 < form524 x)
    (h1 : 0 < form181 x)
    (h2 : 0 < form60 x)
    (h3 : 0 ≤ form1554 x)
    (h4 : form1604 x ≤ 0)
    : False := by
  unfold form524 form181 form60 form1554 form1604 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 134 would falsify these necessary sign disjuncts. -/
theorem conflict134 (x : Fin 35 → ℝ)
    (h0 : 0 < form524 x)
    (h1 : 0 < form181 x)
    (h2 : form1084 x ≤ 0)
    (h3 : 0 ≤ form1538 x)
    (h4 : form1772 x ≤ 0)
    : False := by
  unfold form524 form181 form1084 form1538 form1772 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 135 would falsify these necessary sign disjuncts. -/
theorem conflict135 (x : Fin 35 → ℝ)
    (h0 : 0 < form522 x)
    (h1 : 0 < form519 x)
    (h2 : 0 < form465 x)
    (h3 : 0 ≤ form1463 x)
    (h4 : form1487 x ≤ 0)
    : False := by
  unfold form522 form519 form465 form1463 form1487 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 136 would falsify these necessary sign disjuncts. -/
theorem conflict136 (x : Fin 35 → ℝ)
    (h0 : 0 < form522 x)
    (h1 : 0 < form465 x)
    (h2 : form1424 x ≤ 0)
    (h3 : 0 ≤ form1585 x)
    (h4 : 0 ≤ form1706 x)
    : False := by
  unfold form522 form465 form1424 form1585 form1706 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 137 would falsify these necessary sign disjuncts. -/
theorem conflict137 (x : Fin 35 → ℝ)
    (h0 : 0 < form471 x)
    (h1 : 0 < form252 x)
    (h2 : 0 < form181 x)
    (h3 : 0 < form179 x)
    (h4 : form1446 x ≤ 0)
    : False := by
  unfold form471 form252 form181 form179 form1446 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 138 would falsify these necessary sign disjuncts. -/
theorem conflict138 (x : Fin 35 → ℝ)
    (h0 : 0 < form252 x)
    (h1 : 0 < form181 x)
    (h2 : 0 < form179 x)
    (h3 : 0 < form176 x)
    (h4 : form1621 x ≤ 0)
    : False := by
  unfold form252 form181 form179 form176 form1621 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 139 would falsify these necessary sign disjuncts. -/
theorem conflict139 (x : Fin 35 → ℝ)
    (h0 : 0 < form252 x)
    (h1 : 0 < form181 x)
    (h2 : 0 < form179 x)
    (h3 : 0 ≤ form1226 x)
    (h4 : form1756 x ≤ 0)
    : False := by
  unfold form252 form181 form179 form1226 form1756 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 140 would falsify these necessary sign disjuncts. -/
theorem conflict140 (x : Fin 35 → ℝ)
    (h0 : 0 < form252 x)
    (h1 : 0 < form181 x)
    (h2 : 0 < form179 x)
    (h3 : 0 ≤ form1321 x)
    (h4 : form1708 x ≤ 0)
    : False := by
  unfold form252 form181 form179 form1321 form1708 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 141 would falsify these necessary sign disjuncts. -/
theorem conflict141 (x : Fin 35 → ℝ)
    (h0 : 0 < form1780 x)
    (h1 : 0 < form524 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form519 x)
    (h4 : 0 < form465 x)
    (h5 : form1652 x ≤ 0)
    : False := by
  unfold form1780 form524 form522 form519 form465 form1652 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 142 would falsify these necessary sign disjuncts. -/
theorem conflict142 (x : Fin 35 → ℝ)
    (h0 : 0 < form1700 x)
    (h1 : 0 < form524 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form519 x)
    (h4 : 0 < form465 x)
    (h5 : form1524 x ≤ 0)
    : False := by
  unfold form1700 form524 form522 form519 form465 form1524 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 143 would falsify these necessary sign disjuncts. -/
theorem conflict143 (x : Fin 35 → ℝ)
    (h0 : form1685 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form624 x)
    (h3 : 0 < form524 x)
    (h4 : 0 ≤ form1562 x)
    (h5 : form1652 x ≤ 0)
    : False := by
  unfold form1685 form719 form624 form524 form1562 form1652 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 144 would falsify these necessary sign disjuncts. -/
theorem conflict144 (x : Fin 35 → ℝ)
    (h0 : form1685 x < 0)
    (h1 : 0 < form524 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form465 x)
    (h4 : form404 x < 0)
    (h5 : 0 ≤ form1463 x)
    : False := by
  unfold form1685 form524 form522 form465 form404 form1463 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 145 would falsify these necessary sign disjuncts. -/
theorem conflict145 (x : Fin 35 → ℝ)
    (h0 : 0 < form1684 x)
    (h1 : form1276 x < 0)
    (h2 : 0 < form719 x)
    (h3 : 0 < form524 x)
    (h4 : form116 x < 0)
    (h5 : 0 ≤ form1372 x)
    : False := by
  unfold form1684 form1276 form719 form524 form116 form1372 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 146 would falsify these necessary sign disjuncts. -/
theorem conflict146 (x : Fin 35 → ℝ)
    (h0 : 0 < form1683 x)
    (h1 : form766 x < 0)
    (h2 : 0 < form757 x)
    (h3 : form739 x < 0)
    (h4 : form738 x < 0)
    (h5 : form735 x < 0)
    : False := by
  unfold form1683 form766 form757 form739 form738 form735 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 147 would falsify these necessary sign disjuncts. -/
theorem conflict147 (x : Fin 35 → ℝ)
    (h0 : 0 < form1612 x)
    (h1 : 0 < form719 x)
    (h2 : 0 < form629 x)
    (h3 : 0 < form524 x)
    (h4 : form80 x < 0)
    (h5 : form1540 x ≤ 0)
    : False := by
  unfold form1612 form719 form629 form524 form80 form1540 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 148 would falsify these necessary sign disjuncts. -/
theorem conflict148 (x : Fin 35 → ℝ)
    (h0 : 0 < form1548 x)
    (h1 : 0 < form522 x)
    (h2 : 0 < form519 x)
    (h3 : 0 < form179 x)
    (h4 : 0 < form176 x)
    (h5 : form1516 x ≤ 0)
    : False := by
  unfold form1548 form522 form519 form179 form176 form1516 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 149 would falsify these necessary sign disjuncts. -/
theorem conflict149 (x : Fin 35 → ℝ)
    (h0 : form1538 x < 0)
    (h1 : 0 < form522 x)
    (h2 : 0 < form519 x)
    (h3 : 0 < form515 x)
    (h4 : 0 < form465 x)
    (h5 : 0 ≤ form1714 x)
    : False := by
  unfold form1538 form522 form519 form515 form465 form1714 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 150 would falsify these necessary sign disjuncts. -/
theorem conflict150 (x : Fin 35 → ℝ)
    (h0 : 0 < form1403 x)
    (h1 : form766 x < 0)
    (h2 : 0 < form757 x)
    (h3 : form739 x < 0)
    (h4 : form736 x < 0)
    (h5 : form735 x < 0)
    : False := by
  unfold form1403 form766 form757 form739 form736 form735 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 151 would falsify these necessary sign disjuncts. -/
theorem conflict151 (x : Fin 35 → ℝ)
    (h0 : 0 < form1356 x)
    (h1 : 0 < form629 x)
    (h2 : 0 < form627 x)
    (h3 : 0 < form471 x)
    (h4 : form1540 x ≤ 0)
    (h5 : 0 ≤ form1685 x)
    : False := by
  unfold form1356 form629 form627 form471 form1540 form1685 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 152 would falsify these necessary sign disjuncts. -/
theorem conflict152 (x : Fin 35 → ℝ)
    (h0 : 0 < form1321 x)
    (h1 : 0 < form252 x)
    (h2 : 0 < form181 x)
    (h3 : 0 < form179 x)
    (h4 : 0 < form176 x)
    (h5 : form1692 x ≤ 0)
    : False := by
  unfold form1321 form252 form181 form179 form176 form1692 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 153 would falsify these necessary sign disjuncts. -/
theorem conflict153 (x : Fin 35 → ℝ)
    (h0 : 0 < form1260 x)
    (h1 : 0 < form719 x)
    (h2 : 0 < form629 x)
    (h3 : 0 ≤ form1463 x)
    (h4 : form1540 x ≤ 0)
    (h5 : form1640 x ≤ 0)
    : False := by
  unfold form1260 form719 form629 form1463 form1540 form1640 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 154 would falsify these necessary sign disjuncts. -/
theorem conflict154 (x : Fin 35 → ℝ)
    (h0 : 0 < form1260 x)
    (h1 : 0 < form719 x)
    (h2 : 0 < form629 x)
    (h3 : form1540 x ≤ 0)
    (h4 : 0 ≤ form1685 x)
    (h5 : 0 ≤ form1784 x)
    : False := by
  unfold form1260 form719 form629 form1540 form1685 form1784 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 155 would falsify these necessary sign disjuncts. -/
theorem conflict155 (x : Fin 35 → ℝ)
    (h0 : 0 < form1260 x)
    (h1 : 0 < form629 x)
    (h2 : 0 < form627 x)
    (h3 : 0 < form624 x)
    (h4 : 0 < form471 x)
    (h5 : form1524 x ≤ 0)
    : False := by
  unfold form1260 form629 form627 form624 form471 form1524 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 156 would falsify these necessary sign disjuncts. -/
theorem conflict156 (x : Fin 35 → ℝ)
    (h0 : 0 < form1227 x)
    (h1 : form766 x < 0)
    (h2 : 0 < form757 x)
    (h3 : form740 x < 0)
    (h4 : form736 x < 0)
    (h5 : form735 x < 0)
    : False := by
  unfold form1227 form766 form757 form740 form736 form735 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 157 would falsify these necessary sign disjuncts. -/
theorem conflict157 (x : Fin 35 → ℝ)
    (h0 : form1199 x < 0)
    (h1 : 0 < form524 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form519 x)
    (h4 : 0 < form465 x)
    (h5 : form80 x < 0)
    : False := by
  unfold form1199 form524 form522 form519 form465 form80 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 158 would falsify these necessary sign disjuncts. -/
theorem conflict158 (x : Fin 35 → ℝ)
    (h0 : form1151 x < 0)
    (h1 : 0 < form524 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form519 x)
    (h4 : 0 < form465 x)
    (h5 : form78 x < 0)
    : False := by
  unfold form1151 form524 form522 form519 form465 form78 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 159 would falsify these necessary sign disjuncts. -/
theorem conflict159 (x : Fin 35 → ℝ)
    (h0 : form1049 x < 0)
    (h1 : 0 < form524 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form519 x)
    (h4 : 0 < form465 x)
    (h5 : form116 x < 0)
    : False := by
  unfold form1049 form524 form522 form519 form465 form116 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 160 would falsify these necessary sign disjuncts. -/
theorem conflict160 (x : Fin 35 → ℝ)
    (h0 : form931 x < 0)
    (h1 : 0 < form629 x)
    (h2 : 0 < form179 x)
    (h3 : 0 ≤ form1463 x)
    (h4 : form1686 x ≤ 0)
    (h5 : form1700 x ≤ 0)
    : False := by
  unfold form931 form629 form179 form1463 form1686 form1700 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 161 would falsify these necessary sign disjuncts. -/
theorem conflict161 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form629 x)
    (h2 : 0 < form524 x)
    (h3 : form80 x < 0)
    (h4 : form1540 x ≤ 0)
    (h5 : 0 ≤ form1612 x)
    : False := by
  unfold form719 form629 form524 form80 form1540 form1612 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 162 would falsify these necessary sign disjuncts. -/
theorem conflict162 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form629 x)
    (h2 : 0 < form524 x)
    (h3 : 0 ≤ form1487 x)
    (h4 : form1556 x ≤ 0)
    (h5 : form1640 x ≤ 0)
    : False := by
  unfold form719 form629 form524 form1487 form1556 form1640 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 163 would falsify these necessary sign disjuncts. -/
theorem conflict163 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form629 x)
    (h2 : 0 ≤ form1260 x)
    (h3 : 0 ≤ form1463 x)
    (h4 : form1540 x ≤ 0)
    (h5 : form1640 x ≤ 0)
    : False := by
  unfold form719 form629 form1260 form1463 form1540 form1640 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 164 would falsify these necessary sign disjuncts. -/
theorem conflict164 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form629 x)
    (h2 : 0 ≤ form1260 x)
    (h3 : form1540 x ≤ 0)
    (h4 : 0 ≤ form1685 x)
    (h5 : 0 ≤ form1784 x)
    : False := by
  unfold form719 form629 form1260 form1540 form1685 form1784 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 165 would falsify these necessary sign disjuncts. -/
theorem conflict165 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form524 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form465 x)
    (h4 : form80 x < 0)
    (h5 : form1200 x ≤ 0)
    : False := by
  unfold form719 form524 form522 form465 form80 form1200 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 166 would falsify these necessary sign disjuncts. -/
theorem conflict166 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form524 x)
    (h2 : form354 x < 0)
    (h3 : 0 ≤ form1298 x)
    (h4 : 0 ≤ form1463 x)
    (h5 : form1685 x ≤ 0)
    : False := by
  unfold form719 form524 form354 form1298 form1463 form1685 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 167 would falsify these necessary sign disjuncts. -/
theorem conflict167 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form522 x)
    (h2 : 0 < form519 x)
    (h3 : 0 < form465 x)
    (h4 : form116 x < 0)
    (h5 : form1050 x ≤ 0)
    : False := by
  unfold form719 form522 form519 form465 form116 form1050 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 168 would falsify these necessary sign disjuncts. -/
theorem conflict168 (x : Fin 35 → ℝ)
    (h0 : 0 < form629 x)
    (h1 : 0 < form627 x)
    (h2 : 0 < form471 x)
    (h3 : 0 ≤ form1356 x)
    (h4 : form1540 x ≤ 0)
    (h5 : 0 ≤ form1685 x)
    : False := by
  unfold form629 form627 form471 form1356 form1540 form1685 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 169 would falsify these necessary sign disjuncts. -/
theorem conflict169 (x : Fin 35 → ℝ)
    (h0 : 0 < form629 x)
    (h1 : 0 < form179 x)
    (h2 : form931 x ≤ 0)
    (h3 : 0 ≤ form1463 x)
    (h4 : form1686 x ≤ 0)
    (h5 : form1700 x ≤ 0)
    : False := by
  unfold form629 form179 form931 form1463 form1686 form1700 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 170 would falsify these necessary sign disjuncts. -/
theorem conflict170 (x : Fin 35 → ℝ)
    (h0 : 0 < form627 x)
    (h1 : 0 < form522 x)
    (h2 : 0 < form471 x)
    (h3 : 0 < form465 x)
    (h4 : form1424 x ≤ 0)
    (h5 : 0 ≤ form1640 x)
    : False := by
  unfold form627 form522 form471 form465 form1424 form1640 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 171 would falsify these necessary sign disjuncts. -/
theorem conflict171 (x : Fin 35 → ℝ)
    (h0 : 0 < form524 x)
    (h1 : 0 < form522 x)
    (h2 : 0 < form519 x)
    (h3 : 0 < form465 x)
    (h4 : form116 x < 0)
    (h5 : form1049 x ≤ 0)
    : False := by
  unfold form524 form522 form519 form465 form116 form1049 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 172 would falsify these necessary sign disjuncts. -/
theorem conflict172 (x : Fin 35 → ℝ)
    (h0 : 0 < form524 x)
    (h1 : 0 < form522 x)
    (h2 : 0 < form519 x)
    (h3 : 0 < form465 x)
    (h4 : form80 x < 0)
    (h5 : form1199 x ≤ 0)
    : False := by
  unfold form524 form522 form519 form465 form80 form1199 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 173 would falsify these necessary sign disjuncts. -/
theorem conflict173 (x : Fin 35 → ℝ)
    (h0 : 0 < form524 x)
    (h1 : 0 < form522 x)
    (h2 : 0 < form519 x)
    (h3 : 0 < form465 x)
    (h4 : form78 x < 0)
    (h5 : form1151 x ≤ 0)
    : False := by
  unfold form524 form522 form519 form465 form78 form1151 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 174 would falsify these necessary sign disjuncts. -/
theorem conflict174 (x : Fin 35 → ℝ)
    (h0 : 0 < form524 x)
    (h1 : 0 < form522 x)
    (h2 : 0 < form519 x)
    (h3 : 0 < form465 x)
    (h4 : form1524 x ≤ 0)
    (h5 : 0 ≤ form1700 x)
    : False := by
  unfold form524 form522 form519 form465 form1524 form1700 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 175 would falsify these necessary sign disjuncts. -/
theorem conflict175 (x : Fin 35 → ℝ)
    (h0 : 0 < form524 x)
    (h1 : 0 < form522 x)
    (h2 : 0 < form519 x)
    (h3 : 0 < form465 x)
    (h4 : form1540 x ≤ 0)
    (h5 : 0 ≤ form1716 x)
    : False := by
  unfold form524 form522 form519 form465 form1540 form1716 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 176 would falsify these necessary sign disjuncts. -/
theorem conflict176 (x : Fin 35 → ℝ)
    (h0 : 0 < form524 x)
    (h1 : 0 < form522 x)
    (h2 : 0 < form519 x)
    (h3 : 0 < form465 x)
    (h4 : form1556 x ≤ 0)
    (h5 : 0 ≤ form1732 x)
    : False := by
  unfold form524 form522 form519 form465 form1556 form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 177 would falsify these necessary sign disjuncts. -/
theorem conflict177 (x : Fin 35 → ℝ)
    (h0 : 0 < form524 x)
    (h1 : 0 < form522 x)
    (h2 : 0 < form519 x)
    (h3 : 0 < form465 x)
    (h4 : form1596 x ≤ 0)
    (h5 : 0 ≤ form1748 x)
    : False := by
  unfold form524 form522 form519 form465 form1596 form1748 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 178 would falsify these necessary sign disjuncts. -/
theorem conflict178 (x : Fin 35 → ℝ)
    (h0 : 0 < form524 x)
    (h1 : 0 < form522 x)
    (h2 : 0 < form519 x)
    (h3 : 0 < form465 x)
    (h4 : form1652 x ≤ 0)
    (h5 : 0 ≤ form1780 x)
    : False := by
  unfold form524 form522 form519 form465 form1652 form1780 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 179 would falsify these necessary sign disjuncts. -/
theorem conflict179 (x : Fin 35 → ℝ)
    (h0 : 0 < form524 x)
    (h1 : 0 < form522 x)
    (h2 : 0 < form465 x)
    (h3 : form404 x < 0)
    (h4 : 0 ≤ form1463 x)
    (h5 : form1685 x ≤ 0)
    : False := by
  unfold form524 form522 form465 form404 form1463 form1685 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 180 would falsify these necessary sign disjuncts. -/
theorem conflict180 (x : Fin 35 → ℝ)
    (h0 : 0 < form522 x)
    (h1 : 0 < form519 x)
    (h2 : 0 < form515 x)
    (h3 : 0 < form465 x)
    (h4 : form1554 x ≤ 0)
    (h5 : 0 ≤ form1730 x)
    : False := by
  unfold form522 form519 form515 form465 form1554 form1730 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 181 would falsify these necessary sign disjuncts. -/
theorem conflict181 (x : Fin 35 → ℝ)
    (h0 : 0 < form522 x)
    (h1 : 0 < form519 x)
    (h2 : 0 < form515 x)
    (h3 : 0 < form252 x)
    (h4 : 0 ≤ form1250 x)
    (h5 : form1554 x ≤ 0)
    : False := by
  unfold form522 form519 form515 form252 form1250 form1554 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 182 would falsify these necessary sign disjuncts. -/
theorem conflict182 (x : Fin 35 → ℝ)
    (h0 : 0 < form522 x)
    (h1 : 0 < form519 x)
    (h2 : 0 < form465 x)
    (h3 : form404 x < 0)
    (h4 : 0 ≤ form1463 x)
    (h5 : form1684 x ≤ 0)
    : False := by
  unfold form522 form519 form465 form404 form1463 form1684 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 183 would falsify these necessary sign disjuncts. -/
theorem conflict183 (x : Fin 35 → ℝ)
    (h0 : 0 < form471 x)
    (h1 : 0 < form252 x)
    (h2 : 0 < form181 x)
    (h3 : 0 < form179 x)
    (h4 : 0 < form176 x)
    (h5 : form1382 x ≤ 0)
    : False := by
  unfold form471 form252 form181 form179 form176 form1382 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 184 would falsify these necessary sign disjuncts. -/
theorem conflict184 (x : Fin 35 → ℝ)
    (h0 : 0 < form471 x)
    (h1 : 0 < form252 x)
    (h2 : 0 < form181 x)
    (h3 : 0 < form179 x)
    (h4 : 0 ≤ form1514 x)
    (h5 : form1756 x ≤ 0)
    : False := by
  unfold form471 form252 form181 form179 form1514 form1756 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 185 would falsify these necessary sign disjuncts. -/
theorem conflict185 (x : Fin 35 → ℝ)
    (h0 : 0 < form471 x)
    (h1 : 0 < form252 x)
    (h2 : 0 < form181 x)
    (h3 : 0 < form179 x)
    (h4 : 0 ≤ form1585 x)
    (h5 : form1708 x ≤ 0)
    : False := by
  unfold form471 form252 form181 form179 form1585 form1708 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 186 would falsify these necessary sign disjuncts. -/
theorem conflict186 (x : Fin 35 → ℝ)
    (h0 : 0 < form252 x)
    (h1 : 0 < form181 x)
    (h2 : 0 < form179 x)
    (h3 : 0 < form176 x)
    (h4 : 0 ≤ form1226 x)
    (h5 : form1740 x ≤ 0)
    : False := by
  unfold form252 form181 form179 form176 form1226 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 187 would falsify these necessary sign disjuncts. -/
theorem conflict187 (x : Fin 35 → ℝ)
    (h0 : 0 < form1748 x)
    (h1 : 0 < form524 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form519 x)
    (h4 : 0 < form465 x)
    (h5 : form1540 x ≤ 0)
    (h6 : 0 ≤ form1686 x)
    : False := by
  unfold form1748 form524 form522 form519 form465 form1540 form1686 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 188 would falsify these necessary sign disjuncts. -/
theorem conflict188 (x : Fin 35 → ℝ)
    (h0 : 0 < form1704 x)
    (h1 : 0 < form719 x)
    (h2 : 0 < form717 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 ≤ form1298 x)
    (h6 : form1540 x ≤ 0)
    : False := by
  unfold form1704 form719 form717 form524 form522 form1298 form1540 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 189 would falsify these necessary sign disjuncts. -/
theorem conflict189 (x : Fin 35 → ℝ)
    (h0 : form1686 x < 0)
    (h1 : 0 < form1260 x)
    (h2 : 0 < form629 x)
    (h3 : 0 < form627 x)
    (h4 : 0 < form471 x)
    (h5 : form1524 x ≤ 0)
    (h6 : 0 ≤ form1685 x)
    : False := by
  unfold form1686 form1260 form629 form627 form471 form1524 form1685 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 190 would falsify these necessary sign disjuncts. -/
theorem conflict190 (x : Fin 35 → ℝ)
    (h0 : form1686 x < 0)
    (h1 : 0 < form629 x)
    (h2 : 0 < form627 x)
    (h3 : 0 < form471 x)
    (h4 : 0 ≤ form1260 x)
    (h5 : form1524 x ≤ 0)
    (h6 : 0 ≤ form1685 x)
    : False := by
  unfold form1686 form629 form627 form471 form1260 form1524 form1685 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 191 would falsify these necessary sign disjuncts. -/
theorem conflict191 (x : Fin 35 → ℝ)
    (h0 : 0 < form1685 x)
    (h1 : 0 < form1260 x)
    (h2 : 0 < form629 x)
    (h3 : 0 < form627 x)
    (h4 : 0 < form471 x)
    (h5 : form1524 x ≤ 0)
    (h6 : form1686 x ≤ 0)
    : False := by
  unfold form1685 form1260 form629 form627 form471 form1524 form1686 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 192 would falsify these necessary sign disjuncts. -/
theorem conflict192 (x : Fin 35 → ℝ)
    (h0 : form1685 x < 0)
    (h1 : 0 < form524 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form465 x)
    (h4 : form404 x < 0)
    (h5 : 0 ≤ form1640 x)
    (h6 : 0 ≤ form1738 x)
    : False := by
  unfold form1685 form524 form522 form465 form404 form1640 form1738 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 193 would falsify these necessary sign disjuncts. -/
theorem conflict193 (x : Fin 35 → ℝ)
    (h0 : 0 < form1684 x)
    (h1 : 0 < form719 x)
    (h2 : 0 < form629 x)
    (h3 : 0 < form524 x)
    (h4 : form116 x < 0)
    (h5 : form1540 x ≤ 0)
    (h6 : 0 ≤ form1612 x)
    : False := by
  unfold form1684 form719 form629 form524 form116 form1540 form1612 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 194 would falsify these necessary sign disjuncts. -/
theorem conflict194 (x : Fin 35 → ℝ)
    (h0 : 0 < form1684 x)
    (h1 : 0 < form719 x)
    (h2 : 0 < form524 x)
    (h3 : form116 x < 0)
    (h4 : form1260 x ≤ 0)
    (h5 : 0 ≤ form1372 x)
    (h6 : form1685 x ≤ 0)
    : False := by
  unfold form1684 form719 form524 form116 form1260 form1372 form1685 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 2 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 195 would falsify these necessary sign disjuncts. -/
theorem conflict195 (x : Fin 35 → ℝ)
    (h0 : 0 < form1684 x)
    (h1 : 0 < form524 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form465 x)
    (h4 : 0 ≤ form1463 x)
    (h5 : form1487 x ≤ 0)
    (h6 : form1685 x ≤ 0)
    : False := by
  unfold form1684 form524 form522 form465 form1463 form1487 form1685 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 196 would falsify these necessary sign disjuncts. -/
theorem conflict196 (x : Fin 35 → ℝ)
    (h0 : 0 < form1684 x)
    (h1 : 0 < form524 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form465 x)
    (h4 : form1524 x ≤ 0)
    (h5 : form1685 x ≤ 0)
    (h6 : 0 ≤ form1700 x)
    : False := by
  unfold form1684 form524 form522 form465 form1524 form1685 form1700 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 197 would falsify these necessary sign disjuncts. -/
theorem conflict197 (x : Fin 35 → ℝ)
    (h0 : 0 < form1684 x)
    (h1 : 0 < form524 x)
    (h2 : form116 x < 0)
    (h3 : form100 x < 0)
    (h4 : form1260 x ≤ 0)
    (h5 : 0 ≤ form1372 x)
    (h6 : form1685 x ≤ 0)
    : False := by
  unfold form1684 form524 form116 form100 form1260 form1372 form1685 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 198 would falsify these necessary sign disjuncts. -/
theorem conflict198 (x : Fin 35 → ℝ)
    (h0 : form1554 x < 0)
    (h1 : 0 < form522 x)
    (h2 : 0 < form519 x)
    (h3 : 0 < form515 x)
    (h4 : 0 < form465 x)
    (h5 : 0 < form252 x)
    (h6 : 0 ≤ form1226 x)
    : False := by
  unfold form1554 form522 form519 form515 form465 form252 form1226 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 199 would falsify these necessary sign disjuncts. -/
theorem conflict199 (x : Fin 35 → ℝ)
    (h0 : 0 < form1540 x)
    (h1 : 0 < form524 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form519 x)
    (h4 : 0 < form465 x)
    (h5 : form1260 x ≤ 0)
    (h6 : form1556 x ≤ 0)
    : False := by
  unfold form1540 form524 form522 form519 form465 form1260 form1556 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

#print axioms conflict199
end E827Upper.Hard34293612544
