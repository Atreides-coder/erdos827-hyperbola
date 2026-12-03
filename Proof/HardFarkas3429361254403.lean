module

public import Proof.HardForms34293612544
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace E827Upper.Hard34293612544
set_option maxHeartbeats 0
set_option maxRecDepth 20000

/-- Falsifying clause 300 would falsify these necessary sign disjuncts. -/
theorem conflict300 (x : Fin 35 → ℝ)
    (h0 : 0 < form629 x)
    (h1 : 0 < form627 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form471 x)
    (h5 : 0 < form465 x)
    (h6 : form404 x < 0)
    (h7 : 0 ≤ form1679 x)
    (h8 : form1686 x ≤ 0)
    : False := by
  unfold form629 form627 form524 form522 form471 form465 form404 form1679 form1686 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 301 would falsify these necessary sign disjuncts. -/
theorem conflict301 (x : Fin 35 → ℝ)
    (h0 : 0 < form629 x)
    (h1 : 0 < form627 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form181 x)
    (h4 : form80 x < 0)
    (h5 : 0 ≤ form1226 x)
    (h6 : 0 ≤ form1292 x)
    (h7 : form1562 x ≤ 0)
    (h8 : form1585 x ≤ 0)
    : False := by
  unfold form629 form627 form524 form181 form80 form1226 form1292 form1562 form1585 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 302 would falsify these necessary sign disjuncts. -/
theorem conflict302 (x : Fin 35 → ℝ)
    (h0 : 0 < form629 x)
    (h1 : 0 < form524 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form519 x)
    (h4 : 0 < form465 x)
    (h5 : form404 x < 0)
    (h6 : 0 ≤ form1400 x)
    (h7 : form1540 x ≤ 0)
    (h8 : 0 ≤ form1764 x)
    : False := by
  unfold form629 form524 form522 form519 form465 form404 form1400 form1540 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 3 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 303 would falsify these necessary sign disjuncts. -/
theorem conflict303 (x : Fin 35 → ℝ)
    (h0 : 0 < form629 x)
    (h1 : 0 < form524 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form465 x)
    (h4 : form404 x < 0)
    (h5 : 0 ≤ form1356 x)
    (h6 : 0 ≤ form1400 x)
    (h7 : form1540 x ≤ 0)
    (h8 : 0 ≤ form1738 x)
    : False := by
  unfold form629 form524 form522 form465 form404 form1356 form1400 form1540 form1738 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 304 would falsify these necessary sign disjuncts. -/
theorem conflict304 (x : Fin 35 → ℝ)
    (h0 : 0 < form629 x)
    (h1 : 0 < form524 x)
    (h2 : 0 < form465 x)
    (h3 : form404 x < 0)
    (h4 : form1292 x ≤ 0)
    (h5 : 0 ≤ form1463 x)
    (h6 : 0 ≤ form1540 x)
    (h7 : form1686 x ≤ 0)
    (h8 : form1700 x ≤ 0)
    : False := by
  unfold form629 form524 form465 form404 form1292 form1463 form1540 form1686 form1700 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 305 would falsify these necessary sign disjuncts. -/
theorem conflict305 (x : Fin 35 → ℝ)
    (h0 : 0 < form627 x)
    (h1 : 0 < form524 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form179 x)
    (h4 : form824 x ≤ 0)
    (h5 : form1260 x ≤ 0)
    (h6 : 0 ≤ form1298 x)
    (h7 : 0 ≤ form1424 x)
    (h8 : form1685 x ≤ 0)
    : False := by
  unfold form627 form524 form522 form179 form824 form1260 form1298 form1424 form1685 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 306 would falsify these necessary sign disjuncts. -/
theorem conflict306 (x : Fin 35 → ℝ)
    (h0 : 0 < form524 x)
    (h1 : 0 < form522 x)
    (h2 : 0 < form519 x)
    (h3 : 0 < form515 x)
    (h4 : 0 < form465 x)
    (h5 : 0 < form252 x)
    (h6 : 0 < form181 x)
    (h7 : 0 ≤ form1321 x)
    (h8 : form1548 x ≤ 0)
    : False := by
  unfold form524 form522 form519 form515 form465 form252 form181 form1321 form1548 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 307 would falsify these necessary sign disjuncts. -/
theorem conflict307 (x : Fin 35 → ℝ)
    (h0 : 0 < form524 x)
    (h1 : 0 < form522 x)
    (h2 : 0 < form519 x)
    (h3 : 0 < form515 x)
    (h4 : 0 < form465 x)
    (h5 : 0 < form179 x)
    (h6 : 0 < form176 x)
    (h7 : form1644 x ≤ 0)
    (h8 : 0 ≤ form1761 x)
    : False := by
  unfold form524 form522 form519 form515 form465 form179 form176 form1644 form1761 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 308 would falsify these necessary sign disjuncts. -/
theorem conflict308 (x : Fin 35 → ℝ)
    (h0 : 0 < form524 x)
    (h1 : 0 < form522 x)
    (h2 : 0 < form519 x)
    (h3 : 0 < form515 x)
    (h4 : 0 < form465 x)
    (h5 : 0 < form57 x)
    (h6 : form1148 x ≤ 0)
    (h7 : form1644 x ≤ 0)
    (h8 : 0 ≤ form1761 x)
    : False := by
  unfold form524 form522 form519 form515 form465 form57 form1148 form1644 form1761 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 3 * h1 + 2 * h2 + 2 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 309 would falsify these necessary sign disjuncts. -/
theorem conflict309 (x : Fin 35 → ℝ)
    (h0 : 0 < form1744 x)
    (h1 : form1687 x < 0)
    (h2 : 0 < form1685 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form714 x)
    (h5 : 0 < form629 x)
    (h6 : 0 < form519 x)
    (h7 : 0 < form181 x)
    (h8 : form116 x < 0)
    (h9 : form1756 x ≤ 0)
    : False := by
  unfold form1744 form1687 form1685 form719 form714 form629 form519 form181 form116 form1756 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 2 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 310 would falsify these necessary sign disjuncts. -/
theorem conflict310 (x : Fin 35 → ℝ)
    (h0 : 0 < form1700 x)
    (h1 : 0 < form1684 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form465 x)
    (h6 : form1540 x ≤ 0)
    (h7 : form1685 x ≤ 0)
    (h8 : 0 ≤ form1686 x)
    (h9 : 0 ≤ form1764 x)
    : False := by
  unfold form1700 form1684 form719 form524 form522 form465 form1540 form1685 form1686 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 4 * h3 + 4 * h4 + 2 * h5 + 2 * h6 + 2 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 311 would falsify these necessary sign disjuncts. -/
theorem conflict311 (x : Fin 35 → ℝ)
    (h0 : form1687 x < 0)
    (h1 : 0 < form1685 x)
    (h2 : 0 < form717 x)
    (h3 : 0 < form714 x)
    (h4 : 0 < form252 x)
    (h5 : 0 < form181 x)
    (h6 : 0 < form179 x)
    (h7 : 0 ≤ form1321 x)
    (h8 : 0 ≤ form1686 x)
    (h9 : form1692 x ≤ 0)
    : False := by
  unfold form1687 form1685 form717 form714 form252 form181 form179 form1321 form1686 form1692 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 312 would falsify these necessary sign disjuncts. -/
theorem conflict312 (x : Fin 35 → ℝ)
    (h0 : form1686 x < 0)
    (h1 : 0 < form1684 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form524 x)
    (h4 : form116 x < 0)
    (h5 : form1260 x ≤ 0)
    (h6 : 0 ≤ form1298 x)
    (h7 : 0 ≤ form1540 x)
    (h8 : form1652 x ≤ 0)
    (h9 : form1685 x ≤ 0)
    : False := by
  unfold form1686 form1684 form719 form524 form116 form1260 form1298 form1540 form1652 form1685 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 313 would falsify these necessary sign disjuncts. -/
theorem conflict313 (x : Fin 35 → ℝ)
    (h0 : form1686 x < 0)
    (h1 : 0 < form629 x)
    (h2 : 0 < form627 x)
    (h3 : 0 < form620 x)
    (h4 : 0 < form615 x)
    (h5 : 0 < form510 x)
    (h6 : 0 < form471 x)
    (h7 : form1290 x ≤ 0)
    (h8 : 0 ≤ form1554 x)
    (h9 : 0 ≤ form1685 x)
    : False := by
  unfold form1686 form629 form627 form620 form615 form510 form471 form1290 form1554 form1685 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 314 would falsify these necessary sign disjuncts. -/
theorem conflict314 (x : Fin 35 → ℝ)
    (h0 : 0 < form1685 x)
    (h1 : 0 < form719 x)
    (h2 : 0 < form629 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form519 x)
    (h6 : 0 < form465 x)
    (h7 : form116 x < 0)
    (h8 : form1540 x ≤ 0)
    (h9 : 0 ≤ form1764 x)
    : False := by
  unfold form1685 form719 form629 form524 form522 form519 form465 form116 form1540 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 315 would falsify these necessary sign disjuncts. -/
theorem conflict315 (x : Fin 35 → ℝ)
    (h0 : form1685 x < 0)
    (h1 : form883 x < 0)
    (h2 : 0 < form627 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form179 x)
    (h6 : form1540 x ≤ 0)
    (h7 : 0 ≤ form1562 x)
    (h8 : 0 ≤ form1640 x)
    (h9 : 0 ≤ form1732 x)
    : False := by
  unfold form1685 form883 form627 form524 form522 form179 form1540 form1562 form1640 form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 316 would falsify these necessary sign disjuncts. -/
theorem conflict316 (x : Fin 35 → ℝ)
    (h0 : form1685 x < 0)
    (h1 : 0 < form627 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form179 x)
    (h5 : form883 x ≤ 0)
    (h6 : form1540 x ≤ 0)
    (h7 : 0 ≤ form1562 x)
    (h8 : 0 ≤ form1640 x)
    (h9 : 0 ≤ form1732 x)
    : False := by
  unfold form1685 form627 form524 form522 form179 form883 form1540 form1562 form1640 form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 317 would falsify these necessary sign disjuncts. -/
theorem conflict317 (x : Fin 35 → ℝ)
    (h0 : form1685 x < 0)
    (h1 : 0 < form524 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form465 x)
    (h4 : form404 x < 0)
    (h5 : 0 < form259 x)
    (h6 : 0 ≤ form1562 x)
    (h7 : 0 ≤ form1640 x)
    (h8 : form1644 x ≤ 0)
    (h9 : 0 ≤ form1772 x)
    : False := by
  unfold form1685 form524 form522 form465 form404 form259 form1562 form1640 form1644 form1772 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 3 * h1 + 2 * h2 + 1 * h3 + 2 * h4 + 2 * h5 + 2 * h6 + 2 * h7 + 2 * h8 + 2 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 318 would falsify these necessary sign disjuncts. -/
theorem conflict318 (x : Fin 35 → ℝ)
    (h0 : 0 < form1684 x)
    (h1 : 0 < form1596 x)
    (h2 : 0 < form1554 x)
    (h3 : 0 < form620 x)
    (h4 : 0 < form615 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form510 x)
    (h7 : form116 x < 0)
    (h8 : form1260 x ≤ 0)
    (h9 : form1290 x ≤ 0)
    : False := by
  unfold form1684 form1596 form1554 form620 form615 form524 form510 form116 form1260 form1290 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 319 would falsify these necessary sign disjuncts. -/
theorem conflict319 (x : Fin 35 → ℝ)
    (h0 : 0 < form1684 x)
    (h1 : 0 < form1321 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form515 x)
    (h5 : 0 < form465 x)
    (h6 : 0 < form252 x)
    (h7 : 0 < form181 x)
    (h8 : form1548 x ≤ 0)
    (h9 : form1685 x ≤ 0)
    : False := by
  unfold form1684 form1321 form524 form522 form515 form465 form252 form181 form1548 form1685 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 320 would falsify these necessary sign disjuncts. -/
theorem conflict320 (x : Fin 35 → ℝ)
    (h0 : 0 < form1684 x)
    (h1 : form824 x < 0)
    (h2 : 0 < form627 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form179 x)
    (h6 : form1260 x ≤ 0)
    (h7 : 0 ≤ form1424 x)
    (h8 : 0 ≤ form1440 x)
    (h9 : form1685 x ≤ 0)
    : False := by
  unfold form1684 form824 form627 form524 form522 form179 form1260 form1424 form1440 form1685 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 2 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 321 would falsify these necessary sign disjuncts. -/
theorem conflict321 (x : Fin 35 → ℝ)
    (h0 : form1677 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form252 x)
    (h8 : form80 x < 0)
    (h9 : form78 x < 0)
    : False := by
  unfold form1677 form731 form729 form719 form717 form524 form522 form252 form80 form78 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 322 would falsify these necessary sign disjuncts. -/
theorem conflict322 (x : Fin 35 → ℝ)
    (h0 : form1565 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form252 x)
    (h6 : 0 < form181 x)
    (h7 : 0 < form179 x)
    (h8 : 0 < form176 x)
    (h9 : form78 x < 0)
    : False := by
  unfold form1565 form731 form729 form717 form522 form252 form181 form179 form176 form78 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 323 would falsify these necessary sign disjuncts. -/
theorem conflict323 (x : Fin 35 → ℝ)
    (h0 : form1470 x < 0)
    (h1 : 0 < form524 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form519 x)
    (h4 : 0 < form515 x)
    (h5 : 0 < form471 x)
    (h6 : 0 < form465 x)
    (h7 : 0 < form252 x)
    (h8 : 0 < form181 x)
    (h9 : 0 < form179 x)
    : False := by
  unfold form1470 form524 form522 form519 form515 form471 form465 form252 form181 form179 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 324 would falsify these necessary sign disjuncts. -/
theorem conflict324 (x : Fin 35 → ℝ)
    (h0 : form1445 x < 0)
    (h1 : 0 < form629 x)
    (h2 : 0 < form627 x)
    (h3 : 0 < form624 x)
    (h4 : 0 < form620 x)
    (h5 : 0 < form615 x)
    (h6 : 0 < form471 x)
    (h7 : 0 < form252 x)
    (h8 : 0 < form181 x)
    (h9 : 0 < form179 x)
    : False := by
  unfold form1445 form629 form627 form624 form620 form615 form471 form252 form181 form179 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 325 would falsify these necessary sign disjuncts. -/
theorem conflict325 (x : Fin 35 → ℝ)
    (h0 : form1436 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form629 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form519 x)
    (h6 : 0 < form465 x)
    (h7 : 0 < form181 x)
    (h8 : 0 ≤ form1250 x)
    (h9 : form1321 x ≤ 0)
    : False := by
  unfold form1436 form719 form629 form524 form522 form519 form465 form181 form1250 form1321 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 326 would falsify these necessary sign disjuncts. -/
theorem conflict326 (x : Fin 35 → ℝ)
    (h0 : form1191 x < 0)
    (h1 : 0 < form629 x)
    (h2 : 0 < form627 x)
    (h3 : 0 < form624 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form519 x)
    (h7 : 0 < form471 x)
    (h8 : 0 < form465 x)
    (h9 : form80 x < 0)
    : False := by
  unfold form1191 form629 form627 form624 form524 form522 form519 form471 form465 form80 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 327 would falsify these necessary sign disjuncts. -/
theorem conflict327 (x : Fin 35 → ℝ)
    (h0 : form1143 x < 0)
    (h1 : 0 < form629 x)
    (h2 : 0 < form627 x)
    (h3 : 0 < form624 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form519 x)
    (h7 : 0 < form471 x)
    (h8 : 0 < form465 x)
    (h9 : form78 x < 0)
    : False := by
  unfold form1143 form629 form627 form624 form524 form522 form519 form471 form465 form78 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 328 would falsify these necessary sign disjuncts. -/
theorem conflict328 (x : Fin 35 → ℝ)
    (h0 : form1041 x < 0)
    (h1 : 0 < form629 x)
    (h2 : 0 < form627 x)
    (h3 : 0 < form624 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form519 x)
    (h7 : 0 < form471 x)
    (h8 : 0 < form465 x)
    (h9 : form116 x < 0)
    : False := by
  unfold form1041 form629 form627 form624 form524 form522 form519 form471 form465 form116 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 329 would falsify these necessary sign disjuncts. -/
theorem conflict329 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form465 x)
    (h7 : form80 x < 0)
    (h8 : form78 x < 0)
    (h9 : form1177 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form524 form522 form465 form80 form78 form1177 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 330 would falsify these necessary sign disjuncts. -/
theorem conflict330 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form252 x)
    (h7 : form80 x < 0)
    (h8 : form78 x < 0)
    (h9 : form1677 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form524 form522 form252 form80 form78 form1677 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 331 would falsify these necessary sign disjuncts. -/
theorem conflict331 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form519 x)
    (h6 : 0 < form465 x)
    (h7 : form116 x < 0)
    (h8 : form78 x < 0)
    (h9 : form1090 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form522 form519 form465 form116 form78 form1090 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 332 would falsify these necessary sign disjuncts. -/
theorem conflict332 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form717 x)
    (h3 : 0 < form627 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form471 x)
    (h6 : 0 < form252 x)
    (h7 : 0 < form181 x)
    (h8 : form78 x < 0)
    (h9 : form1454 x ≤ 0)
    : False := by
  unfold form731 form729 form717 form627 form522 form471 form252 form181 form78 form1454 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 333 would falsify these necessary sign disjuncts. -/
theorem conflict333 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form717 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form519 x)
    (h6 : 0 < form465 x)
    (h7 : form1260 x ≤ 0)
    (h8 : form1321 x ≤ 0)
    (h9 : 0 ≤ form1400 x)
    : False := by
  unfold form731 form729 form717 form524 form522 form519 form465 form1260 form1321 form1400 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 334 would falsify these necessary sign disjuncts. -/
theorem conflict334 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form717 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form519 x)
    (h6 : 0 < form465 x)
    (h7 : form1260 x ≤ 0)
    (h8 : form1345 x ≤ 0)
    (h9 : 0 ≤ form1400 x)
    : False := by
  unfold form731 form729 form717 form524 form522 form519 form465 form1260 form1345 form1400 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 335 would falsify these necessary sign disjuncts. -/
theorem conflict335 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form717 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form519 x)
    (h6 : form134 x < 0)
    (h7 : form1260 x ≤ 0)
    (h8 : form1321 x ≤ 0)
    (h9 : 0 ≤ form1487 x)
    : False := by
  unfold form731 form729 form717 form524 form522 form519 form134 form1260 form1321 form1487 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 336 would falsify these necessary sign disjuncts. -/
theorem conflict336 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form717 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form252 x)
    (h5 : 0 < form181 x)
    (h6 : 0 < form179 x)
    (h7 : 0 < form176 x)
    (h8 : form78 x < 0)
    (h9 : form1565 x ≤ 0)
    : False := by
  unfold form731 form729 form717 form522 form252 form181 form179 form176 form78 form1565 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 337 would falsify these necessary sign disjuncts. -/
theorem conflict337 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form717 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form252 x)
    (h5 : 0 < form181 x)
    (h6 : 0 < form179 x)
    (h7 : form78 x < 0)
    (h8 : 0 ≤ form1400 x)
    (h9 : form1708 x ≤ 0)
    : False := by
  unfold form731 form729 form717 form522 form252 form181 form179 form78 form1400 form1708 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 338 would falsify these necessary sign disjuncts. -/
theorem conflict338 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form629 x)
    (h3 : 0 < form627 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 ≤ form976 x)
    (h7 : 0 ≤ form1424 x)
    (h8 : form1540 x ≤ 0)
    (h9 : form1585 x ≤ 0)
    : False := by
  unfold form731 form729 form629 form627 form524 form522 form976 form1424 form1540 form1585 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 339 would falsify these necessary sign disjuncts. -/
theorem conflict339 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form629 x)
    (h2 : 0 < form627 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form181 x)
    (h5 : form80 x < 0)
    (h6 : 0 ≤ form1226 x)
    (h7 : 0 ≤ form1298 x)
    (h8 : form1562 x ≤ 0)
    (h9 : form1585 x ≤ 0)
    : False := by
  unfold form719 form629 form627 form524 form181 form80 form1226 form1298 form1562 form1585 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 340 would falsify these necessary sign disjuncts. -/
theorem conflict340 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form629 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form471 x)
    (h4 : 0 < form252 x)
    (h5 : 0 < form181 x)
    (h6 : 0 < form179 x)
    (h7 : form80 x < 0)
    (h8 : 0 ≤ form1514 x)
    (h9 : form1708 x ≤ 0)
    : False := by
  unfold form719 form629 form524 form471 form252 form181 form179 form80 form1514 form1708 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 341 would falsify these necessary sign disjuncts. -/
theorem conflict341 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form629 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form252 x)
    (h4 : 0 < form181 x)
    (h5 : 0 < form179 x)
    (h6 : 0 < form176 x)
    (h7 : form80 x < 0)
    (h8 : 0 ≤ form1226 x)
    (h9 : form1692 x ≤ 0)
    : False := by
  unfold form719 form629 form524 form252 form181 form179 form176 form80 form1226 form1692 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 342 would falsify these necessary sign disjuncts. -/
theorem conflict342 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form524 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form519 x)
    (h4 : 0 < form465 x)
    (h5 : form404 x < 0)
    (h6 : form116 x < 0)
    (h7 : form1260 x ≤ 0)
    (h8 : 0 ≤ form1372 x)
    (h9 : 0 ≤ form1463 x)
    : False := by
  unfold form719 form524 form522 form519 form465 form404 form116 form1260 form1372 form1463 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 343 would falsify these necessary sign disjuncts. -/
theorem conflict343 (x : Fin 35 → ℝ)
    (h0 : 0 < form629 x)
    (h1 : 0 < form627 x)
    (h2 : 0 < form624 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form519 x)
    (h6 : 0 < form471 x)
    (h7 : 0 < form465 x)
    (h8 : form116 x < 0)
    (h9 : form1041 x ≤ 0)
    : False := by
  unfold form629 form627 form624 form524 form522 form519 form471 form465 form116 form1041 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 344 would falsify these necessary sign disjuncts. -/
theorem conflict344 (x : Fin 35 → ℝ)
    (h0 : 0 < form629 x)
    (h1 : 0 < form627 x)
    (h2 : 0 < form624 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form519 x)
    (h6 : 0 < form471 x)
    (h7 : 0 < form465 x)
    (h8 : form80 x < 0)
    (h9 : form1191 x ≤ 0)
    : False := by
  unfold form629 form627 form624 form524 form522 form519 form471 form465 form80 form1191 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 345 would falsify these necessary sign disjuncts. -/
theorem conflict345 (x : Fin 35 → ℝ)
    (h0 : 0 < form629 x)
    (h1 : 0 < form627 x)
    (h2 : 0 < form624 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form519 x)
    (h6 : 0 < form471 x)
    (h7 : 0 < form465 x)
    (h8 : form78 x < 0)
    (h9 : form1143 x ≤ 0)
    : False := by
  unfold form629 form627 form624 form524 form522 form519 form471 form465 form78 form1143 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 346 would falsify these necessary sign disjuncts. -/
theorem conflict346 (x : Fin 35 → ℝ)
    (h0 : 0 < form629 x)
    (h1 : 0 < form627 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form471 x)
    (h5 : 0 < form465 x)
    (h6 : form404 x < 0)
    (h7 : 0 ≤ form1372 x)
    (h8 : 0 ≤ form1400 x)
    (h9 : form1540 x ≤ 0)
    : False := by
  unfold form629 form627 form524 form522 form471 form465 form404 form1372 form1400 form1540 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 347 would falsify these necessary sign disjuncts. -/
theorem conflict347 (x : Fin 35 → ℝ)
    (h0 : 0 < form629 x)
    (h1 : 0 < form624 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form519 x)
    (h5 : 0 < form465 x)
    (h6 : form80 x < 0)
    (h7 : form1298 x ≤ 0)
    (h8 : form1524 x ≤ 0)
    (h9 : 0 ≤ form1612 x)
    : False := by
  unfold form629 form624 form524 form522 form519 form465 form80 form1298 form1524 form1612 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 348 would falsify these necessary sign disjuncts. -/
theorem conflict348 (x : Fin 35 → ℝ)
    (h0 : 0 < form627 x)
    (h1 : 0 < form624 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form181 x)
    (h4 : form80 x < 0)
    (h5 : 0 ≤ form1226 x)
    (h6 : 0 ≤ form1540 x)
    (h7 : form1585 x ≤ 0)
    (h8 : form1596 x ≤ 0)
    (h9 : form1738 x ≤ 0)
    : False := by
  unfold form627 form624 form524 form181 form80 form1226 form1540 form1585 form1596 form1738 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 349 would falsify these necessary sign disjuncts. -/
theorem conflict349 (x : Fin 35 → ℝ)
    (h0 : 0 < form524 x)
    (h1 : 0 < form522 x)
    (h2 : 0 < form519 x)
    (h3 : 0 < form515 x)
    (h4 : 0 < form471 x)
    (h5 : 0 < form465 x)
    (h6 : 0 < form252 x)
    (h7 : 0 < form181 x)
    (h8 : 0 < form179 x)
    (h9 : form1470 x ≤ 0)
    : False := by
  unfold form524 form522 form519 form515 form471 form465 form252 form181 form179 form1470 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 350 would falsify these necessary sign disjuncts. -/
theorem conflict350 (x : Fin 35 → ℝ)
    (h0 : 0 < form524 x)
    (h1 : 0 < form522 x)
    (h2 : 0 < form519 x)
    (h3 : 0 < form515 x)
    (h4 : 0 < form465 x)
    (h5 : 0 < form252 x)
    (h6 : 0 < form181 x)
    (h7 : 0 < form179 x)
    (h8 : 0 ≤ form1321 x)
    (h9 : form1532 x ≤ 0)
    : False := by
  unfold form524 form522 form519 form515 form465 form252 form181 form179 form1321 form1532 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 351 would falsify these necessary sign disjuncts. -/
theorem conflict351 (x : Fin 35 → ℝ)
    (h0 : form1738 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form627 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : form1260 x ≤ 0)
    (h8 : form1400 x ≤ 0)
    (h9 : 0 ≤ form1487 x)
    (h10 : 0 ≤ form1706 x)
    : False := by
  unfold form1738 form731 form729 form717 form627 form524 form522 form1260 form1400 form1487 form1706 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 352 would falsify these necessary sign disjuncts. -/
theorem conflict352 (x : Fin 35 → ℝ)
    (h0 : form1686 x < 0)
    (h1 : 0 < form1684 x)
    (h2 : 0 < form1554 x)
    (h3 : 0 < form620 x)
    (h4 : 0 < form615 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form510 x)
    (h7 : form116 x < 0)
    (h8 : form1260 x ≤ 0)
    (h9 : form1290 x ≤ 0)
    (h10 : 0 ≤ form1540 x)
    : False := by
  unfold form1686 form1684 form1554 form620 form615 form524 form510 form116 form1260 form1290 form1540 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 353 would falsify these necessary sign disjuncts. -/
theorem conflict353 (x : Fin 35 → ℝ)
    (h0 : form1686 x < 0)
    (h1 : 0 < form1684 x)
    (h2 : 0 < form620 x)
    (h3 : 0 < form615 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form510 x)
    (h6 : form116 x < 0)
    (h7 : form1260 x ≤ 0)
    (h8 : form1290 x ≤ 0)
    (h9 : 0 ≤ form1540 x)
    (h10 : 0 ≤ form1554 x)
    : False := by
  unfold form1686 form1684 form620 form615 form524 form510 form116 form1260 form1290 form1540 form1554 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 354 would falsify these necessary sign disjuncts. -/
theorem conflict354 (x : Fin 35 → ℝ)
    (h0 : 0 < form1684 x)
    (h1 : 0 < form1321 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form515 x)
    (h5 : 0 < form465 x)
    (h6 : 0 < form252 x)
    (h7 : 0 < form181 x)
    (h8 : 0 < form179 x)
    (h9 : form1532 x ≤ 0)
    (h10 : form1685 x ≤ 0)
    : False := by
  unfold form1684 form1321 form524 form522 form515 form465 form252 form181 form179 form1532 form1685 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 355 would falsify these necessary sign disjuncts. -/
theorem conflict355 (x : Fin 35 → ℝ)
    (h0 : 0 < form1684 x)
    (h1 : 0 < form719 x)
    (h2 : 0 < form629 x)
    (h3 : 0 < form627 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form471 x)
    (h7 : 0 < form465 x)
    (h8 : form78 x < 0)
    (h9 : 0 ≤ form1372 x)
    (h10 : form1556 x ≤ 0)
    : False := by
  unfold form1684 form719 form629 form627 form524 form522 form471 form465 form78 form1372 form1556 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 2 * h3 + 2 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 2 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 356 would falsify these necessary sign disjuncts. -/
theorem conflict356 (x : Fin 35 → ℝ)
    (h0 : 0 < form1684 x)
    (h1 : 0 < form524 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form515 x)
    (h4 : 0 < form471 x)
    (h5 : 0 < form465 x)
    (h6 : 0 < form252 x)
    (h7 : 0 < form181 x)
    (h8 : form1548 x ≤ 0)
    (h9 : 0 ≤ form1585 x)
    (h10 : form1685 x ≤ 0)
    : False := by
  unfold form1684 form524 form522 form515 form471 form465 form252 form181 form1548 form1585 form1685 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 357 would falsify these necessary sign disjuncts. -/
theorem conflict357 (x : Fin 35 → ℝ)
    (h0 : form1629 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form519 x)
    (h7 : 0 < form252 x)
    (h8 : 0 < form181 x)
    (h9 : form116 x < 0)
    (h10 : form78 x < 0)
    : False := by
  unfold form1629 form731 form729 form719 form717 form522 form519 form252 form181 form116 form78 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 358 would falsify these necessary sign disjuncts. -/
theorem conflict358 (x : Fin 35 → ℝ)
    (h0 : 0 < form1548 x)
    (h1 : 0 < form629 x)
    (h2 : 0 < form627 x)
    (h3 : 0 < form624 x)
    (h4 : 0 < form620 x)
    (h5 : 0 < form615 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form510 x)
    (h8 : 0 < form471 x)
    (h9 : 0 < form179 x)
    (h10 : form1268 x ≤ 0)
    : False := by
  unfold form1548 form629 form627 form624 form620 form615 form522 form510 form471 form179 form1268 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 359 would falsify these necessary sign disjuncts. -/
theorem conflict359 (x : Fin 35 → ℝ)
    (h0 : form1406 x < 0)
    (h1 : 0 < form524 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form519 x)
    (h4 : 0 < form515 x)
    (h5 : 0 < form471 x)
    (h6 : 0 < form465 x)
    (h7 : 0 < form252 x)
    (h8 : 0 < form181 x)
    (h9 : 0 < form179 x)
    (h10 : 0 < form176 x)
    : False := by
  unfold form1406 form524 form522 form519 form515 form471 form465 form252 form181 form179 form176 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 360 would falsify these necessary sign disjuncts. -/
theorem conflict360 (x : Fin 35 → ℝ)
    (h0 : form1381 x < 0)
    (h1 : 0 < form629 x)
    (h2 : 0 < form627 x)
    (h3 : 0 < form624 x)
    (h4 : 0 < form620 x)
    (h5 : 0 < form615 x)
    (h6 : 0 < form471 x)
    (h7 : 0 < form252 x)
    (h8 : 0 < form181 x)
    (h9 : 0 < form179 x)
    (h10 : 0 < form176 x)
    : False := by
  unfold form1381 form629 form627 form624 form620 form615 form471 form252 form181 form179 form176 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 361 would falsify these necessary sign disjuncts. -/
theorem conflict361 (x : Fin 35 → ℝ)
    (h0 : 0 < form1260 x)
    (h1 : 0 < form1006 x)
    (h2 : 0 < form881 x)
    (h3 : 0 < form471 x)
    (h4 : 0 < form465 x)
    (h5 : 0 < form181 x)
    (h6 : form1250 x ≤ 0)
    (h7 : form1540 x ≤ 0)
    (h8 : 0 ≤ form1686 x)
    (h9 : 0 ≤ form1730 x)
    (h10 : form1772 x ≤ 0)
    : False := by
  unfold form1260 form1006 form881 form471 form465 form181 form1250 form1540 form1686 form1730 form1772 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 362 would falsify these necessary sign disjuncts. -/
theorem conflict362 (x : Fin 35 → ℝ)
    (h0 : 0 < form1260 x)
    (h1 : 0 < form719 x)
    (h2 : 0 < form629 x)
    (h3 : 0 < form627 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form181 x)
    (h6 : form80 x < 0)
    (h7 : 0 ≤ form1226 x)
    (h8 : form1540 x ≤ 0)
    (h9 : form1585 x ≤ 0)
    (h10 : 0 ≤ form1685 x)
    : False := by
  unfold form1260 form719 form629 form627 form524 form181 form80 form1226 form1540 form1585 form1685 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 363 would falsify these necessary sign disjuncts. -/
theorem conflict363 (x : Fin 35 → ℝ)
    (h0 : 0 < form1260 x)
    (h1 : 0 < form719 x)
    (h2 : 0 < form629 x)
    (h3 : 0 < form627 x)
    (h4 : 0 < form515 x)
    (h5 : 0 < form471 x)
    (h6 : form1400 x ≤ 0)
    (h7 : 0 ≤ form1487 x)
    (h8 : form1540 x ≤ 0)
    (h9 : form1554 x ≤ 0)
    (h10 : 0 ≤ form1730 x)
    : False := by
  unfold form1260 form719 form629 form627 form515 form471 form1400 form1487 form1540 form1554 form1730 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 364 would falsify these necessary sign disjuncts. -/
theorem conflict364 (x : Fin 35 → ℝ)
    (h0 : form1167 x < 0)
    (h1 : 0 < form629 x)
    (h2 : 0 < form627 x)
    (h3 : 0 < form624 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form519 x)
    (h7 : 0 < form471 x)
    (h8 : 0 < form465 x)
    (h9 : form80 x < 0)
    (h10 : form78 x < 0)
    : False := by
  unfold form1167 form629 form627 form624 form524 form522 form519 form471 form465 form80 form78 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 365 would falsify these necessary sign disjuncts. -/
theorem conflict365 (x : Fin 35 → ℝ)
    (h0 : form1080 x < 0)
    (h1 : 0 < form629 x)
    (h2 : 0 < form627 x)
    (h3 : 0 < form624 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form519 x)
    (h7 : 0 < form471 x)
    (h8 : 0 < form465 x)
    (h9 : form116 x < 0)
    (h10 : form78 x < 0)
    : False := by
  unfold form1080 form629 form627 form624 form524 form522 form519 form471 form465 form116 form78 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 366 would falsify these necessary sign disjuncts. -/
theorem conflict366 (x : Fin 35 → ℝ)
    (h0 : 0 < form965 x)
    (h1 : 0 < form734 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form629 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form181 x)
    (h7 : 0 < form179 x)
    (h8 : form80 x < 0)
    (h9 : 0 ≤ form1226 x)
    (h10 : form1708 x ≤ 0)
    : False := by
  unfold form965 form734 form731 form719 form629 form524 form181 form179 form80 form1226 form1708 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 3 * h5 + 2 * h6 + 1 * h7 + 3 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 367 would falsify these necessary sign disjuncts. -/
theorem conflict367 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form629 x)
    (h5 : 0 < form627 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : 0 ≤ form1298 x)
    (h9 : form1540 x ≤ 0)
    (h10 : 0 ≤ form1706 x)
    : False := by
  unfold form731 form729 form719 form717 form629 form627 form524 form522 form1298 form1540 form1706 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 368 would falsify these necessary sign disjuncts. -/
theorem conflict368 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form629 x)
    (h5 : 0 < form627 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : 0 ≤ form1487 x)
    (h9 : form1540 x ≤ 0)
    (h10 : form1585 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form629 form627 form524 form522 form1487 form1540 form1585 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 369 would falsify these necessary sign disjuncts. -/
theorem conflict369 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form519 x)
    (h6 : 0 < form252 x)
    (h7 : 0 < form181 x)
    (h8 : form116 x < 0)
    (h9 : form78 x < 0)
    (h10 : form1629 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form522 form519 form252 form181 form116 form78 form1629 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 370 would falsify these necessary sign disjuncts. -/
theorem conflict370 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form519 x)
    (h5 : 0 < form252 x)
    (h6 : form116 x < 0)
    (h7 : 0 < form61 x)
    (h8 : form1260 x ≤ 0)
    (h9 : 0 ≤ form1487 x)
    (h10 : form1708 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form519 form252 form116 form61 form1260 form1487 form1708 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 371 would falsify these necessary sign disjuncts. -/
theorem conflict371 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form629 x)
    (h4 : 0 < form519 x)
    (h5 : 0 < form252 x)
    (h6 : form116 x < 0)
    (h7 : 0 ≤ form945 x)
    (h8 : form1686 x ≤ 0)
    (h9 : 0 ≤ form1738 x)
    (h10 : form1756 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form629 form519 form252 form116 form945 form1686 form1738 form1756 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 372 would falsify these necessary sign disjuncts. -/
theorem conflict372 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form717 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form252 x)
    (h5 : 0 < form181 x)
    (h6 : 0 < form179 x)
    (h7 : 0 < form176 x)
    (h8 : form78 x < 0)
    (h9 : 0 ≤ form1400 x)
    (h10 : form1692 x ≤ 0)
    : False := by
  unfold form731 form729 form717 form522 form252 form181 form179 form176 form78 form1400 form1692 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 373 would falsify these necessary sign disjuncts. -/
theorem conflict373 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form629 x)
    (h3 : 0 < form627 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form465 x)
    (h7 : 0 ≤ form976 x)
    (h8 : 0 ≤ form1400 x)
    (h9 : form1540 x ≤ 0)
    (h10 : form1585 x ≤ 0)
    : False := by
  unfold form731 form729 form629 form627 form524 form522 form465 form976 form1400 form1540 form1585 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 374 would falsify these necessary sign disjuncts. -/
theorem conflict374 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form627 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form519 x)
    (h5 : 0 < form465 x)
    (h6 : 0 < form179 x)
    (h7 : form119 x < 0)
    (h8 : form1260 x ≤ 0)
    (h9 : 0 ≤ form1538 x)
    (h10 : form1554 x ≤ 0)
    : False := by
  unfold form731 form627 form524 form522 form519 form465 form179 form119 form1260 form1538 form1554 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 3 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 375 would falsify these necessary sign disjuncts. -/
theorem conflict375 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form627 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form519 x)
    (h5 : 0 < form465 x)
    (h6 : 0 < form179 x)
    (h7 : form119 x < 0)
    (h8 : form1260 x ≤ 0)
    (h9 : form1588 x ≤ 0)
    (h10 : 0 ≤ form1644 x)
    : False := by
  unfold form731 form627 form524 form522 form519 form465 form179 form119 form1260 form1588 form1644 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 3 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 376 would falsify these necessary sign disjuncts. -/
theorem conflict376 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form629 x)
    (h2 : 0 < form627 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form471 x)
    (h6 : 0 ≤ form1260 x)
    (h7 : 0 ≤ form1298 x)
    (h8 : form1540 x ≤ 0)
    (h9 : form1596 x ≤ 0)
    (h10 : 0 ≤ form1748 x)
    : False := by
  unfold form719 form629 form627 form524 form522 form471 form1260 form1298 form1540 form1596 form1748 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 377 would falsify these necessary sign disjuncts. -/
theorem conflict377 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form629 x)
    (h2 : 0 < form627 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form471 x)
    (h6 : 0 ≤ form1260 x)
    (h7 : 0 ≤ form1298 x)
    (h8 : form1540 x ≤ 0)
    (h9 : 0 ≤ form1685 x)
    (h10 : 0 ≤ form1764 x)
    : False := by
  unfold form719 form629 form627 form524 form522 form471 form1260 form1298 form1540 form1685 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 3 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 2 * h6 + 1 * h7 + 3 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 378 would falsify these necessary sign disjuncts. -/
theorem conflict378 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form629 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form519 x)
    (h5 : 0 < form181 x)
    (h6 : 0 < form179 x)
    (h7 : 0 < form176 x)
    (h8 : form80 x < 0)
    (h9 : form1516 x ≤ 0)
    (h10 : 0 ≤ form1554 x)
    : False := by
  unfold form719 form629 form524 form522 form519 form181 form179 form176 form80 form1516 form1554 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 3 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 379 would falsify these necessary sign disjuncts. -/
theorem conflict379 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form629 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form471 x)
    (h4 : 0 < form252 x)
    (h5 : 0 < form181 x)
    (h6 : 0 < form179 x)
    (h7 : 0 < form176 x)
    (h8 : form80 x < 0)
    (h9 : 0 ≤ form1514 x)
    (h10 : form1692 x ≤ 0)
    : False := by
  unfold form719 form629 form524 form471 form252 form181 form179 form176 form80 form1514 form1692 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 380 would falsify these necessary sign disjuncts. -/
theorem conflict380 (x : Fin 35 → ℝ)
    (h0 : 0 < form629 x)
    (h1 : 0 < form627 x)
    (h2 : 0 < form624 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form519 x)
    (h6 : 0 < form471 x)
    (h7 : 0 < form465 x)
    (h8 : form116 x < 0)
    (h9 : form78 x < 0)
    (h10 : form1080 x ≤ 0)
    : False := by
  unfold form629 form627 form624 form524 form522 form519 form471 form465 form116 form78 form1080 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 381 would falsify these necessary sign disjuncts. -/
theorem conflict381 (x : Fin 35 → ℝ)
    (h0 : 0 < form629 x)
    (h1 : 0 < form627 x)
    (h2 : 0 < form624 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form519 x)
    (h6 : 0 < form471 x)
    (h7 : 0 < form465 x)
    (h8 : form80 x < 0)
    (h9 : form78 x < 0)
    (h10 : form1167 x ≤ 0)
    : False := by
  unfold form629 form627 form624 form524 form522 form519 form471 form465 form80 form78 form1167 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 382 would falsify these necessary sign disjuncts. -/
theorem conflict382 (x : Fin 35 → ℝ)
    (h0 : 0 < form629 x)
    (h1 : 0 < form627 x)
    (h2 : 0 < form620 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : form404 x < 0)
    (h6 : 0 ≤ form958 x)
    (h7 : 0 ≤ form1250 x)
    (h8 : 0 ≤ form1463 x)
    (h9 : form1686 x ≤ 0)
    (h10 : form1730 x ≤ 0)
    : False := by
  unfold form629 form627 form620 form524 form522 form404 form958 form1250 form1463 form1686 form1730 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 383 would falsify these necessary sign disjuncts. -/
theorem conflict383 (x : Fin 35 → ℝ)
    (h0 : 0 < form524 x)
    (h1 : 0 < form522 x)
    (h2 : 0 < form519 x)
    (h3 : 0 < form515 x)
    (h4 : 0 < form471 x)
    (h5 : 0 < form465 x)
    (h6 : 0 < form252 x)
    (h7 : 0 < form181 x)
    (h8 : 0 < form179 x)
    (h9 : 0 < form176 x)
    (h10 : form1406 x ≤ 0)
    : False := by
  unfold form524 form522 form519 form515 form471 form465 form252 form181 form179 form176 form1406 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 384 would falsify these necessary sign disjuncts. -/
theorem conflict384 (x : Fin 35 → ℝ)
    (h0 : 0 < form524 x)
    (h1 : 0 < form522 x)
    (h2 : 0 < form519 x)
    (h3 : 0 < form515 x)
    (h4 : 0 < form471 x)
    (h5 : 0 < form465 x)
    (h6 : 0 < form252 x)
    (h7 : 0 < form181 x)
    (h8 : 0 < form179 x)
    (h9 : 0 ≤ form1514 x)
    (h10 : form1604 x ≤ 0)
    : False := by
  unfold form524 form522 form519 form515 form471 form465 form252 form181 form179 form1514 form1604 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 385 would falsify these necessary sign disjuncts. -/
theorem conflict385 (x : Fin 35 → ℝ)
    (h0 : 0 < form1764 x)
    (h1 : 0 < form1260 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form629 x)
    (h4 : 0 < form627 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form519 x)
    (h8 : 0 < form471 x)
    (h9 : 0 < form465 x)
    (h10 : form1540 x ≤ 0)
    (h11 : 0 ≤ form1685 x)
    : False := by
  unfold form1764 form1260 form719 form629 form627 form524 form522 form519 form471 form465 form1540 form1685 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 386 would falsify these necessary sign disjuncts. -/
theorem conflict386 (x : Fin 35 → ℝ)
    (h0 : 0 < form1748 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form629 x)
    (h5 : 0 < form252 x)
    (h6 : 0 < form179 x)
    (h7 : 0 ≤ form1400 x)
    (h8 : form1686 x ≤ 0)
    (h9 : form1700 x ≤ 0)
    (h10 : 0 ≤ form1738 x)
    (h11 : form1756 x ≤ 0)
    : False := by
  unfold form1748 form731 form729 form717 form629 form252 form179 form1400 form1686 form1700 form1738 form1756 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 387 would falsify these necessary sign disjuncts. -/
theorem conflict387 (x : Fin 35 → ℝ)
    (h0 : form1687 x < 0)
    (h1 : 0 < form1685 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form714 x)
    (h5 : 0 < form629 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form181 x)
    (h8 : form80 x < 0)
    (h9 : 0 ≤ form1686 x)
    (h10 : form1692 x ≤ 0)
    (h11 : 0 ≤ form1756 x)
    : False := by
  unfold form1687 form1685 form719 form717 form714 form629 form524 form181 form80 form1686 form1692 form1756 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 2 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 388 would falsify these necessary sign disjuncts. -/
theorem conflict388 (x : Fin 35 → ℝ)
    (h0 : form1687 x < 0)
    (h1 : 0 < form1006 x)
    (h2 : 0 < form627 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form471 x)
    (h5 : 0 < form214 x)
    (h6 : form78 x < 0)
    (h7 : 0 ≤ form1260 x)
    (h8 : 0 ≤ form1463 x)
    (h9 : form1540 x ≤ 0)
    (h10 : 0 ≤ form1686 x)
    (h11 : form1740 x ≤ 0)
    : False := by
  unfold form1687 form1006 form627 form522 form471 form214 form78 form1260 form1463 form1540 form1686 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 389 would falsify these necessary sign disjuncts. -/
theorem conflict389 (x : Fin 35 → ℝ)
    (h0 : form1686 x < 0)
    (h1 : 0 < form1260 x)
    (h2 : 0 < form629 x)
    (h3 : 0 < form627 x)
    (h4 : 0 < form515 x)
    (h5 : 0 < form471 x)
    (h6 : 0 < form465 x)
    (h7 : form404 x < 0)
    (h8 : 0 ≤ form1487 x)
    (h9 : form1554 x ≤ 0)
    (h10 : form1700 x ≤ 0)
    (h11 : 0 ≤ form1730 x)
    : False := by
  unfold form1686 form1260 form629 form627 form515 form471 form465 form404 form1487 form1554 form1700 form1730 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 2 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 390 would falsify these necessary sign disjuncts. -/
theorem conflict390 (x : Fin 35 → ℝ)
    (h0 : form1686 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form629 x)
    (h4 : 0 < form627 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form471 x)
    (h7 : 0 ≤ form976 x)
    (h8 : 0 ≤ form1266 x)
    (h9 : form1292 x ≤ 0)
    (h10 : 0 ≤ form1685 x)
    (h11 : form1700 x ≤ 0)
    : False := by
  unfold form1686 form731 form729 form629 form627 form524 form471 form976 form1266 form1292 form1685 form1700 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 391 would falsify these necessary sign disjuncts. -/
theorem conflict391 (x : Fin 35 → ℝ)
    (h0 : form1686 x < 0)
    (h1 : 0 < form629 x)
    (h2 : 0 < form627 x)
    (h3 : 0 < form620 x)
    (h4 : 0 < form615 x)
    (h5 : 0 < form471 x)
    (h6 : 0 < form252 x)
    (h7 : 0 < form220 x)
    (h8 : 0 < form181 x)
    (h9 : form1284 x ≤ 0)
    (h10 : 0 ≤ form1585 x)
    (h11 : 0 ≤ form1685 x)
    : False := by
  unfold form1686 form629 form627 form620 form615 form471 form252 form220 form181 form1284 form1585 form1685 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 392 would falsify these necessary sign disjuncts. -/
theorem conflict392 (x : Fin 35 → ℝ)
    (h0 : form1686 x < 0)
    (h1 : 0 < form629 x)
    (h2 : 0 < form627 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form181 x)
    (h5 : 0 < form179 x)
    (h6 : 0 ≤ form1290 x)
    (h7 : form1292 x ≤ 0)
    (h8 : form1364 x ≤ 0)
    (h9 : 0 ≤ form1540 x)
    (h10 : 0 ≤ form1685 x)
    (h11 : form1700 x ≤ 0)
    : False := by
  unfold form1686 form629 form627 form524 form181 form179 form1290 form1292 form1364 form1540 form1685 form1700 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 393 would falsify these necessary sign disjuncts. -/
theorem conflict393 (x : Fin 35 → ℝ)
    (h0 : 0 < form1685 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form629 x)
    (h6 : 0 < form627 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form519 x)
    (h9 : 0 ≤ form1440 x)
    (h10 : form1540 x ≤ 0)
    (h11 : 0 ≤ form1706 x)
    : False := by
  unfold form1685 form731 form729 form719 form717 form629 form627 form522 form519 form1440 form1540 form1706 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 394 would falsify these necessary sign disjuncts. -/
theorem conflict394 (x : Fin 35 → ℝ)
    (h0 : 0 < form1685 x)
    (h1 : 0 < form719 x)
    (h2 : 0 < form629 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form519 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form465 x)
    (h8 : 0 < form181 x)
    (h9 : form116 x < 0)
    (h10 : form1532 x ≤ 0)
    (h11 : 0 ≤ form1756 x)
    : False := by
  unfold form1685 form719 form629 form524 form522 form519 form515 form465 form181 form116 form1532 form1756 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 3 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 395 would falsify these necessary sign disjuncts. -/
theorem conflict395 (x : Fin 35 → ℝ)
    (h0 : 0 < form1685 x)
    (h1 : 0 < form629 x)
    (h2 : 0 < form627 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form519 x)
    (h5 : 0 < form471 x)
    (h6 : 0 < form181 x)
    (h7 : 0 ≤ form1250 x)
    (h8 : 0 ≤ form1260 x)
    (h9 : form1298 x ≤ 0)
    (h10 : form1321 x ≤ 0)
    (h11 : form1540 x ≤ 0)
    : False := by
  unfold form1685 form629 form627 form522 form519 form471 form181 form1250 form1260 form1298 form1321 form1540 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 396 would falsify these necessary sign disjuncts. -/
theorem conflict396 (x : Fin 35 → ℝ)
    (h0 : 0 < form1684 x)
    (h1 : 0 < form1321 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form515 x)
    (h5 : 0 < form465 x)
    (h6 : 0 < form252 x)
    (h7 : 0 < form181 x)
    (h8 : 0 < form179 x)
    (h9 : 0 < form176 x)
    (h10 : form1516 x ≤ 0)
    (h11 : form1685 x ≤ 0)
    : False := by
  unfold form1684 form1321 form524 form522 form515 form465 form252 form181 form179 form176 form1516 form1685 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 3 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 2 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 397 would falsify these necessary sign disjuncts. -/
theorem conflict397 (x : Fin 35 → ℝ)
    (h0 : 0 < form1684 x)
    (h1 : 0 < form1321 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form515 x)
    (h5 : 0 < form465 x)
    (h6 : 0 < form252 x)
    (h7 : 0 < form181 x)
    (h8 : 0 < form179 x)
    (h9 : 0 < form57 x)
    (h10 : form1516 x ≤ 0)
    (h11 : form1685 x ≤ 0)
    : False := by
  unfold form1684 form1321 form524 form522 form515 form465 form252 form181 form179 form57 form1516 form1685 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 398 would falsify these necessary sign disjuncts. -/
theorem conflict398 (x : Fin 35 → ℝ)
    (h0 : 0 < form1684 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form629 x)
    (h6 : 0 < form627 x)
    (h7 : 0 < form524 x)
    (h8 : 0 < form522 x)
    (h9 : form116 x < 0)
    (h10 : form1540 x ≤ 0)
    (h11 : 0 ≤ form1617 x)
    : False := by
  unfold form1684 form731 form729 form719 form717 form629 form627 form524 form522 form116 form1540 form1617 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 399 would falsify these necessary sign disjuncts. -/
theorem conflict399 (x : Fin 35 → ℝ)
    (h0 : 0 < form1684 x)
    (h1 : 0 < form524 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form515 x)
    (h4 : 0 < form471 x)
    (h5 : 0 < form465 x)
    (h6 : 0 < form252 x)
    (h7 : 0 < form181 x)
    (h8 : 0 < form179 x)
    (h9 : form1532 x ≤ 0)
    (h10 : 0 ≤ form1585 x)
    (h11 : form1685 x ≤ 0)
    : False := by
  unfold form1684 form524 form522 form515 form471 form465 form252 form181 form179 form1532 form1585 form1685 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

#print axioms conflict399
end E827Upper.Hard34293612544
