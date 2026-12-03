module

public import Proof.HardForms34293612544
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace E827Upper.Hard34293612544
set_option maxHeartbeats 0
set_option maxRecDepth 20000

/-- Falsifying clause 700 would falsify these necessary sign disjuncts. -/
theorem conflict700 (x : Fin 35 → ℝ)
    (h0 : 0 < form1260 x)
    (h1 : 0 < form1006 x)
    (h2 : 0 < form881 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form629 x)
    (h5 : 0 < form627 x)
    (h6 : 0 < form620 x)
    (h7 : 0 < form615 x)
    (h8 : 0 < form524 x)
    (h9 : 0 < form515 x)
    (h10 : 0 < form510 x)
    (h11 : 0 < form471 x)
    (h12 : form404 x < 0)
    (h13 : 0 < form252 x)
    (h14 : 0 < form181 x)
    (h15 : 0 < form179 x)
    (h16 : form116 x < 0)
    (h17 : 0 ≤ form1250 x)
    (h18 : form1252 x ≤ 0)
    (h19 : 0 ≤ form1463 x)
    (h20 : 0 ≤ form1540 x)
    (h21 : form1686 x ≤ 0)
    (h22 : form1700 x ≤ 0)
    (h23 : form1756 x ≤ 0)
    : False := by
  unfold form1260 form1006 form881 form719 form629 form627 form620 form615 form524 form515 form510 form471 form404 form252 form181 form179 form116 form1250 form1252 form1463 form1540 form1686 form1700 form1756 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 6 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 21 * h4 + 9 * h5 + 1 * h6 + 1 * h7 + 8 * h8 + 1 * h9 + 1 * h10 + 8 * h11 + 16 * h12 + 8 * h13 + 10 * h14 + 8 * h15 + 7 * h16 + 8 * h17 + 1 * h18 + 15 * h19 + 3 * h20 + 11 * h21 + 10 * h22 + 7 * h23
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 701 would falsify these necessary sign disjuncts. -/
theorem conflict701 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form717 x)
    (h3 : 0 < form629 x)
    (h4 : 0 < form627 x)
    (h5 : 0 < form624 x)
    (h6 : 0 < form620 x)
    (h7 : 0 < form615 x)
    (h8 : 0 < form524 x)
    (h9 : 0 < form522 x)
    (h10 : 0 < form519 x)
    (h11 : 0 < form515 x)
    (h12 : 0 < form510 x)
    (h13 : 0 < form465 x)
    (h14 : 0 < form181 x)
    (h15 : 0 < form179 x)
    (h16 : form80 x < 0)
    (h17 : 0 ≤ form1226 x)
    (h18 : form1348 x ≤ 0)
    (h19 : form1562 x ≤ 0)
    (h20 : form1585 x ≤ 0)
    (h21 : 0 ≤ form1732 x)
    (h22 : form1748 x ≤ 0)
    (h23 : 0 ≤ form1772 x)
    : False := by
  unfold form731 form729 form717 form629 form627 form624 form620 form615 form524 form522 form519 form515 form510 form465 form181 form179 form80 form1226 form1348 form1562 form1585 form1732 form1748 form1772 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 5 * h4 + 4 * h5 + 1 * h6 + 1 * h7 + 5 * h8 + 5 * h9 + 5 * h10 + 1 * h11 + 1 * h12 + 4 * h13 + 3 * h14 + 1 * h15 + 4 * h16 + 3 * h17 + 1 * h18 + 3 * h19 + 3 * h20 + 3 * h21 + 2 * h22 + 1 * h23
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 702 would falsify these necessary sign disjuncts. -/
theorem conflict702 (x : Fin 35 → ℝ)
    (h0 : 0 < form1744 x)
    (h1 : form1688 x < 0)
    (h2 : 0 < form1685 x)
    (h3 : 0 < form1013 x)
    (h4 : form868 x < 0)
    (h5 : 0 < form731 x)
    (h6 : 0 < form729 x)
    (h7 : 0 < form717 x)
    (h8 : 0 < form627 x)
    (h9 : 0 < form620 x)
    (h10 : 0 < form615 x)
    (h11 : 0 < form524 x)
    (h12 : 0 < form519 x)
    (h13 : 0 < form515 x)
    (h14 : 0 < form510 x)
    (h15 : 0 < form471 x)
    (h16 : 0 < form252 x)
    (h17 : 0 < form181 x)
    (h18 : form1292 x ≤ 0)
    (h19 : 0 ≤ form1321 x)
    (h20 : form1364 x ≤ 0)
    (h21 : 0 ≤ form1424 x)
    (h22 : 0 ≤ form1540 x)
    (h23 : form1686 x ≤ 0)
    (h24 : form1700 x ≤ 0)
    : False := by
  unfold form1744 form1688 form1685 form1013 form868 form731 form729 form717 form627 form620 form615 form524 form519 form515 form510 form471 form252 form181 form1292 form1321 form1364 form1424 form1540 form1686 form1700 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 5 * h2 + 4 * h3 + 20 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 9 * h8 + 3 * h9 + 3 * h10 + 1 * h11 + 1 * h12 + 3 * h13 + 3 * h14 + 14 * h15 + 2 * h16 + 1 * h17 + 1 * h18 + 1 * h19 + 3 * h20 + 1 * h21 + 3 * h22 + 7 * h23 + 4 * h24
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 703 would falsify these necessary sign disjuncts. -/
theorem conflict703 (x : Fin 35 → ℝ)
    (h0 : form1688 x < 0)
    (h1 : form1687 x < 0)
    (h2 : 0 < form1685 x)
    (h3 : 0 < form1684 x)
    (h4 : 0 < form1320 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form714 x)
    (h7 : 0 < form629 x)
    (h8 : 0 < form627 x)
    (h9 : 0 < form620 x)
    (h10 : 0 < form615 x)
    (h11 : 0 < form515 x)
    (h12 : 0 < form510 x)
    (h13 : 0 < form471 x)
    (h14 : 0 < form252 x)
    (h15 : 0 < form181 x)
    (h16 : 0 < form179 x)
    (h17 : 0 ≤ form1292 x)
    (h18 : 0 ≤ form1321 x)
    (h19 : form1348 x ≤ 0)
    (h20 : form1424 x ≤ 0)
    (h21 : 0 ≤ form1540 x)
    (h22 : form1686 x ≤ 0)
    (h23 : 0 ≤ form1698 x)
    (h24 : form1700 x ≤ 0)
    : False := by
  unfold form1688 form1687 form1685 form1684 form1320 form717 form714 form629 form627 form620 form615 form515 form510 form471 form252 form181 form179 form1292 form1321 form1348 form1424 form1540 form1686 form1698 form1700 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 6 * h0 + 3 * h1 + 11 * h2 + 4 * h3 + 3 * h4 + 6 * h5 + 3 * h6 + 16 * h7 + 9 * h8 + 8 * h9 + 8 * h10 + 8 * h11 + 8 * h12 + 3 * h13 + 7 * h14 + 10 * h15 + 6 * h16 + 4 * h17 + 8 * h18 + 8 * h19 + 4 * h20 + 8 * h21 + 11 * h22 + 1 * h23 + 3 * h24
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 704 would falsify these necessary sign disjuncts. -/
theorem conflict704 (x : Fin 35 → ℝ)
    (h0 : form1688 x < 0)
    (h1 : form1687 x < 0)
    (h2 : 0 < form1685 x)
    (h3 : 0 < form1684 x)
    (h4 : 0 < form1320 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form714 x)
    (h7 : 0 < form629 x)
    (h8 : 0 < form627 x)
    (h9 : 0 < form620 x)
    (h10 : 0 < form615 x)
    (h11 : 0 < form515 x)
    (h12 : 0 < form510 x)
    (h13 : 0 < form471 x)
    (h14 : 0 < form252 x)
    (h15 : 0 < form181 x)
    (h16 : 0 < form179 x)
    (h17 : 0 ≤ form1292 x)
    (h18 : 0 ≤ form1321 x)
    (h19 : form1348 x ≤ 0)
    (h20 : form1424 x ≤ 0)
    (h21 : 0 ≤ form1540 x)
    (h22 : form1686 x ≤ 0)
    (h23 : form1700 x ≤ 0)
    (h24 : 0 ≤ form1776 x)
    : False := by
  unfold form1688 form1687 form1685 form1684 form1320 form717 form714 form629 form627 form620 form615 form515 form510 form471 form252 form181 form179 form1292 form1321 form1348 form1424 form1540 form1686 form1700 form1776 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 6 * h0 + 3 * h1 + 11 * h2 + 4 * h3 + 3 * h4 + 6 * h5 + 3 * h6 + 16 * h7 + 9 * h8 + 8 * h9 + 8 * h10 + 8 * h11 + 8 * h12 + 3 * h13 + 7 * h14 + 9 * h15 + 5 * h16 + 4 * h17 + 8 * h18 + 8 * h19 + 4 * h20 + 8 * h21 + 11 * h22 + 3 * h23 + 1 * h24
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 705 would falsify these necessary sign disjuncts. -/
theorem conflict705 (x : Fin 35 → ℝ)
    (h0 : form1688 x < 0)
    (h1 : 0 < form1685 x)
    (h2 : 0 < form1013 x)
    (h3 : form868 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form627 x)
    (h8 : 0 < form620 x)
    (h9 : 0 < form615 x)
    (h10 : 0 < form524 x)
    (h11 : 0 < form519 x)
    (h12 : 0 < form515 x)
    (h13 : 0 < form510 x)
    (h14 : 0 < form471 x)
    (h15 : 0 < form252 x)
    (h16 : 0 < form181 x)
    (h17 : form1292 x ≤ 0)
    (h18 : 0 ≤ form1321 x)
    (h19 : form1364 x ≤ 0)
    (h20 : 0 ≤ form1424 x)
    (h21 : 0 ≤ form1540 x)
    (h22 : form1686 x ≤ 0)
    (h23 : form1700 x ≤ 0)
    (h24 : 0 ≤ form1776 x)
    : False := by
  unfold form1688 form1685 form1013 form868 form731 form729 form717 form627 form620 form615 form524 form519 form515 form510 form471 form252 form181 form1292 form1321 form1364 form1424 form1540 form1686 form1700 form1776 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 7 * h1 + 6 * h2 + 28 * h3 + 2 * h4 + 2 * h5 + 3 * h6 + 13 * h7 + 3 * h8 + 3 * h9 + 1 * h10 + 1 * h11 + 3 * h12 + 3 * h13 + 20 * h14 + 2 * h15 + 1 * h16 + 1 * h17 + 1 * h18 + 3 * h19 + 1 * h20 + 3 * h21 + 9 * h22 + 6 * h23 + 1 * h24
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 706 would falsify these necessary sign disjuncts. -/
theorem conflict706 (x : Fin 35 → ℝ)
    (h0 : form1687 x < 0)
    (h1 : form1686 x < 0)
    (h2 : 0 < form1684 x)
    (h3 : 0 < form1005 x)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form719 x)
    (h7 : 0 < form717 x)
    (h8 : 0 < form627 x)
    (h9 : 0 < form620 x)
    (h10 : 0 < form615 x)
    (h11 : 0 < form524 x)
    (h12 : 0 < form522 x)
    (h13 : 0 < form515 x)
    (h14 : 0 < form510 x)
    (h15 : 0 < form465 x)
    (h16 : 0 < form252 x)
    (h17 : 0 < form179 x)
    (h18 : form116 x < 0)
    (h19 : 0 ≤ form1258 x)
    (h20 : form1260 x ≤ 0)
    (h21 : form1290 x ≤ 0)
    (h22 : 0 ≤ form1487 x)
    (h23 : 0 ≤ form1540 x)
    (h24 : form1685 x ≤ 0)
    : False := by
  unfold form1687 form1686 form1684 form1005 form731 form729 form719 form717 form627 form620 form615 form524 form522 form515 form510 form465 form252 form179 form116 form1258 form1260 form1290 form1487 form1540 form1685 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 7 * h2 + 1 * h3 + 2 * h4 + 2 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 10 * h11 + 7 * h12 + 1 * h13 + 1 * h14 + 4 * h15 + 1 * h16 + 1 * h17 + 4 * h18 + 1 * h19 + 5 * h20 + 2 * h21 + 1 * h22 + 1 * h23 + 5 * h24
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 707 would falsify these necessary sign disjuncts. -/
theorem conflict707 (x : Fin 35 → ℝ)
    (h0 : form1687 x < 0)
    (h1 : form1686 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : 0 < form1005 x)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form719 x)
    (h7 : 0 < form717 x)
    (h8 : 0 < form629 x)
    (h9 : 0 < form627 x)
    (h10 : 0 < form620 x)
    (h11 : 0 < form615 x)
    (h12 : 0 < form524 x)
    (h13 : 0 < form510 x)
    (h14 : 0 < form471 x)
    (h15 : 0 < form465 x)
    (h16 : form404 x < 0)
    (h17 : 0 ≤ form1258 x)
    (h18 : form1290 x ≤ 0)
    (h19 : form1292 x ≤ 0)
    (h20 : 0 ≤ form1487 x)
    (h21 : 0 ≤ form1540 x)
    (h22 : 0 ≤ form1609 x)
    (h23 : 0 ≤ form1685 x)
    (h24 : form1700 x ≤ 0)
    : False := by
  unfold form1687 form1686 form1013 form1005 form731 form729 form719 form717 form629 form627 form620 form615 form524 form510 form471 form465 form404 form1258 form1290 form1292 form1487 form1540 form1609 form1685 form1700 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 9 * h1 + 4 * h2 + 1 * h3 + 2 * h4 + 2 * h5 + 1 * h6 + 2 * h7 + 15 * h8 + 10 * h9 + 1 * h10 + 1 * h11 + 5 * h12 + 1 * h13 + 6 * h14 + 4 * h15 + 3 * h16 + 1 * h17 + 2 * h18 + 7 * h19 + 3 * h20 + 3 * h21 + 1 * h22 + 9 * h23 + 8 * h24
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 708 would falsify these necessary sign disjuncts. -/
theorem conflict708 (x : Fin 35 → ℝ)
    (h0 : form1687 x < 0)
    (h1 : form1686 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : 0 < form1005 x)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form719 x)
    (h7 : 0 < form717 x)
    (h8 : 0 < form629 x)
    (h9 : 0 < form627 x)
    (h10 : 0 < form620 x)
    (h11 : 0 < form615 x)
    (h12 : 0 < form524 x)
    (h13 : 0 < form510 x)
    (h14 : 0 < form471 x)
    (h15 : 0 < form465 x)
    (h16 : form404 x < 0)
    (h17 : form1290 x ≤ 0)
    (h18 : form1292 x ≤ 0)
    (h19 : 0 ≤ form1487 x)
    (h20 : 0 ≤ form1522 x)
    (h21 : 0 ≤ form1540 x)
    (h22 : 0 ≤ form1609 x)
    (h23 : 0 ≤ form1685 x)
    (h24 : form1700 x ≤ 0)
    : False := by
  unfold form1687 form1686 form1013 form1005 form731 form729 form719 form717 form629 form627 form620 form615 form524 form510 form471 form465 form404 form1290 form1292 form1487 form1522 form1540 form1609 form1685 form1700 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 10 * h1 + 4 * h2 + 1 * h3 + 2 * h4 + 2 * h5 + 1 * h6 + 2 * h7 + 16 * h8 + 11 * h9 + 2 * h10 + 2 * h11 + 5 * h12 + 2 * h13 + 7 * h14 + 4 * h15 + 3 * h16 + 2 * h17 + 7 * h18 + 3 * h19 + 1 * h20 + 3 * h21 + 1 * h22 + 10 * h23 + 8 * h24
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 709 would falsify these necessary sign disjuncts. -/
theorem conflict709 (x : Fin 35 → ℝ)
    (h0 : 0 < form1684 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form629 x)
    (h6 : 0 < form627 x)
    (h7 : 0 < form624 x)
    (h8 : 0 < form620 x)
    (h9 : 0 < form615 x)
    (h10 : 0 < form524 x)
    (h11 : 0 < form522 x)
    (h12 : 0 < form515 x)
    (h13 : 0 < form510 x)
    (h14 : 0 < form465 x)
    (h15 : 0 < form252 x)
    (h16 : 0 < form181 x)
    (h17 : 0 < form179 x)
    (h18 : 0 < form176 x)
    (h19 : 0 ≤ form1250 x)
    (h20 : form1348 x ≤ 0)
    (h21 : 0 ≤ form1400 x)
    (h22 : form1540 x ≤ 0)
    (h23 : form1585 x ≤ 0)
    (h24 : form1685 x ≤ 0)
    : False := by
  unfold form1684 form731 form729 form719 form717 form629 form627 form624 form620 form615 form524 form522 form515 form510 form465 form252 form181 form179 form176 form1250 form1348 form1400 form1540 form1585 form1685 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 2 * h4 + 4 * h5 + 4 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 7 * h10 + 6 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 2 * h16 + 1 * h17 + 1 * h18 + 2 * h19 + 1 * h20 + 2 * h21 + 2 * h22 + 3 * h23 + 2 * h24
  exact (lt_irrefl _ impossible)

#print axioms conflict709
end E827Upper.Hard34293612544
