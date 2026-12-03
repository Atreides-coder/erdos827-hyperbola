module

public import Proof.HardForms34293612544
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace E827Upper.Hard34293612544
set_option maxHeartbeats 0
set_option maxRecDepth 20000

/-- Falsifying clause 600 would falsify these necessary sign disjuncts. -/
theorem conflict600 (x : Fin 35 → ℝ)
    (h0 : form1334 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form627 x)
    (h6 : 0 < form624 x)
    (h7 : 0 < form524 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form519 x)
    (h10 : 0 < form515 x)
    (h11 : 0 < form471 x)
    (h12 : 0 < form465 x)
    (h13 : 0 < form252 x)
    (h14 : 0 < form181 x)
    (h15 : 0 < form179 x)
    (h16 : form116 x < 0)
    (h17 : form78 x < 0)
    : False := by
  unfold form1334 form731 form729 form719 form717 form627 form624 form524 form522 form519 form515 form471 form465 form252 form181 form179 form116 form78 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 3 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 601 would falsify these necessary sign disjuncts. -/
theorem conflict601 (x : Fin 35 → ℝ)
    (h0 : form1309 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form629 x)
    (h6 : 0 < form627 x)
    (h7 : 0 < form624 x)
    (h8 : 0 < form620 x)
    (h9 : 0 < form615 x)
    (h10 : 0 < form522 x)
    (h11 : 0 < form519 x)
    (h12 : 0 < form471 x)
    (h13 : 0 < form252 x)
    (h14 : 0 < form181 x)
    (h15 : 0 < form179 x)
    (h16 : form116 x < 0)
    (h17 : form78 x < 0)
    : False := by
  unfold form1309 form731 form729 form719 form717 form629 form627 form624 form620 form615 form522 form519 form471 form252 form181 form179 form116 form78 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 602 would falsify these necessary sign disjuncts. -/
theorem conflict602 (x : Fin 35 → ℝ)
    (h0 : 0 < form978 x)
    (h1 : form931 x < 0)
    (h2 : form868 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form519 x)
    (h6 : 0 < form471 x)
    (h7 : 0 < form252 x)
    (h8 : 0 < form181 x)
    (h9 : 0 < form179 x)
    (h10 : form116 x < 0)
    (h11 : 0 ≤ form1400 x)
    (h12 : form1686 x ≤ 0)
    (h13 : 0 ≤ form1698 x)
    (h14 : form1700 x ≤ 0)
    (h15 : 0 ≤ form1738 x)
    (h16 : form1756 x ≤ 0)
    (h17 : 0 ≤ form1772 x)
    : False := by
  unfold form978 form931 form868 form731 form729 form519 form471 form252 form181 form179 form116 form1400 form1686 form1698 form1700 form1738 form1756 form1772 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 7 * h0 + 14 * h1 + 42 * h2 + 7 * h3 + 7 * h4 + 3 * h5 + 19 * h6 + 5 * h7 + 1 * h8 + 15 * h9 + 3 * h10 + 12 * h11 + 17 * h12 + 1 * h13 + 16 * h14 + 11 * h15 + 7 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 603 would falsify these necessary sign disjuncts. -/
theorem conflict603 (x : Fin 35 → ℝ)
    (h0 : 0 < form965 x)
    (h1 : form850 x < 0)
    (h2 : 0 < form627 x)
    (h3 : 0 < form624 x)
    (h4 : 0 < form620 x)
    (h5 : 0 < form615 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form519 x)
    (h9 : 0 < form515 x)
    (h10 : 0 < form510 x)
    (h11 : 0 < form465 x)
    (h12 : 0 < form181 x)
    (h13 : form80 x < 0)
    (h14 : 0 ≤ form1226 x)
    (h15 : form1562 x ≤ 0)
    (h16 : form1585 x ≤ 0)
    (h17 : 0 ≤ form1732 x)
    : False := by
  unfold form965 form850 form627 form624 form620 form615 form524 form522 form519 form515 form510 form465 form181 form80 form1226 form1562 form1585 form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 2 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 2 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 604 would falsify these necessary sign disjuncts. -/
theorem conflict604 (x : Fin 35 → ℝ)
    (h0 : 0 < form965 x)
    (h1 : 0 < form627 x)
    (h2 : 0 < form624 x)
    (h3 : 0 < form620 x)
    (h4 : 0 < form615 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form519 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form510 x)
    (h10 : 0 < form465 x)
    (h11 : 0 < form181 x)
    (h12 : form80 x < 0)
    (h13 : form850 x ≤ 0)
    (h14 : 0 ≤ form1226 x)
    (h15 : form1562 x ≤ 0)
    (h16 : form1585 x ≤ 0)
    (h17 : 0 ≤ form1732 x)
    : False := by
  unfold form965 form627 form624 form620 form615 form524 form522 form519 form515 form510 form465 form181 form80 form850 form1226 form1562 form1585 form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 2 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 2 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 605 would falsify these necessary sign disjuncts. -/
theorem conflict605 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form629 x)
    (h5 : 0 < form627 x)
    (h6 : 0 < form624 x)
    (h7 : 0 < form524 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form519 x)
    (h10 : 0 < form515 x)
    (h11 : 0 < form471 x)
    (h12 : 0 < form465 x)
    (h13 : 0 < form252 x)
    (h14 : form116 x < 0)
    (h15 : form80 x < 0)
    (h16 : form78 x < 0)
    (h17 : form1342 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form629 form627 form624 form524 form522 form519 form515 form471 form465 form252 form116 form80 form78 form1342 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 3 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 2 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 606 would falsify these necessary sign disjuncts. -/
theorem conflict606 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form629 x)
    (h5 : 0 < form627 x)
    (h6 : 0 < form624 x)
    (h7 : 0 < form524 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form519 x)
    (h10 : 0 < form515 x)
    (h11 : 0 < form471 x)
    (h12 : 0 < form465 x)
    (h13 : 0 < form252 x)
    (h14 : form116 x < 0)
    (h15 : form80 x < 0)
    (h16 : form78 x < 0)
    (h17 : form1422 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form629 form627 form624 form524 form522 form519 form515 form471 form465 form252 form116 form80 form78 form1422 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 607 would falsify these necessary sign disjuncts. -/
theorem conflict607 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form629 x)
    (h5 : 0 < form627 x)
    (h6 : 0 < form624 x)
    (h7 : 0 < form524 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form519 x)
    (h10 : 0 < form471 x)
    (h11 : 0 < form252 x)
    (h12 : 0 < form181 x)
    (h13 : 0 < form179 x)
    (h14 : form116 x < 0)
    (h15 : form80 x < 0)
    (h16 : form78 x < 0)
    (h17 : form1214 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form629 form627 form624 form524 form522 form519 form471 form252 form181 form179 form116 form80 form78 form1214 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 608 would falsify these necessary sign disjuncts. -/
theorem conflict608 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form627 x)
    (h5 : 0 < form624 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form519 x)
    (h9 : 0 < form515 x)
    (h10 : 0 < form471 x)
    (h11 : 0 < form465 x)
    (h12 : 0 < form252 x)
    (h13 : 0 < form181 x)
    (h14 : 0 < form179 x)
    (h15 : form116 x < 0)
    (h16 : form78 x < 0)
    (h17 : form1334 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form627 form624 form524 form522 form519 form515 form471 form465 form252 form181 form179 form116 form78 form1334 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 3 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 609 would falsify these necessary sign disjuncts. -/
theorem conflict609 (x : Fin 35 → ℝ)
    (h0 : 0 < form629 x)
    (h1 : 0 < form627 x)
    (h2 : 0 < form624 x)
    (h3 : 0 < form620 x)
    (h4 : 0 < form615 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form519 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form510 x)
    (h10 : 0 < form471 x)
    (h11 : 0 < form465 x)
    (h12 : 0 < form252 x)
    (h13 : 0 < form181 x)
    (h14 : 0 < form179 x)
    (h15 : 0 < form176 x)
    (h16 : 0 ≤ form1226 x)
    (h17 : form1348 x ≤ 0)
    : False := by
  unfold form629 form627 form624 form620 form615 form524 form522 form519 form515 form510 form471 form465 form252 form181 form179 form176 form1226 form1348 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 610 would falsify these necessary sign disjuncts. -/
theorem conflict610 (x : Fin 35 → ℝ)
    (h0 : 0 < form629 x)
    (h1 : 0 < form627 x)
    (h2 : 0 < form624 x)
    (h3 : 0 < form620 x)
    (h4 : 0 < form615 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form519 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form510 x)
    (h10 : 0 < form471 x)
    (h11 : 0 < form465 x)
    (h12 : 0 < form252 x)
    (h13 : 0 < form181 x)
    (h14 : 0 < form179 x)
    (h15 : 0 < form176 x)
    (h16 : form1348 x ≤ 0)
    (h17 : 0 ≤ form1514 x)
    : False := by
  unfold form629 form627 form624 form620 form615 form524 form522 form519 form515 form510 form471 form465 form252 form181 form179 form176 form1348 form1514 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 611 would falsify these necessary sign disjuncts. -/
theorem conflict611 (x : Fin 35 → ℝ)
    (h0 : 0 < form627 x)
    (h1 : 0 < form624 x)
    (h2 : 0 < form620 x)
    (h3 : 0 < form615 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form519 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form510 x)
    (h9 : 0 < form465 x)
    (h10 : 0 < form252 x)
    (h11 : 0 < form181 x)
    (h12 : 0 < form179 x)
    (h13 : 0 ≤ form1250 x)
    (h14 : form1260 x ≤ 0)
    (h15 : form1292 x ≤ 0)
    (h16 : form1364 x ≤ 0)
    (h17 : 0 ≤ form1540 x)
    : False := by
  unfold form627 form624 form620 form615 form524 form522 form519 form515 form510 form465 form252 form181 form179 form1250 form1260 form1292 form1364 form1540 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 3 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 612 would falsify these necessary sign disjuncts. -/
theorem conflict612 (x : Fin 35 → ℝ)
    (h0 : 0 < form627 x)
    (h1 : 0 < form615 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form515 x)
    (h5 : 0 < form510 x)
    (h6 : 0 < form471 x)
    (h7 : 0 < form465 x)
    (h8 : 0 < form252 x)
    (h9 : 0 < form179 x)
    (h10 : form100 x < 0)
    (h11 : form80 x < 0)
    (h12 : 0 < form62 x)
    (h13 : 0 < form48 x)
    (h14 : 0 < form41 x)
    (h15 : 0 < form15 x)
    (h16 : 0 ≤ form1226 x)
    (h17 : form1252 x ≤ 0)
    : False := by
  unfold form627 form615 form524 form522 form515 form510 form471 form465 form252 form179 form100 form80 form62 form48 form41 form15 form1226 form1252 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 2 * h2 + 4 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 2 * h8 + 2 * h9 + 2 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 3 * h14 + 4 * h15 + 2 * h16 + 2 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 613 would falsify these necessary sign disjuncts. -/
theorem conflict613 (x : Fin 35 → ℝ)
    (h0 : 0 < form1744 x)
    (h1 : form1687 x < 0)
    (h2 : 0 < form1006 x)
    (h3 : form868 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form719 x)
    (h7 : 0 < form627 x)
    (h8 : 0 < form524 x)
    (h9 : 0 < form522 x)
    (h10 : 0 < form471 x)
    (h11 : form404 x < 0)
    (h12 : form116 x < 0)
    (h13 : 0 ≤ form1260 x)
    (h14 : 0 ≤ form1298 x)
    (h15 : 0 ≤ form1463 x)
    (h16 : form1540 x ≤ 0)
    (h17 : form1730 x ≤ 0)
    (h18 : 0 ≤ form1745 x)
    : False := by
  unfold form1744 form1687 form1006 form868 form731 form729 form719 form627 form524 form522 form471 form404 form116 form1260 form1298 form1463 form1540 form1730 form1745 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 28 * h3 + 1 * h4 + 1 * h5 + 12 * h6 + 13 * h7 + 10 * h8 + 4 * h9 + 26 * h10 + 6 * h11 + 6 * h12 + 8 * h13 + 10 * h14 + 6 * h15 + 12 * h16 + 2 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 614 would falsify these necessary sign disjuncts. -/
theorem conflict614 (x : Fin 35 → ℝ)
    (h0 : form1687 x < 0)
    (h1 : 0 < form1685 x)
    (h2 : 0 < form1005 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form629 x)
    (h8 : 0 < form627 x)
    (h9 : 0 < form524 x)
    (h10 : 0 < form522 x)
    (h11 : 0 < form471 x)
    (h12 : 0 < form465 x)
    (h13 : 0 ≤ form1260 x)
    (h14 : form1400 x ≤ 0)
    (h15 : 0 ≤ form1487 x)
    (h16 : form1540 x ≤ 0)
    (h17 : form1730 x ≤ 0)
    (h18 : 0 ≤ form1776 x)
    : False := by
  unfold form1687 form1685 form1005 form731 form729 form719 form717 form629 form627 form524 form522 form471 form465 form1260 form1400 form1487 form1540 form1730 form1776 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 3 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 3 * h5 + 1 * h6 + 7 * h7 + 7 * h8 + 2 * h9 + 3 * h10 + 6 * h11 + 1 * h12 + 3 * h13 + 2 * h14 + 2 * h15 + 6 * h16 + 1 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 615 would falsify these necessary sign disjuncts. -/
theorem conflict615 (x : Fin 35 → ℝ)
    (h0 : form1687 x < 0)
    (h1 : 0 < form1685 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form714 x)
    (h7 : 0 < form629 x)
    (h8 : 0 < form627 x)
    (h9 : 0 < form524 x)
    (h10 : 0 < form522 x)
    (h11 : 0 < form519 x)
    (h12 : 0 < form465 x)
    (h13 : 0 < form179 x)
    (h14 : form1260 x ≤ 0)
    (h15 : form1290 x ≤ 0)
    (h16 : 0 ≤ form1353 x)
    (h17 : form1540 x ≤ 0)
    (h18 : 0 ≤ form1706 x)
    : False := by
  unfold form1687 form1685 form731 form729 form719 form717 form714 form629 form627 form524 form522 form519 form465 form179 form1260 form1290 form1353 form1540 form1706 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 3 * h2 + 3 * h3 + 1 * h4 + 4 * h5 + 1 * h6 + 2 * h7 + 3 * h8 + 3 * h9 + 8 * h10 + 4 * h11 + 4 * h12 + 1 * h13 + 2 * h14 + 1 * h15 + 1 * h16 + 2 * h17 + 2 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 616 would falsify these necessary sign disjuncts. -/
theorem conflict616 (x : Fin 35 → ℝ)
    (h0 : form1687 x < 0)
    (h1 : 0 < form1685 x)
    (h2 : 0 < form717 x)
    (h3 : 0 < form714 x)
    (h4 : 0 < form629 x)
    (h5 : 0 < form627 x)
    (h6 : 0 < form620 x)
    (h7 : 0 < form615 x)
    (h8 : 0 < form524 x)
    (h9 : 0 < form522 x)
    (h10 : 0 < form519 x)
    (h11 : 0 < form515 x)
    (h12 : 0 < form510 x)
    (h13 : 0 < form471 x)
    (h14 : 0 < form465 x)
    (h15 : 0 < form181 x)
    (h16 : form1348 x ≤ 0)
    (h17 : form1686 x ≤ 0)
    (h18 : 0 ≤ form1756 x)
    : False := by
  unfold form1687 form1685 form717 form714 form629 form627 form620 form615 form524 form522 form519 form515 form510 form471 form465 form181 form1348 form1686 form1756 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 3 * h1 + 1 * h2 + 1 * h3 + 3 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 617 would falsify these necessary sign disjuncts. -/
theorem conflict617 (x : Fin 35 → ℝ)
    (h0 : form1687 x < 0)
    (h1 : 0 < form1006 x)
    (h2 : form883 x < 0)
    (h3 : form868 x < 0)
    (h4 : 0 < form719 x)
    (h5 : 0 < form627 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form519 x)
    (h9 : 0 < form471 x)
    (h10 : 0 < form181 x)
    (h11 : 0 < form179 x)
    (h12 : 0 ≤ form1250 x)
    (h13 : 0 ≤ form1260 x)
    (h14 : 0 ≤ form1298 x)
    (h15 : 0 ≤ form1463 x)
    (h16 : form1540 x ≤ 0)
    (h17 : 0 ≤ form1698 x)
    (h18 : form1730 x ≤ 0)
    : False := by
  unfold form1687 form1006 form883 form868 form719 form627 form524 form522 form519 form471 form181 form179 form1250 form1260 form1298 form1463 form1540 form1698 form1730 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 10 * h2 + 26 * h3 + 7 * h4 + 17 * h5 + 7 * h6 + 8 * h7 + 1 * h8 + 24 * h9 + 2 * h10 + 6 * h11 + 1 * h12 + 4 * h13 + 6 * h14 + 4 * h15 + 11 * h16 + 1 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 618 would falsify these necessary sign disjuncts. -/
theorem conflict618 (x : Fin 35 → ℝ)
    (h0 : form1687 x < 0)
    (h1 : 0 < form1006 x)
    (h2 : form883 x < 0)
    (h3 : form868 x < 0)
    (h4 : 0 < form719 x)
    (h5 : 0 < form627 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form519 x)
    (h9 : 0 < form471 x)
    (h10 : 0 < form181 x)
    (h11 : 0 < form179 x)
    (h12 : 0 ≤ form1250 x)
    (h13 : 0 ≤ form1260 x)
    (h14 : 0 ≤ form1298 x)
    (h15 : 0 ≤ form1463 x)
    (h16 : form1540 x ≤ 0)
    (h17 : form1730 x ≤ 0)
    (h18 : 0 ≤ form1776 x)
    : False := by
  unfold form1687 form1006 form883 form868 form719 form627 form524 form522 form519 form471 form181 form179 form1250 form1260 form1298 form1463 form1540 form1730 form1776 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 10 * h2 + 26 * h3 + 7 * h4 + 17 * h5 + 7 * h6 + 8 * h7 + 1 * h8 + 24 * h9 + 1 * h10 + 5 * h11 + 1 * h12 + 4 * h13 + 6 * h14 + 4 * h15 + 11 * h16 + 1 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 619 would falsify these necessary sign disjuncts. -/
theorem conflict619 (x : Fin 35 → ℝ)
    (h0 : form1687 x < 0)
    (h1 : 0 < form1006 x)
    (h2 : form868 x < 0)
    (h3 : 0 < form719 x)
    (h4 : 0 < form627 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form519 x)
    (h8 : 0 < form471 x)
    (h9 : 0 < form181 x)
    (h10 : 0 < form179 x)
    (h11 : form883 x ≤ 0)
    (h12 : 0 ≤ form1250 x)
    (h13 : 0 ≤ form1260 x)
    (h14 : 0 ≤ form1298 x)
    (h15 : 0 ≤ form1463 x)
    (h16 : form1540 x ≤ 0)
    (h17 : 0 ≤ form1698 x)
    (h18 : form1730 x ≤ 0)
    : False := by
  unfold form1687 form1006 form868 form719 form627 form524 form522 form519 form471 form181 form179 form883 form1250 form1260 form1298 form1463 form1540 form1698 form1730 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 26 * h2 + 7 * h3 + 17 * h4 + 7 * h5 + 8 * h6 + 1 * h7 + 24 * h8 + 2 * h9 + 6 * h10 + 10 * h11 + 1 * h12 + 4 * h13 + 6 * h14 + 4 * h15 + 11 * h16 + 1 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 620 would falsify these necessary sign disjuncts. -/
theorem conflict620 (x : Fin 35 → ℝ)
    (h0 : form1687 x < 0)
    (h1 : 0 < form1006 x)
    (h2 : form868 x < 0)
    (h3 : 0 < form719 x)
    (h4 : 0 < form627 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form519 x)
    (h8 : 0 < form471 x)
    (h9 : 0 < form181 x)
    (h10 : 0 < form179 x)
    (h11 : form883 x ≤ 0)
    (h12 : 0 ≤ form1250 x)
    (h13 : 0 ≤ form1260 x)
    (h14 : 0 ≤ form1298 x)
    (h15 : 0 ≤ form1463 x)
    (h16 : form1540 x ≤ 0)
    (h17 : form1730 x ≤ 0)
    (h18 : 0 ≤ form1776 x)
    : False := by
  unfold form1687 form1006 form868 form719 form627 form524 form522 form519 form471 form181 form179 form883 form1250 form1260 form1298 form1463 form1540 form1730 form1776 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 26 * h2 + 7 * h3 + 17 * h4 + 7 * h5 + 8 * h6 + 1 * h7 + 24 * h8 + 1 * h9 + 5 * h10 + 10 * h11 + 1 * h12 + 4 * h13 + 6 * h14 + 4 * h15 + 11 * h16 + 1 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 621 would falsify these necessary sign disjuncts. -/
theorem conflict621 (x : Fin 35 → ℝ)
    (h0 : form1686 x < 0)
    (h1 : 0 < form1684 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form627 x)
    (h6 : 0 < form620 x)
    (h7 : 0 < form615 x)
    (h8 : 0 < form524 x)
    (h9 : 0 < form522 x)
    (h10 : 0 < form510 x)
    (h11 : 0 < form465 x)
    (h12 : 0 < form179 x)
    (h13 : form116 x < 0)
    (h14 : form1260 x ≤ 0)
    (h15 : form1290 x ≤ 0)
    (h16 : 0 ≤ form1538 x)
    (h17 : 0 ≤ form1540 x)
    (h18 : form1685 x ≤ 0)
    : False := by
  unfold form1686 form1684 form731 form729 form717 form627 form620 form615 form524 form522 form510 form465 form179 form116 form1260 form1290 form1538 form1540 form1685 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 3 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 5 * h8 + 4 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 3 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 2 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 622 would falsify these necessary sign disjuncts. -/
theorem conflict622 (x : Fin 35 → ℝ)
    (h0 : form1686 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form629 x)
    (h3 : 0 < form627 x)
    (h4 : 0 < form620 x)
    (h5 : 0 < form615 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form519 x)
    (h9 : 0 < form515 x)
    (h10 : 0 < form510 x)
    (h11 : 0 < form471 x)
    (h12 : 0 < form252 x)
    (h13 : 0 < form181 x)
    (h14 : 0 < form179 x)
    (h15 : form80 x < 0)
    (h16 : 0 ≤ form1250 x)
    (h17 : form1268 x ≤ 0)
    (h18 : 0 ≤ form1685 x)
    : False := by
  unfold form1686 form719 form629 form627 form620 form615 form524 form522 form519 form515 form510 form471 form252 form181 form179 form80 form1250 form1268 form1685 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 3 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 3 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 2 * h13 + 1 * h14 + 2 * h15 + 1 * h16 + 1 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 623 would falsify these necessary sign disjuncts. -/
theorem conflict623 (x : Fin 35 → ℝ)
    (h0 : 0 < form1685 x)
    (h1 : 0 < form629 x)
    (h2 : 0 < form627 x)
    (h3 : 0 < form620 x)
    (h4 : 0 < form615 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form519 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form510 x)
    (h9 : 0 < form471 x)
    (h10 : 0 < form252 x)
    (h11 : 0 < form181 x)
    (h12 : 0 < form179 x)
    (h13 : 0 ≤ form1250 x)
    (h14 : form1292 x ≤ 0)
    (h15 : form1364 x ≤ 0)
    (h16 : 0 ≤ form1540 x)
    (h17 : form1686 x ≤ 0)
    (h18 : form1700 x ≤ 0)
    : False := by
  unfold form1685 form629 form627 form620 form615 form524 form519 form515 form510 form471 form252 form181 form179 form1250 form1292 form1364 form1540 form1686 form1700 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 3 * h0 + 4 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 2 * h14 + 1 * h15 + 2 * h16 + 3 * h17 + 2 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 624 would falsify these necessary sign disjuncts. -/
theorem conflict624 (x : Fin 35 → ℝ)
    (h0 : 0 < form1684 x)
    (h1 : form1256 x < 0)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form629 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form252 x)
    (h9 : 0 < form181 x)
    (h10 : 0 < form179 x)
    (h11 : form116 x < 0)
    (h12 : 0 < form16 x)
    (h13 : 0 < form6 x)
    (h14 : 0 ≤ form1250 x)
    (h15 : form1252 x ≤ 0)
    (h16 : form1260 x ≤ 0)
    (h17 : 0 ≤ form1540 x)
    (h18 : form1685 x ≤ 0)
    : False := by
  unfold form1684 form1256 form719 form717 form629 form524 form522 form515 form252 form181 form179 form116 form16 form6 form1250 form1252 form1260 form1540 form1685 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 11 * h0 + 1 * h1 + 4 * h2 + 1 * h3 + 4 * h4 + 15 * h5 + 4 * h6 + 4 * h7 + 4 * h8 + 8 * h9 + 2 * h10 + 8 * h11 + 4 * h12 + 4 * h13 + 4 * h14 + 3 * h15 + 2 * h16 + 2 * h17 + 3 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 625 would falsify these necessary sign disjuncts. -/
theorem conflict625 (x : Fin 35 → ℝ)
    (h0 : form1485 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form627 x)
    (h6 : 0 < form624 x)
    (h7 : 0 < form620 x)
    (h8 : 0 < form615 x)
    (h9 : 0 < form522 x)
    (h10 : 0 < form519 x)
    (h11 : 0 < form515 x)
    (h12 : 0 < form510 x)
    (h13 : 0 < form504 x)
    (h14 : 0 < form471 x)
    (h15 : 0 < form465 x)
    (h16 : 0 < form252 x)
    (h17 : form80 x < 0)
    (h18 : form78 x < 0)
    : False := by
  unfold form1485 form731 form729 form719 form717 form627 form624 form620 form615 form522 form519 form515 form510 form504 form471 form465 form252 form80 form78 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 2 * h10 + 2 * h11 + 2 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 626 would falsify these necessary sign disjuncts. -/
theorem conflict626 (x : Fin 35 → ℝ)
    (h0 : form1260 x < 0)
    (h1 : 0 < form627 x)
    (h2 : 0 < form624 x)
    (h3 : 0 < form620 x)
    (h4 : 0 < form615 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form519 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form510 x)
    (h10 : 0 < form465 x)
    (h11 : 0 < form252 x)
    (h12 : 0 < form181 x)
    (h13 : 0 < form179 x)
    (h14 : 0 < form15 x)
    (h15 : 0 ≤ form1250 x)
    (h16 : form1292 x ≤ 0)
    (h17 : form1348 x ≤ 0)
    (h18 : 0 ≤ form1540 x)
    : False := by
  unfold form1260 form627 form624 form620 form615 form524 form522 form519 form515 form510 form465 form252 form181 form179 form15 form1250 form1292 form1348 form1540 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 3 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 2 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 627 would falsify these necessary sign disjuncts. -/
theorem conflict627 (x : Fin 35 → ℝ)
    (h0 : form1246 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form629 x)
    (h6 : 0 < form627 x)
    (h7 : 0 < form624 x)
    (h8 : 0 < form524 x)
    (h9 : 0 < form522 x)
    (h10 : 0 < form519 x)
    (h11 : 0 < form515 x)
    (h12 : 0 < form471 x)
    (h13 : 0 < form465 x)
    (h14 : 0 < form252 x)
    (h15 : 0 < form181 x)
    (h16 : form116 x < 0)
    (h17 : form80 x < 0)
    (h18 : form78 x < 0)
    : False := by
  unfold form1246 form731 form729 form719 form717 form629 form627 form624 form524 form522 form519 form515 form471 form465 form252 form181 form116 form80 form78 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 2 * h8 + 3 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 2 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 628 would falsify these necessary sign disjuncts. -/
theorem conflict628 (x : Fin 35 → ℝ)
    (h0 : form1230 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form629 x)
    (h6 : 0 < form627 x)
    (h7 : 0 < form524 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form519 x)
    (h10 : 0 < form515 x)
    (h11 : 0 < form471 x)
    (h12 : 0 < form465 x)
    (h13 : 0 < form252 x)
    (h14 : 0 < form181 x)
    (h15 : 0 < form179 x)
    (h16 : 0 < form176 x)
    (h17 : form80 x < 0)
    (h18 : form78 x < 0)
    : False := by
  unfold form1230 form731 form729 form719 form717 form629 form627 form524 form522 form519 form515 form471 form465 form252 form181 form179 form176 form80 form78 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 3 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 629 would falsify these necessary sign disjuncts. -/
theorem conflict629 (x : Fin 35 → ℝ)
    (h0 : form1221 x < 0)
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
    (h12 : 0 < form519 x)
    (h13 : 0 < form471 x)
    (h14 : 0 < form252 x)
    (h15 : 0 < form181 x)
    (h16 : form116 x < 0)
    (h17 : form80 x < 0)
    (h18 : form78 x < 0)
    : False := by
  unfold form1221 form731 form729 form719 form717 form629 form627 form624 form620 form615 form524 form522 form519 form471 form252 form181 form116 form80 form78 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 2 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 630 would falsify these necessary sign disjuncts. -/
theorem conflict630 (x : Fin 35 → ℝ)
    (h0 : form1205 x < 0)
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
    (h12 : 0 < form471 x)
    (h13 : 0 < form252 x)
    (h14 : 0 < form181 x)
    (h15 : 0 < form179 x)
    (h16 : 0 < form176 x)
    (h17 : form80 x < 0)
    (h18 : form78 x < 0)
    : False := by
  unfold form1205 form731 form729 form719 form717 form629 form627 form624 form620 form615 form524 form522 form471 form252 form181 form179 form176 form80 form78 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 631 would falsify these necessary sign disjuncts. -/
theorem conflict631 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form629 x)
    (h5 : 0 < form627 x)
    (h6 : 0 < form624 x)
    (h7 : 0 < form524 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form519 x)
    (h10 : 0 < form515 x)
    (h11 : 0 < form471 x)
    (h12 : 0 < form465 x)
    (h13 : 0 < form252 x)
    (h14 : 0 < form181 x)
    (h15 : form116 x < 0)
    (h16 : form80 x < 0)
    (h17 : form78 x < 0)
    (h18 : form1246 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form629 form627 form624 form524 form522 form519 form515 form471 form465 form252 form181 form116 form80 form78 form1246 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 2 * h7 + 3 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 2 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 632 would falsify these necessary sign disjuncts. -/
theorem conflict632 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form629 x)
    (h5 : 0 < form627 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form519 x)
    (h9 : 0 < form515 x)
    (h10 : 0 < form471 x)
    (h11 : 0 < form465 x)
    (h12 : 0 < form252 x)
    (h13 : 0 < form181 x)
    (h14 : 0 < form179 x)
    (h15 : 0 < form176 x)
    (h16 : form80 x < 0)
    (h17 : form78 x < 0)
    (h18 : form1230 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form629 form627 form524 form522 form519 form515 form471 form465 form252 form181 form179 form176 form80 form78 form1230 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 3 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 633 would falsify these necessary sign disjuncts. -/
theorem conflict633 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form629 x)
    (h5 : 0 < form627 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form519 x)
    (h9 : 0 < form465 x)
    (h10 : 0 < form252 x)
    (h11 : 0 < form181 x)
    (h12 : 0 < form179 x)
    (h13 : 0 ≤ form1250 x)
    (h14 : 0 ≤ form1400 x)
    (h15 : form1540 x ≤ 0)
    (h16 : form1585 x ≤ 0)
    (h17 : 0 ≤ form1685 x)
    (h18 : form1708 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form629 form627 form524 form522 form519 form465 form252 form181 form179 form1250 form1400 form1540 form1585 form1685 form1708 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 2 * h3 + 3 * h4 + 2 * h5 + 2 * h6 + 4 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 2 * h14 + 2 * h15 + 2 * h16 + 2 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 634 would falsify these necessary sign disjuncts. -/
theorem conflict634 (x : Fin 35 → ℝ)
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
    (h13 : 0 < form471 x)
    (h14 : 0 < form465 x)
    (h15 : 0 < form179 x)
    (h16 : form1260 x ≤ 0)
    (h17 : form1364 x ≤ 0)
    (h18 : 0 ≤ form1761 x)
    : False := by
  unfold form731 form729 form717 form629 form627 form624 form620 form615 form524 form522 form519 form515 form510 form471 form465 form179 form1260 form1364 form1761 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 3 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 3 * h8 + 6 * h9 + 3 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 3 * h14 + 2 * h15 + 2 * h16 + 1 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 635 would falsify these necessary sign disjuncts. -/
theorem conflict635 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form629 x)
    (h2 : 0 < form627 x)
    (h3 : 0 < form624 x)
    (h4 : 0 < form620 x)
    (h5 : 0 < form615 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form519 x)
    (h9 : 0 < form515 x)
    (h10 : 0 < form510 x)
    (h11 : 0 < form471 x)
    (h12 : 0 < form465 x)
    (h13 : 0 < form252 x)
    (h14 : 0 < form181 x)
    (h15 : 0 < form179 x)
    (h16 : form80 x < 0)
    (h17 : form1268 x ≤ 0)
    (h18 : 0 ≤ form1514 x)
    : False := by
  unfold form719 form629 form627 form624 form620 form615 form524 form522 form519 form515 form510 form471 form465 form252 form181 form179 form80 form1268 form1514 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 3 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 2 * h14 + 1 * h15 + 2 * h16 + 1 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 636 would falsify these necessary sign disjuncts. -/
theorem conflict636 (x : Fin 35 → ℝ)
    (h0 : 0 < form627 x)
    (h1 : 0 < form624 x)
    (h2 : 0 < form620 x)
    (h3 : 0 < form615 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form519 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form510 x)
    (h9 : 0 < form465 x)
    (h10 : 0 < form252 x)
    (h11 : 0 < form181 x)
    (h12 : 0 < form179 x)
    (h13 : 0 < form176 x)
    (h14 : 0 ≤ form1250 x)
    (h15 : form1260 x ≤ 0)
    (h16 : form1292 x ≤ 0)
    (h17 : form1348 x ≤ 0)
    (h18 : 0 ≤ form1540 x)
    : False := by
  unfold form627 form624 form620 form615 form524 form522 form519 form515 form510 form465 form252 form181 form179 form176 form1250 form1260 form1292 form1348 form1540 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 3 * h5 + 3 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 637 would falsify these necessary sign disjuncts. -/
theorem conflict637 (x : Fin 35 → ℝ)
    (h0 : 0 < form1697 x)
    (h1 : form1687 x < 0)
    (h2 : form1024 x < 0)
    (h3 : 0 < form1006 x)
    (h4 : 0 < form978 x)
    (h5 : form868 x < 0)
    (h6 : 0 < form729 x)
    (h7 : 0 < form719 x)
    (h8 : 0 < form627 x)
    (h9 : 0 < form524 x)
    (h10 : 0 < form522 x)
    (h11 : 0 < form471 x)
    (h12 : form404 x < 0)
    (h13 : 0 < form179 x)
    (h14 : form116 x < 0)
    (h15 : 0 ≤ form1260 x)
    (h16 : 0 ≤ form1298 x)
    (h17 : 0 ≤ form1463 x)
    (h18 : form1540 x ≤ 0)
    (h19 : form1730 x ≤ 0)
    : False := by
  unfold form1697 form1687 form1024 form1006 form978 form868 form729 form719 form627 form524 form522 form471 form404 form179 form116 form1260 form1298 form1463 form1540 form1730 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 10 * h5 + 1 * h6 + 3 * h7 + 7 * h8 + 4 * h9 + 3 * h10 + 11 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 3 * h15 + 4 * h16 + 1 * h17 + 6 * h18 + 1 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 638 would falsify these necessary sign disjuncts. -/
theorem conflict638 (x : Fin 35 → ℝ)
    (h0 : form1687 x < 0)
    (h1 : form1686 x < 0)
    (h2 : 0 < form1684 x)
    (h3 : form1290 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form719 x)
    (h7 : 0 < form717 x)
    (h8 : 0 < form714 x)
    (h9 : 0 < form629 x)
    (h10 : 0 < form627 x)
    (h11 : 0 < form524 x)
    (h12 : 0 < form471 x)
    (h13 : 0 < form179 x)
    (h14 : form1292 x ≤ 0)
    (h15 : 0 ≤ form1353 x)
    (h16 : 0 ≤ form1424 x)
    (h17 : form1585 x ≤ 0)
    (h18 : 0 ≤ form1685 x)
    (h19 : form1700 x ≤ 0)
    : False := by
  unfold form1687 form1686 form1684 form1290 form731 form729 form719 form717 form714 form629 form627 form524 form471 form179 form1292 form1353 form1424 form1585 form1685 form1700 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 4 * h1 + 2 * h2 + 1 * h3 + 3 * h4 + 3 * h5 + 1 * h6 + 4 * h7 + 1 * h8 + 8 * h9 + 5 * h10 + 3 * h11 + 2 * h12 + 1 * h13 + 2 * h14 + 1 * h15 + 2 * h16 + 2 * h17 + 4 * h18 + 4 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 639 would falsify these necessary sign disjuncts. -/
theorem conflict639 (x : Fin 35 → ℝ)
    (h0 : form1687 x < 0)
    (h1 : form1686 x < 0)
    (h2 : 0 < form1684 x)
    (h3 : form1290 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form719 x)
    (h7 : 0 < form717 x)
    (h8 : 0 < form714 x)
    (h9 : 0 < form629 x)
    (h10 : 0 < form627 x)
    (h11 : 0 < form524 x)
    (h12 : 0 < form471 x)
    (h13 : form1292 x ≤ 0)
    (h14 : 0 ≤ form1424 x)
    (h15 : 0 ≤ form1432 x)
    (h16 : form1540 x ≤ 0)
    (h17 : form1585 x ≤ 0)
    (h18 : 0 ≤ form1685 x)
    (h19 : form1700 x ≤ 0)
    : False := by
  unfold form1687 form1686 form1684 form1290 form731 form729 form719 form717 form714 form629 form627 form524 form471 form1292 form1424 form1432 form1540 form1585 form1685 form1700 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 3 * h1 + 2 * h2 + 1 * h3 + 3 * h4 + 3 * h5 + 1 * h6 + 4 * h7 + 1 * h8 + 7 * h9 + 4 * h10 + 3 * h11 + 2 * h12 + 1 * h13 + 2 * h14 + 1 * h15 + 1 * h16 + 2 * h17 + 3 * h18 + 3 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 640 would falsify these necessary sign disjuncts. -/
theorem conflict640 (x : Fin 35 → ℝ)
    (h0 : form1687 x < 0)
    (h1 : form1686 x < 0)
    (h2 : 0 < form1684 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form714 x)
    (h8 : 0 < form629 x)
    (h9 : 0 < form627 x)
    (h10 : 0 < form524 x)
    (h11 : 0 < form471 x)
    (h12 : 0 < form179 x)
    (h13 : form1290 x ≤ 0)
    (h14 : form1292 x ≤ 0)
    (h15 : 0 ≤ form1353 x)
    (h16 : 0 ≤ form1424 x)
    (h17 : form1585 x ≤ 0)
    (h18 : 0 ≤ form1685 x)
    (h19 : form1700 x ≤ 0)
    : False := by
  unfold form1687 form1686 form1684 form731 form729 form719 form717 form714 form629 form627 form524 form471 form179 form1290 form1292 form1353 form1424 form1585 form1685 form1700 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 4 * h1 + 2 * h2 + 3 * h3 + 3 * h4 + 1 * h5 + 4 * h6 + 1 * h7 + 8 * h8 + 5 * h9 + 3 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 2 * h14 + 1 * h15 + 2 * h16 + 2 * h17 + 4 * h18 + 4 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 641 would falsify these necessary sign disjuncts. -/
theorem conflict641 (x : Fin 35 → ℝ)
    (h0 : form1687 x < 0)
    (h1 : form1686 x < 0)
    (h2 : 0 < form1684 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form714 x)
    (h8 : 0 < form629 x)
    (h9 : 0 < form627 x)
    (h10 : 0 < form524 x)
    (h11 : 0 < form471 x)
    (h12 : form1290 x ≤ 0)
    (h13 : form1292 x ≤ 0)
    (h14 : 0 ≤ form1424 x)
    (h15 : 0 ≤ form1432 x)
    (h16 : form1540 x ≤ 0)
    (h17 : form1585 x ≤ 0)
    (h18 : 0 ≤ form1685 x)
    (h19 : form1700 x ≤ 0)
    : False := by
  unfold form1687 form1686 form1684 form731 form729 form719 form717 form714 form629 form627 form524 form471 form1290 form1292 form1424 form1432 form1540 form1585 form1685 form1700 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 3 * h1 + 2 * h2 + 3 * h3 + 3 * h4 + 1 * h5 + 4 * h6 + 1 * h7 + 7 * h8 + 4 * h9 + 3 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 2 * h14 + 1 * h15 + 1 * h16 + 2 * h17 + 3 * h18 + 3 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 642 would falsify these necessary sign disjuncts. -/
theorem conflict642 (x : Fin 35 → ℝ)
    (h0 : form1687 x < 0)
    (h1 : form1686 x < 0)
    (h2 : 0 < form1005 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form629 x)
    (h8 : 0 < form627 x)
    (h9 : 0 < form524 x)
    (h10 : 0 < form471 x)
    (h11 : 0 < form465 x)
    (h12 : form404 x < 0)
    (h13 : form1290 x ≤ 0)
    (h14 : form1292 x ≤ 0)
    (h15 : 0 ≤ form1432 x)
    (h16 : 0 ≤ form1487 x)
    (h17 : 0 ≤ form1540 x)
    (h18 : 0 ≤ form1685 x)
    (h19 : form1700 x ≤ 0)
    : False := by
  unfold form1687 form1686 form1005 form731 form729 form719 form717 form629 form627 form524 form471 form465 form404 form1290 form1292 form1432 form1487 form1540 form1685 form1700 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 5 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 8 * h7 + 3 * h8 + 5 * h9 + 3 * h10 + 4 * h11 + 3 * h12 + 1 * h13 + 6 * h14 + 1 * h15 + 3 * h16 + 2 * h17 + 5 * h18 + 5 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 643 would falsify these necessary sign disjuncts. -/
theorem conflict643 (x : Fin 35 → ℝ)
    (h0 : form1687 x < 0)
    (h1 : 0 < form1685 x)
    (h2 : 0 < form1005 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form629 x)
    (h8 : 0 < form627 x)
    (h9 : 0 < form524 x)
    (h10 : 0 < form522 x)
    (h11 : 0 < form471 x)
    (h12 : 0 < form465 x)
    (h13 : 0 < form179 x)
    (h14 : 0 ≤ form1260 x)
    (h15 : form1400 x ≤ 0)
    (h16 : 0 ≤ form1487 x)
    (h17 : form1540 x ≤ 0)
    (h18 : form1730 x ≤ 0)
    (h19 : 0 ≤ form1745 x)
    : False := by
  unfold form1687 form1685 form1005 form731 form729 form719 form717 form629 form627 form524 form522 form471 form465 form179 form1260 form1400 form1487 form1540 form1730 form1745 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 3 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 3 * h5 + 1 * h6 + 7 * h7 + 7 * h8 + 2 * h9 + 3 * h10 + 6 * h11 + 1 * h12 + 1 * h13 + 3 * h14 + 2 * h15 + 2 * h16 + 6 * h17 + 1 * h18 + 1 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 644 would falsify these necessary sign disjuncts. -/
theorem conflict644 (x : Fin 35 → ℝ)
    (h0 : form1687 x < 0)
    (h1 : 0 < form1685 x)
    (h2 : 0 < form717 x)
    (h3 : 0 < form714 x)
    (h4 : 0 < form629 x)
    (h5 : 0 < form627 x)
    (h6 : 0 < form620 x)
    (h7 : 0 < form615 x)
    (h8 : 0 < form524 x)
    (h9 : 0 < form522 x)
    (h10 : 0 < form519 x)
    (h11 : 0 < form515 x)
    (h12 : 0 < form510 x)
    (h13 : 0 < form471 x)
    (h14 : 0 < form252 x)
    (h15 : 0 < form181 x)
    (h16 : 0 < form179 x)
    (h17 : 0 ≤ form1250 x)
    (h18 : form1348 x ≤ 0)
    (h19 : form1686 x ≤ 0)
    : False := by
  unfold form1687 form1685 form717 form714 form629 form627 form620 form615 form524 form522 form519 form515 form510 form471 form252 form181 form179 form1250 form1348 form1686 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 3 * h1 + 1 * h2 + 1 * h3 + 3 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 2 * h15 + 1 * h16 + 1 * h17 + 1 * h18 + 1 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 645 would falsify these necessary sign disjuncts. -/
theorem conflict645 (x : Fin 35 → ℝ)
    (h0 : form1686 x < 0)
    (h1 : 0 < form1684 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form627 x)
    (h6 : 0 < form620 x)
    (h7 : 0 < form615 x)
    (h8 : 0 < form524 x)
    (h9 : 0 < form522 x)
    (h10 : 0 < form515 x)
    (h11 : 0 < form510 x)
    (h12 : 0 < form465 x)
    (h13 : 0 < form179 x)
    (h14 : form116 x < 0)
    (h15 : form1260 x ≤ 0)
    (h16 : form1290 x ≤ 0)
    (h17 : 0 ≤ form1540 x)
    (h18 : form1685 x ≤ 0)
    (h19 : 0 ≤ form1714 x)
    : False := by
  unfold form1686 form1684 form731 form729 form717 form627 form620 form615 form524 form522 form515 form510 form465 form179 form116 form1260 form1290 form1540 form1685 form1714 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 4 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 6 * h8 + 5 * h9 + 1 * h10 + 1 * h11 + 3 * h12 + 1 * h13 + 1 * h14 + 3 * h15 + 1 * h16 + 1 * h17 + 3 * h18 + 1 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 646 would falsify these necessary sign disjuncts. -/
theorem conflict646 (x : Fin 35 → ℝ)
    (h0 : form1686 x < 0)
    (h1 : 0 < form1684 x)
    (h2 : 0 < form629 x)
    (h3 : 0 < form627 x)
    (h4 : 0 < form620 x)
    (h5 : 0 < form615 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form510 x)
    (h10 : 0 < form471 x)
    (h11 : 0 < form252 x)
    (h12 : 0 < form181 x)
    (h13 : 0 < form179 x)
    (h14 : form116 x < 0)
    (h15 : form100 x < 0)
    (h16 : 0 < form57 x)
    (h17 : 0 ≤ form1250 x)
    (h18 : form1252 x ≤ 0)
    (h19 : 0 ≤ form1685 x)
    : False := by
  unfold form1686 form1684 form629 form627 form620 form615 form524 form522 form515 form510 form471 form252 form181 form179 form116 form100 form57 form1250 form1252 form1685 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 4 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 4 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 1 * h18 + 1 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 647 would falsify these necessary sign disjuncts. -/
theorem conflict647 (x : Fin 35 → ℝ)
    (h0 : form1686 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form629 x)
    (h3 : 0 < form627 x)
    (h4 : 0 < form620 x)
    (h5 : 0 < form615 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form519 x)
    (h9 : 0 < form515 x)
    (h10 : 0 < form510 x)
    (h11 : 0 < form471 x)
    (h12 : 0 < form252 x)
    (h13 : 0 < form181 x)
    (h14 : 0 < form179 x)
    (h15 : 0 < form176 x)
    (h16 : form80 x < 0)
    (h17 : 0 ≤ form1250 x)
    (h18 : form1252 x ≤ 0)
    (h19 : 0 ≤ form1685 x)
    : False := by
  unfold form1686 form719 form629 form627 form620 form615 form524 form522 form519 form515 form510 form471 form252 form181 form179 form176 form80 form1250 form1252 form1685 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 4 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 3 * h6 + 2 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 2 * h13 + 1 * h14 + 1 * h15 + 2 * h16 + 1 * h17 + 1 * h18 + 2 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 648 would falsify these necessary sign disjuncts. -/
theorem conflict648 (x : Fin 35 → ℝ)
    (h0 : 0 < form1685 x)
    (h1 : form1298 x < 0)
    (h2 : 0 < form1260 x)
    (h3 : 0 < form629 x)
    (h4 : 0 < form627 x)
    (h5 : 0 < form620 x)
    (h6 : 0 < form615 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form519 x)
    (h9 : 0 < form515 x)
    (h10 : 0 < form510 x)
    (h11 : 0 < form471 x)
    (h12 : 0 < form252 x)
    (h13 : 0 < form181 x)
    (h14 : 0 < form179 x)
    (h15 : 0 ≤ form1250 x)
    (h16 : form1268 x ≤ 0)
    (h17 : form1540 x ≤ 0)
    (h18 : form1686 x ≤ 0)
    (h19 : form1700 x ≤ 0)
    : False := by
  unfold form1685 form1298 form1260 form629 form627 form620 form615 form522 form519 form515 form510 form471 form252 form181 form179 form1250 form1268 form1540 form1686 form1700 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 1 * h1 + 2 * h2 + 6 * h3 + 4 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 3 * h11 + 1 * h12 + 2 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 2 * h18 + 1 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 649 would falsify these necessary sign disjuncts. -/
theorem conflict649 (x : Fin 35 → ℝ)
    (h0 : 0 < form1685 x)
    (h1 : 0 < form719 x)
    (h2 : 0 < form629 x)
    (h3 : 0 < form627 x)
    (h4 : 0 < form620 x)
    (h5 : 0 < form615 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form519 x)
    (h9 : 0 < form515 x)
    (h10 : 0 < form510 x)
    (h11 : 0 < form465 x)
    (h12 : 0 < form252 x)
    (h13 : 0 < form181 x)
    (h14 : 0 < form179 x)
    (h15 : form116 x < 0)
    (h16 : 0 ≤ form1226 x)
    (h17 : form1268 x ≤ 0)
    (h18 : form1686 x ≤ 0)
    (h19 : 0 ≤ form1738 x)
    : False := by
  unfold form1685 form719 form629 form627 form620 form615 form524 form522 form519 form515 form510 form465 form252 form181 form179 form116 form1226 form1268 form1686 form1738 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 3 * h0 + 2 * h1 + 3 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 4 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 2 * h13 + 1 * h14 + 3 * h15 + 1 * h16 + 1 * h17 + 1 * h18 + 1 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 650 would falsify these necessary sign disjuncts. -/
theorem conflict650 (x : Fin 35 → ℝ)
    (h0 : 0 < form1685 x)
    (h1 : 0 < form719 x)
    (h2 : 0 < form629 x)
    (h3 : 0 < form627 x)
    (h4 : 0 < form620 x)
    (h5 : 0 < form615 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form519 x)
    (h9 : 0 < form515 x)
    (h10 : 0 < form510 x)
    (h11 : 0 < form465 x)
    (h12 : 0 < form252 x)
    (h13 : 0 < form181 x)
    (h14 : 0 < form179 x)
    (h15 : form116 x < 0)
    (h16 : 0 ≤ form1226 x)
    (h17 : form1364 x ≤ 0)
    (h18 : form1686 x ≤ 0)
    (h19 : 0 ≤ form1738 x)
    : False := by
  unfold form1685 form719 form629 form627 form620 form615 form524 form522 form519 form515 form510 form465 form252 form181 form179 form116 form1226 form1364 form1686 form1738 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 1 * h18 + 1 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 651 would falsify these necessary sign disjuncts. -/
theorem conflict651 (x : Fin 35 → ℝ)
    (h0 : form1685 x < 0)
    (h1 : 0 < form629 x)
    (h2 : 0 < form627 x)
    (h3 : 0 < form620 x)
    (h4 : 0 < form615 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form510 x)
    (h8 : 0 < form465 x)
    (h9 : form404 x < 0)
    (h10 : 0 < form179 x)
    (h11 : form116 x < 0)
    (h12 : 0 ≤ form1226 x)
    (h13 : form1290 x ≤ 0)
    (h14 : form1540 x ≤ 0)
    (h15 : 0 ≤ form1562 x)
    (h16 : 0 ≤ form1609 x)
    (h17 : 0 ≤ form1640 x)
    (h18 : 0 ≤ form1732 x)
    (h19 : 0 ≤ form1748 x)
    : False := by
  unfold form1685 form629 form627 form620 form615 form524 form522 form510 form465 form404 form179 form116 form1226 form1290 form1540 form1562 form1609 form1640 form1732 form1748 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 6 * h5 + 5 * h6 + 1 * h7 + 3 * h8 + 5 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 2 * h14 + 4 * h15 + 1 * h16 + 4 * h17 + 2 * h18 + 1 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 652 would falsify these necessary sign disjuncts. -/
theorem conflict652 (x : Fin 35 → ℝ)
    (h0 : form1421 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form627 x)
    (h6 : 0 < form624 x)
    (h7 : 0 < form620 x)
    (h8 : 0 < form615 x)
    (h9 : 0 < form522 x)
    (h10 : 0 < form519 x)
    (h11 : 0 < form515 x)
    (h12 : 0 < form510 x)
    (h13 : 0 < form504 x)
    (h14 : 0 < form471 x)
    (h15 : 0 < form465 x)
    (h16 : 0 < form252 x)
    (h17 : form116 x < 0)
    (h18 : form80 x < 0)
    (h19 : form78 x < 0)
    : False := by
  unfold form1421 form731 form729 form719 form717 form627 form624 form620 form615 form522 form519 form515 form510 form504 form471 form465 form252 form116 form80 form78 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 2 * h10 + 2 * h11 + 2 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 1 * h18 + 1 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 653 would falsify these necessary sign disjuncts. -/
theorem conflict653 (x : Fin 35 → ℝ)
    (h0 : form1341 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form627 x)
    (h6 : 0 < form624 x)
    (h7 : 0 < form620 x)
    (h8 : 0 < form615 x)
    (h9 : 0 < form522 x)
    (h10 : 0 < form519 x)
    (h11 : 0 < form515 x)
    (h12 : 0 < form510 x)
    (h13 : 0 < form504 x)
    (h14 : 0 < form471 x)
    (h15 : 0 < form465 x)
    (h16 : 0 < form252 x)
    (h17 : form116 x < 0)
    (h18 : form80 x < 0)
    (h19 : form78 x < 0)
    : False := by
  unfold form1341 form731 form729 form719 form717 form627 form624 form620 form615 form522 form519 form515 form510 form504 form471 form465 form252 form116 form80 form78 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 2 * h10 + 2 * h11 + 2 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 1 * h18 + 2 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 654 would falsify these necessary sign disjuncts. -/
theorem conflict654 (x : Fin 35 → ℝ)
    (h0 : 0 < form1260 x)
    (h1 : 0 < form719 x)
    (h2 : 0 < form629 x)
    (h3 : 0 < form627 x)
    (h4 : 0 < form620 x)
    (h5 : 0 < form615 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form510 x)
    (h10 : 0 < form471 x)
    (h11 : 0 < form181 x)
    (h12 : 0 < form179 x)
    (h13 : form1268 x ≤ 0)
    (h14 : form1400 x ≤ 0)
    (h15 : 0 ≤ form1487 x)
    (h16 : form1540 x ≤ 0)
    (h17 : 0 ≤ form1686 x)
    (h18 : 0 ≤ form1700 x)
    (h19 : 0 ≤ form1730 x)
    : False := by
  unfold form1260 form719 form629 form627 form620 form615 form524 form522 form515 form510 form471 form181 form179 form1268 form1400 form1487 form1540 form1686 form1700 form1730 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 3 * h0 + 5 * h1 + 3 * h2 + 5 * h3 + 1 * h4 + 1 * h5 + 4 * h6 + 4 * h7 + 1 * h8 + 1 * h9 + 4 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 4 * h14 + 4 * h15 + 6 * h16 + 2 * h17 + 3 * h18 + 1 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 655 would falsify these necessary sign disjuncts. -/
theorem conflict655 (x : Fin 35 → ℝ)
    (h0 : form1238 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form629 x)
    (h6 : 0 < form627 x)
    (h7 : 0 < form624 x)
    (h8 : 0 < form524 x)
    (h9 : 0 < form522 x)
    (h10 : 0 < form519 x)
    (h11 : 0 < form515 x)
    (h12 : 0 < form471 x)
    (h13 : 0 < form465 x)
    (h14 : 0 < form252 x)
    (h15 : 0 < form181 x)
    (h16 : 0 < form179 x)
    (h17 : form116 x < 0)
    (h18 : form80 x < 0)
    (h19 : form78 x < 0)
    : False := by
  unfold form1238 form731 form729 form719 form717 form629 form627 form624 form524 form522 form519 form515 form471 form465 form252 form181 form179 form116 form80 form78 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 3 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 1 * h18 + 1 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 656 would falsify these necessary sign disjuncts. -/
theorem conflict656 (x : Fin 35 → ℝ)
    (h0 : form1213 x < 0)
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
    (h12 : 0 < form519 x)
    (h13 : 0 < form471 x)
    (h14 : 0 < form252 x)
    (h15 : 0 < form181 x)
    (h16 : 0 < form179 x)
    (h17 : form116 x < 0)
    (h18 : form80 x < 0)
    (h19 : form78 x < 0)
    : False := by
  unfold form1213 form731 form729 form719 form717 form629 form627 form624 form620 form615 form524 form522 form519 form471 form252 form181 form179 form116 form80 form78 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 1 * h18 + 1 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 657 would falsify these necessary sign disjuncts. -/
theorem conflict657 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form629 x)
    (h5 : 0 < form627 x)
    (h6 : 0 < form624 x)
    (h7 : 0 < form524 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form519 x)
    (h10 : 0 < form515 x)
    (h11 : 0 < form471 x)
    (h12 : 0 < form465 x)
    (h13 : 0 < form252 x)
    (h14 : 0 < form181 x)
    (h15 : 0 < form179 x)
    (h16 : form116 x < 0)
    (h17 : form80 x < 0)
    (h18 : form78 x < 0)
    (h19 : form1238 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form629 form627 form624 form524 form522 form519 form515 form471 form465 form252 form181 form179 form116 form80 form78 form1238 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 3 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 1 * h18 + 1 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 658 would falsify these necessary sign disjuncts. -/
theorem conflict658 (x : Fin 35 → ℝ)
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
    (h13 : 0 < form471 x)
    (h14 : 0 < form465 x)
    (h15 : 0 < form179 x)
    (h16 : 0 < form176 x)
    (h17 : form1260 x ≤ 0)
    (h18 : form1348 x ≤ 0)
    (h19 : 0 ≤ form1761 x)
    : False := by
  unfold form731 form729 form717 form629 form627 form624 form620 form615 form524 form522 form519 form515 form510 form471 form465 form179 form176 form1260 form1348 form1761 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 3 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 3 * h8 + 6 * h9 + 4 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 3 * h14 + 2 * h15 + 1 * h16 + 2 * h17 + 1 * h18 + 1 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 659 would falsify these necessary sign disjuncts. -/
theorem conflict659 (x : Fin 35 → ℝ)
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
    (h14 : 0 < form179 x)
    (h15 : form1260 x ≤ 0)
    (h16 : form1348 x ≤ 0)
    (h17 : 0 ≤ form1400 x)
    (h18 : form1585 x ≤ 0)
    (h19 : 0 ≤ form1772 x)
    : False := by
  unfold form731 form729 form717 form629 form627 form624 form620 form615 form524 form522 form519 form515 form510 form465 form179 form1260 form1348 form1400 form1585 form1772 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 3 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 4 * h8 + 8 * h9 + 5 * h10 + 1 * h11 + 1 * h12 + 4 * h13 + 1 * h14 + 3 * h15 + 1 * h16 + 1 * h17 + 1 * h18 + 1 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 660 would falsify these necessary sign disjuncts. -/
theorem conflict660 (x : Fin 35 → ℝ)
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
    (h11 : 0 < form510 x)
    (h12 : 0 < form465 x)
    (h13 : 0 < form181 x)
    (h14 : 0 < form179 x)
    (h15 : form1260 x ≤ 0)
    (h16 : form1364 x ≤ 0)
    (h17 : 0 ≤ form1400 x)
    (h18 : 0 ≤ form1554 x)
    (h19 : form1585 x ≤ 0)
    : False := by
  unfold form731 form729 form717 form629 form627 form624 form620 form615 form524 form522 form519 form510 form465 form181 form179 form1260 form1364 form1400 form1554 form1585 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 3 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 1 * h18 + 1 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 661 would falsify these necessary sign disjuncts. -/
theorem conflict661 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form629 x)
    (h2 : 0 < form627 x)
    (h3 : 0 < form624 x)
    (h4 : 0 < form620 x)
    (h5 : 0 < form615 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form519 x)
    (h9 : 0 < form515 x)
    (h10 : 0 < form510 x)
    (h11 : 0 < form471 x)
    (h12 : 0 < form465 x)
    (h13 : 0 < form252 x)
    (h14 : 0 < form181 x)
    (h15 : 0 < form179 x)
    (h16 : 0 < form176 x)
    (h17 : form80 x < 0)
    (h18 : form1252 x ≤ 0)
    (h19 : 0 ≤ form1514 x)
    : False := by
  unfold form719 form629 form627 form624 form620 form615 form524 form522 form519 form515 form510 form471 form465 form252 form181 form179 form176 form80 form1252 form1514 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 3 * h6 + 2 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 2 * h14 + 1 * h15 + 1 * h16 + 2 * h17 + 1 * h18 + 1 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 662 would falsify these necessary sign disjuncts. -/
theorem conflict662 (x : Fin 35 → ℝ)
    (h0 : 0 < form1740 x)
    (h1 : form1688 x < 0)
    (h2 : 0 < form1685 x)
    (h3 : 0 < form1684 x)
    (h4 : 0 < form1320 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form629 x)
    (h7 : 0 < form627 x)
    (h8 : 0 < form620 x)
    (h9 : 0 < form615 x)
    (h10 : 0 < form515 x)
    (h11 : 0 < form510 x)
    (h12 : 0 < form252 x)
    (h13 : 0 < form181 x)
    (h14 : 0 < form179 x)
    (h15 : 0 ≤ form1292 x)
    (h16 : 0 ≤ form1321 x)
    (h17 : form1348 x ≤ 0)
    (h18 : form1424 x ≤ 0)
    (h19 : 0 ≤ form1540 x)
    (h20 : form1686 x ≤ 0)
    : False := by
  unfold form1740 form1688 form1685 form1684 form1320 form717 form629 form627 form620 form615 form515 form510 form252 form181 form179 form1292 form1321 form1348 form1424 form1540 form1686 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 3 * h1 + 3 * h2 + 2 * h3 + 2 * h4 + 1 * h5 + 5 * h6 + 2 * h7 + 4 * h8 + 4 * h9 + 4 * h10 + 4 * h11 + 3 * h12 + 3 * h13 + 1 * h14 + 2 * h15 + 3 * h16 + 4 * h17 + 2 * h18 + 4 * h19 + 5 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 663 would falsify these necessary sign disjuncts. -/
theorem conflict663 (x : Fin 35 → ℝ)
    (h0 : form1687 x < 0)
    (h1 : form1686 x < 0)
    (h2 : 0 < form1684 x)
    (h3 : form1290 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form719 x)
    (h7 : 0 < form717 x)
    (h8 : 0 < form714 x)
    (h9 : 0 < form629 x)
    (h10 : 0 < form627 x)
    (h11 : 0 < form524 x)
    (h12 : 0 < form471 x)
    (h13 : 0 < form181 x)
    (h14 : 0 < form179 x)
    (h15 : 0 ≤ form1258 x)
    (h16 : form1292 x ≤ 0)
    (h17 : 0 ≤ form1424 x)
    (h18 : form1585 x ≤ 0)
    (h19 : 0 ≤ form1685 x)
    (h20 : form1700 x ≤ 0)
    : False := by
  unfold form1687 form1686 form1684 form1290 form731 form729 form719 form717 form714 form629 form627 form524 form471 form181 form179 form1258 form1292 form1424 form1585 form1685 form1700 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 4 * h1 + 2 * h2 + 1 * h3 + 3 * h4 + 3 * h5 + 1 * h6 + 4 * h7 + 1 * h8 + 9 * h9 + 5 * h10 + 4 * h11 + 2 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 2 * h16 + 2 * h17 + 2 * h18 + 4 * h19 + 4 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 664 would falsify these necessary sign disjuncts. -/
theorem conflict664 (x : Fin 35 → ℝ)
    (h0 : form1687 x < 0)
    (h1 : form1686 x < 0)
    (h2 : 0 < form1684 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form714 x)
    (h8 : 0 < form629 x)
    (h9 : 0 < form627 x)
    (h10 : 0 < form524 x)
    (h11 : 0 < form471 x)
    (h12 : 0 < form181 x)
    (h13 : 0 < form179 x)
    (h14 : 0 ≤ form1258 x)
    (h15 : form1290 x ≤ 0)
    (h16 : form1292 x ≤ 0)
    (h17 : 0 ≤ form1424 x)
    (h18 : form1585 x ≤ 0)
    (h19 : 0 ≤ form1685 x)
    (h20 : form1700 x ≤ 0)
    : False := by
  unfold form1687 form1686 form1684 form731 form729 form719 form717 form714 form629 form627 form524 form471 form181 form179 form1258 form1290 form1292 form1424 form1585 form1685 form1700 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 4 * h1 + 2 * h2 + 3 * h3 + 3 * h4 + 1 * h5 + 4 * h6 + 1 * h7 + 9 * h8 + 5 * h9 + 4 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 2 * h16 + 2 * h17 + 2 * h18 + 4 * h19 + 4 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 665 would falsify these necessary sign disjuncts. -/
theorem conflict665 (x : Fin 35 → ℝ)
    (h0 : form1687 x < 0)
    (h1 : form1686 x < 0)
    (h2 : 0 < form1684 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form714 x)
    (h5 : 0 < form629 x)
    (h6 : 0 < form627 x)
    (h7 : 0 < form620 x)
    (h8 : 0 < form615 x)
    (h9 : 0 < form524 x)
    (h10 : 0 < form522 x)
    (h11 : 0 < form515 x)
    (h12 : 0 < form510 x)
    (h13 : 0 < form471 x)
    (h14 : 0 < form465 x)
    (h15 : 0 < form252 x)
    (h16 : 0 < form181 x)
    (h17 : 0 < form179 x)
    (h18 : form1252 x ≤ 0)
    (h19 : 0 ≤ form1585 x)
    (h20 : 0 ≤ form1685 x)
    : False := by
  unfold form1687 form1686 form1684 form717 form714 form629 form627 form620 form615 form524 form522 form515 form510 form471 form465 form252 form181 form179 form1252 form1585 form1685 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 3 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 3 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 2 * h13 + 1 * h14 + 1 * h15 + 2 * h16 + 1 * h17 + 1 * h18 + 1 * h19 + 1 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 666 would falsify these necessary sign disjuncts. -/
theorem conflict666 (x : Fin 35 → ℝ)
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
    (h10 : 0 < form524 x)
    (h11 : 0 < form471 x)
    (h12 : 0 < form465 x)
    (h13 : form404 x < 0)
    (h14 : form1290 x ≤ 0)
    (h15 : form1292 x ≤ 0)
    (h16 : 0 ≤ form1353 x)
    (h17 : 0 ≤ form1487 x)
    (h18 : 0 ≤ form1540 x)
    (h19 : 0 ≤ form1685 x)
    (h20 : form1700 x ≤ 0)
    : False := by
  unfold form1687 form1686 form1013 form1005 form731 form729 form719 form717 form629 form627 form524 form471 form465 form404 form1290 form1292 form1353 form1487 form1540 form1685 form1700 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 6 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 9 * h8 + 5 * h9 + 5 * h10 + 3 * h11 + 4 * h12 + 3 * h13 + 1 * h14 + 7 * h15 + 1 * h16 + 3 * h17 + 3 * h18 + 6 * h19 + 6 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 667 would falsify these necessary sign disjuncts. -/
theorem conflict667 (x : Fin 35 → ℝ)
    (h0 : form1687 x < 0)
    (h1 : 0 < form1685 x)
    (h2 : form1250 x < 0)
    (h3 : 0 < form1005 x)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form719 x)
    (h7 : 0 < form717 x)
    (h8 : 0 < form629 x)
    (h9 : 0 < form627 x)
    (h10 : 0 < form524 x)
    (h11 : 0 < form522 x)
    (h12 : 0 < form471 x)
    (h13 : 0 < form465 x)
    (h14 : 0 < form179 x)
    (h15 : 0 ≤ form1260 x)
    (h16 : form1400 x ≤ 0)
    (h17 : 0 ≤ form1487 x)
    (h18 : form1540 x ≤ 0)
    (h19 : 0 ≤ form1698 x)
    (h20 : form1730 x ≤ 0)
    : False := by
  unfold form1687 form1685 form1250 form1005 form731 form729 form719 form717 form629 form627 form524 form522 form471 form465 form179 form1260 form1400 form1487 form1540 form1698 form1730 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 2 * h5 + 3 * h6 + 2 * h7 + 5 * h8 + 6 * h9 + 3 * h10 + 4 * h11 + 5 * h12 + 2 * h13 + 1 * h14 + 1 * h15 + 2 * h16 + 3 * h17 + 5 * h18 + 1 * h19 + 1 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 668 would falsify these necessary sign disjuncts. -/
theorem conflict668 (x : Fin 35 → ℝ)
    (h0 : form1687 x < 0)
    (h1 : 0 < form1685 x)
    (h2 : 0 < form717 x)
    (h3 : 0 < form714 x)
    (h4 : 0 < form629 x)
    (h5 : 0 < form627 x)
    (h6 : 0 < form620 x)
    (h7 : 0 < form615 x)
    (h8 : 0 < form524 x)
    (h9 : 0 < form522 x)
    (h10 : 0 < form519 x)
    (h11 : 0 < form515 x)
    (h12 : 0 < form510 x)
    (h13 : 0 < form471 x)
    (h14 : 0 < form465 x)
    (h15 : 0 < form252 x)
    (h16 : 0 < form181 x)
    (h17 : 0 < form179 x)
    (h18 : form1252 x ≤ 0)
    (h19 : 0 ≤ form1321 x)
    (h20 : form1686 x ≤ 0)
    : False := by
  unfold form1687 form1685 form717 form714 form629 form627 form620 form615 form524 form522 form519 form515 form510 form471 form465 form252 form181 form179 form1252 form1321 form1686 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 3 * h1 + 1 * h2 + 1 * h3 + 3 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 2 * h16 + 1 * h17 + 1 * h18 + 1 * h19 + 1 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 669 would falsify these necessary sign disjuncts. -/
theorem conflict669 (x : Fin 35 → ℝ)
    (h0 : form1686 x < 0)
    (h1 : 0 < form1684 x)
    (h2 : 0 < form1321 x)
    (h3 : form1256 x < 0)
    (h4 : 0 < form717 x)
    (h5 : 0 < form629 x)
    (h6 : 0 < form627 x)
    (h7 : 0 < form620 x)
    (h8 : 0 < form615 x)
    (h9 : 0 < form524 x)
    (h10 : 0 < form522 x)
    (h11 : 0 < form515 x)
    (h12 : 0 < form510 x)
    (h13 : 0 < form465 x)
    (h14 : 0 < form252 x)
    (h15 : 0 < form181 x)
    (h16 : 0 < form179 x)
    (h17 : form1252 x ≤ 0)
    (h18 : form1260 x ≤ 0)
    (h19 : 0 ≤ form1540 x)
    (h20 : form1685 x ≤ 0)
    : False := by
  unfold form1686 form1684 form1321 form1256 form717 form629 form627 form620 form615 form524 form522 form515 form510 form465 form252 form181 form179 form1252 form1260 form1540 form1685 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 3 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 2 * h6 + 2 * h7 + 2 * h8 + 5 * h9 + 4 * h10 + 2 * h11 + 2 * h12 + 2 * h13 + 2 * h14 + 2 * h15 + 2 * h16 + 1 * h17 + 2 * h18 + 2 * h19 + 1 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 670 would falsify these necessary sign disjuncts. -/
theorem conflict670 (x : Fin 35 → ℝ)
    (h0 : form1686 x < 0)
    (h1 : 0 < form1260 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form629 x)
    (h7 : 0 < form627 x)
    (h8 : 0 < form620 x)
    (h9 : 0 < form615 x)
    (h10 : 0 < form524 x)
    (h11 : 0 < form515 x)
    (h12 : 0 < form510 x)
    (h13 : 0 < form471 x)
    (h14 : 0 < form252 x)
    (h15 : 0 < form181 x)
    (h16 : form1284 x ≤ 0)
    (h17 : 0 ≤ form1487 x)
    (h18 : form1540 x ≤ 0)
    (h19 : 0 ≤ form1685 x)
    (h20 : form1700 x ≤ 0)
    : False := by
  unfold form1686 form1260 form731 form729 form719 form717 form629 form627 form620 form615 form524 form515 form510 form471 form252 form181 form1284 form1487 form1540 form1685 form1700 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 5 * h6 + 3 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 3 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 1 * h18 + 2 * h19 + 1 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 671 would falsify these necessary sign disjuncts. -/
theorem conflict671 (x : Fin 35 → ℝ)
    (h0 : 0 < form1684 x)
    (h1 : form1487 x < 0)
    (h2 : 0 < form629 x)
    (h3 : 0 < form627 x)
    (h4 : 0 < form620 x)
    (h5 : 0 < form615 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form510 x)
    (h10 : 0 < form471 x)
    (h11 : 0 < form465 x)
    (h12 : 0 < form252 x)
    (h13 : 0 < form181 x)
    (h14 : 0 < form179 x)
    (h15 : 0 ≤ form1250 x)
    (h16 : form1268 x ≤ 0)
    (h17 : 0 ≤ form1400 x)
    (h18 : form1540 x ≤ 0)
    (h19 : form1685 x ≤ 0)
    (h20 : 0 ≤ form1700 x)
    : False := by
  unfold form1684 form1487 form629 form627 form620 form615 form524 form522 form515 form510 form471 form465 form252 form181 form179 form1250 form1268 form1400 form1540 form1685 form1700 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 3 * h0 + 1 * h1 + 2 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 5 * h6 + 5 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 2 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 1 * h18 + 1 * h19 + 1 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 672 would falsify these necessary sign disjuncts. -/
theorem conflict672 (x : Fin 35 → ℝ)
    (h0 : 0 < form965 x)
    (h1 : 0 < form734 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form627 x)
    (h4 : 0 < form624 x)
    (h5 : 0 < form620 x)
    (h6 : 0 < form615 x)
    (h7 : 0 < form524 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form519 x)
    (h10 : 0 < form515 x)
    (h11 : 0 < form510 x)
    (h12 : 0 < form465 x)
    (h13 : 0 < form181 x)
    (h14 : 0 < form179 x)
    (h15 : form80 x < 0)
    (h16 : 0 ≤ form1226 x)
    (h17 : form1364 x ≤ 0)
    (h18 : form1562 x ≤ 0)
    (h19 : form1585 x ≤ 0)
    (h20 : 0 ≤ form1732 x)
    : False := by
  unfold form965 form734 form731 form627 form624 form620 form615 form524 form522 form519 form515 form510 form465 form181 form179 form80 form1226 form1364 form1562 form1585 form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 4 * h7 + 4 * h8 + 3 * h9 + 1 * h10 + 1 * h11 + 3 * h12 + 2 * h13 + 1 * h14 + 3 * h15 + 2 * h16 + 1 * h17 + 2 * h18 + 1 * h19 + 2 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 673 would falsify these necessary sign disjuncts. -/
theorem conflict673 (x : Fin 35 → ℝ)
    (h0 : 0 < form1744 x)
    (h1 : form1730 x < 0)
    (h2 : form1687 x < 0)
    (h3 : 0 < form1005 x)
    (h4 : form931 x < 0)
    (h5 : 0 < form731 x)
    (h6 : 0 < form729 x)
    (h7 : 0 < form719 x)
    (h8 : 0 < form714 x)
    (h9 : 0 < form629 x)
    (h10 : 0 < form627 x)
    (h11 : 0 < form524 x)
    (h12 : 0 < form522 x)
    (h13 : 0 < form471 x)
    (h14 : 0 < form252 x)
    (h15 : form116 x < 0)
    (h16 : form1400 x ≤ 0)
    (h17 : 0 ≤ form1487 x)
    (h18 : form1540 x ≤ 0)
    (h19 : 0 ≤ form1686 x)
    (h20 : 0 ≤ form1700 x)
    (h21 : form1772 x ≤ 0)
    : False := by
  unfold form1744 form1730 form1687 form1005 form931 form731 form729 form719 form714 form629 form627 form524 form522 form471 form252 form116 form1400 form1487 form1540 form1686 form1700 form1772 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 3 * h1 + 3 * h2 + 2 * h3 + 4 * h4 + 1 * h5 + 1 * h6 + 3 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 3 * h11 + 3 * h12 + 2 * h13 + 2 * h14 + 2 * h15 + 1 * h16 + 5 * h17 + 5 * h18 + 2 * h19 + 1 * h20 + 1 * h21
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 674 would falsify these necessary sign disjuncts. -/
theorem conflict674 (x : Fin 35 → ℝ)
    (h0 : 0 < form1700 x)
    (h1 : 0 < form1685 x)
    (h2 : form1256 x < 0)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form629 x)
    (h6 : 0 < form627 x)
    (h7 : 0 < form620 x)
    (h8 : 0 < form615 x)
    (h9 : 0 < form522 x)
    (h10 : 0 < form519 x)
    (h11 : 0 < form515 x)
    (h12 : 0 < form510 x)
    (h13 : 0 < form471 x)
    (h14 : 0 < form465 x)
    (h15 : 0 < form252 x)
    (h16 : 0 < form181 x)
    (h17 : 0 < form179 x)
    (h18 : 0 ≤ form1226 x)
    (h19 : form1252 x ≤ 0)
    (h20 : form1540 x ≤ 0)
    (h21 : form1684 x ≤ 0)
    : False := by
  unfold form1700 form1685 form1256 form719 form717 form629 form627 form620 form615 form522 form519 form515 form510 form471 form465 form252 form181 form179 form1226 form1252 form1540 form1684 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 8 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 4 * h5 + 4 * h6 + 2 * h7 + 2 * h8 + 8 * h9 + 9 * h10 + 2 * h11 + 2 * h12 + 2 * h13 + 4 * h14 + 2 * h15 + 4 * h16 + 2 * h17 + 2 * h18 + 1 * h19 + 2 * h20 + 4 * h21
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 675 would falsify these necessary sign disjuncts. -/
theorem conflict675 (x : Fin 35 → ℝ)
    (h0 : form1688 x < 0)
    (h1 : 0 < form1684 x)
    (h2 : 0 < form1596 x)
    (h3 : form824 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form627 x)
    (h8 : 0 < form620 x)
    (h9 : 0 < form615 x)
    (h10 : 0 < form524 x)
    (h11 : 0 < form522 x)
    (h12 : 0 < form515 x)
    (h13 : 0 < form510 x)
    (h14 : 0 < form465 x)
    (h15 : 0 < form252 x)
    (h16 : 0 < form179 x)
    (h17 : 0 ≤ form1258 x)
    (h18 : form1260 x ≤ 0)
    (h19 : form1290 x ≤ 0)
    (h20 : 0 ≤ form1424 x)
    (h21 : form1685 x ≤ 0)
    : False := by
  unfold form1688 form1684 form1596 form824 form731 form729 form717 form627 form620 form615 form524 form522 form515 form510 form465 form252 form179 form1258 form1260 form1290 form1424 form1685 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 5 * h1 + 1 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 3 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 10 * h10 + 9 * h11 + 1 * h12 + 1 * h13 + 4 * h14 + 1 * h15 + 2 * h16 + 1 * h17 + 5 * h18 + 2 * h19 + 2 * h20 + 5 * h21
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 676 would falsify these necessary sign disjuncts. -/
theorem conflict676 (x : Fin 35 → ℝ)
    (h0 : form1687 x < 0)
    (h1 : form1686 x < 0)
    (h2 : 0 < form1260 x)
    (h3 : 0 < form1005 x)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form717 x)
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
    (h17 : form1348 x ≤ 0)
    (h18 : 0 ≤ form1487 x)
    (h19 : form1540 x ≤ 0)
    (h20 : 0 ≤ form1685 x)
    (h21 : form1700 x ≤ 0)
    : False := by
  unfold form1687 form1686 form1260 form1005 form731 form729 form717 form629 form627 form620 form615 form515 form510 form471 form252 form181 form179 form1348 form1487 form1540 form1685 form1700 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 3 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 7 * h7 + 5 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 4 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 1 * h18 + 1 * h19 + 4 * h20 + 2 * h21
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 677 would falsify these necessary sign disjuncts. -/
theorem conflict677 (x : Fin 35 → ℝ)
    (h0 : form1687 x < 0)
    (h1 : 0 < form1685 x)
    (h2 : 0 < form717 x)
    (h3 : 0 < form714 x)
    (h4 : 0 < form629 x)
    (h5 : 0 < form627 x)
    (h6 : 0 < form620 x)
    (h7 : 0 < form615 x)
    (h8 : 0 < form524 x)
    (h9 : 0 < form519 x)
    (h10 : 0 < form515 x)
    (h11 : 0 < form510 x)
    (h12 : 0 < form471 x)
    (h13 : 0 < form252 x)
    (h14 : 0 < form181 x)
    (h15 : 0 < form179 x)
    (h16 : 0 ≤ form1250 x)
    (h17 : form1292 x ≤ 0)
    (h18 : form1348 x ≤ 0)
    (h19 : 0 ≤ form1540 x)
    (h20 : form1686 x ≤ 0)
    (h21 : form1700 x ≤ 0)
    : False := by
  unfold form1687 form1685 form717 form714 form629 form627 form620 form615 form524 form519 form515 form510 form471 form252 form181 form179 form1250 form1292 form1348 form1540 form1686 form1700 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 5 * h1 + 1 * h2 + 1 * h3 + 5 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 2 * h14 + 1 * h15 + 1 * h16 + 2 * h17 + 1 * h18 + 2 * h19 + 3 * h20 + 2 * h21
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 678 would falsify these necessary sign disjuncts. -/
theorem conflict678 (x : Fin 35 → ℝ)
    (h0 : form1687 x < 0)
    (h1 : 0 < form1260 x)
    (h2 : 0 < form1005 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form629 x)
    (h5 : 0 < form627 x)
    (h6 : 0 < form620 x)
    (h7 : 0 < form615 x)
    (h8 : 0 < form524 x)
    (h9 : 0 < form522 x)
    (h10 : 0 < form515 x)
    (h11 : 0 < form510 x)
    (h12 : 0 < form471 x)
    (h13 : 0 < form181 x)
    (h14 : 0 < form179 x)
    (h15 : form1252 x ≤ 0)
    (h16 : form1400 x ≤ 0)
    (h17 : 0 ≤ form1487 x)
    (h18 : form1540 x ≤ 0)
    (h19 : 0 ≤ form1686 x)
    (h20 : 0 ≤ form1700 x)
    (h21 : 0 ≤ form1730 x)
    : False := by
  unfold form1687 form1260 form1005 form719 form629 form627 form620 form615 form524 form522 form515 form510 form471 form181 form179 form1252 form1400 form1487 form1540 form1686 form1700 form1730 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 5 * h1 + 1 * h2 + 9 * h3 + 4 * h4 + 8 * h5 + 1 * h6 + 1 * h7 + 7 * h8 + 7 * h9 + 1 * h10 + 1 * h11 + 7 * h12 + 3 * h13 + 1 * h14 + 1 * h15 + 8 * h16 + 8 * h17 + 12 * h18 + 5 * h19 + 6 * h20 + 1 * h21
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 679 would falsify these necessary sign disjuncts. -/
theorem conflict679 (x : Fin 35 → ℝ)
    (h0 : form1686 x < 0)
    (h1 : 0 < form1684 x)
    (h2 : 0 < form978 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form627 x)
    (h6 : 0 < form620 x)
    (h7 : 0 < form615 x)
    (h8 : 0 < form524 x)
    (h9 : 0 < form522 x)
    (h10 : 0 < form515 x)
    (h11 : 0 < form510 x)
    (h12 : 0 < form465 x)
    (h13 : 0 < form252 x)
    (h14 : 0 < form179 x)
    (h15 : form116 x < 0)
    (h16 : 0 < form15 x)
    (h17 : form1260 x ≤ 0)
    (h18 : form1348 x ≤ 0)
    (h19 : 0 ≤ form1487 x)
    (h20 : 0 ≤ form1540 x)
    (h21 : form1685 x ≤ 0)
    : False := by
  unfold form1686 form1684 form978 form731 form729 form627 form620 form615 form524 form522 form515 form510 form465 form252 form179 form116 form15 form1260 form1348 form1487 form1540 form1685 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 3 * h8 + 3 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 2 * h16 + 2 * h17 + 1 * h18 + 1 * h19 + 1 * h20 + 2 * h21
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 680 would falsify these necessary sign disjuncts. -/
theorem conflict680 (x : Fin 35 → ℝ)
    (h0 : form1686 x < 0)
    (h1 : 0 < form964 x)
    (h2 : 0 < form734 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form629 x)
    (h7 : 0 < form627 x)
    (h8 : 0 < form620 x)
    (h9 : 0 < form615 x)
    (h10 : 0 < form524 x)
    (h11 : 0 < form522 x)
    (h12 : 0 < form510 x)
    (h13 : 0 < form179 x)
    (h14 : 0 < form15 x)
    (h15 : form1260 x ≤ 0)
    (h16 : form1348 x ≤ 0)
    (h17 : 0 ≤ form1424 x)
    (h18 : 0 ≤ form1540 x)
    (h19 : form1585 x ≤ 0)
    (h20 : 0 ≤ form1685 x)
    (h21 : form1700 x ≤ 0)
    : False := by
  unfold form1686 form964 form734 form731 form729 form717 form629 form627 form620 form615 form524 form522 form510 form179 form15 form1260 form1348 form1424 form1540 form1585 form1685 form1700 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 3 * h3 + 2 * h4 + 2 * h5 + 2 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 2 * h14 + 2 * h15 + 1 * h16 + 2 * h17 + 1 * h18 + 1 * h19 + 1 * h20 + 1 * h21
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 681 would falsify these necessary sign disjuncts. -/
theorem conflict681 (x : Fin 35 → ℝ)
    (h0 : 0 < form1260 x)
    (h1 : 0 < form719 x)
    (h2 : 0 < form629 x)
    (h3 : 0 < form627 x)
    (h4 : 0 < form620 x)
    (h5 : 0 < form615 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form510 x)
    (h9 : 0 < form471 x)
    (h10 : form404 x < 0)
    (h11 : 0 < form252 x)
    (h12 : 0 < form181 x)
    (h13 : 0 < form179 x)
    (h14 : form116 x < 0)
    (h15 : 0 ≤ form1250 x)
    (h16 : form1268 x ≤ 0)
    (h17 : 0 ≤ form1463 x)
    (h18 : 0 ≤ form1540 x)
    (h19 : form1686 x ≤ 0)
    (h20 : form1700 x ≤ 0)
    (h21 : form1756 x ≤ 0)
    : False := by
  unfold form1260 form719 form629 form627 form620 form615 form524 form515 form510 form471 form404 form252 form181 form179 form116 form1250 form1268 form1463 form1540 form1686 form1700 form1756 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 3 * h0 + 1 * h1 + 11 * h2 + 5 * h3 + 1 * h4 + 1 * h5 + 4 * h6 + 1 * h7 + 1 * h8 + 4 * h9 + 8 * h10 + 4 * h11 + 5 * h12 + 4 * h13 + 4 * h14 + 4 * h15 + 1 * h16 + 8 * h17 + 2 * h18 + 6 * h19 + 5 * h20 + 3 * h21
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 682 would falsify these necessary sign disjuncts. -/
theorem conflict682 (x : Fin 35 → ℝ)
    (h0 : 0 < form965 x)
    (h1 : 0 < form793 x)
    (h2 : 0 < form734 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form627 x)
    (h5 : 0 < form624 x)
    (h6 : 0 < form620 x)
    (h7 : 0 < form615 x)
    (h8 : 0 < form524 x)
    (h9 : 0 < form519 x)
    (h10 : 0 < form515 x)
    (h11 : 0 < form510 x)
    (h12 : 0 < form181 x)
    (h13 : form100 x < 0)
    (h14 : form80 x < 0)
    (h15 : 0 ≤ form1226 x)
    (h16 : 0 ≤ form1260 x)
    (h17 : form1290 x ≤ 0)
    (h18 : form1562 x ≤ 0)
    (h19 : form1585 x ≤ 0)
    (h20 : 0 ≤ form1732 x)
    (h21 : form1748 x ≤ 0)
    : False := by
  unfold form965 form793 form734 form731 form627 form624 form620 form615 form524 form519 form515 form510 form181 form100 form80 form1226 form1260 form1290 form1562 form1585 form1732 form1748 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 4 * h1 + 1 * h2 + 1 * h3 + 3 * h4 + 3 * h5 + 1 * h6 + 1 * h7 + 5 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 3 * h12 + 1 * h13 + 4 * h14 + 4 * h15 + 2 * h16 + 1 * h17 + 3 * h18 + 3 * h19 + 3 * h20 + 2 * h21
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 683 would falsify these necessary sign disjuncts. -/
theorem conflict683 (x : Fin 35 → ℝ)
    (h0 : 0 < form1744 x)
    (h1 : form1687 x < 0)
    (h2 : 0 < form1684 x)
    (h3 : 0 < form1596 x)
    (h4 : form824 x < 0)
    (h5 : 0 < form731 x)
    (h6 : 0 < form729 x)
    (h7 : 0 < form717 x)
    (h8 : 0 < form714 x)
    (h9 : 0 < form629 x)
    (h10 : 0 < form627 x)
    (h11 : 0 < form620 x)
    (h12 : 0 < form615 x)
    (h13 : 0 < form524 x)
    (h14 : 0 < form522 x)
    (h15 : 0 < form515 x)
    (h16 : 0 < form510 x)
    (h17 : form1260 x ≤ 0)
    (h18 : form1290 x ≤ 0)
    (h19 : 0 ≤ form1424 x)
    (h20 : form1540 x ≤ 0)
    (h21 : form1585 x ≤ 0)
    (h22 : form1700 x ≤ 0)
    : False := by
  unfold form1744 form1687 form1684 form1596 form824 form731 form729 form717 form714 form629 form627 form620 form615 form524 form522 form515 form510 form1260 form1290 form1424 form1540 form1585 form1700 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 4 * h2 + 3 * h3 + 2 * h4 + 4 * h5 + 4 * h6 + 4 * h7 + 1 * h8 + 7 * h9 + 5 * h10 + 1 * h11 + 1 * h12 + 8 * h13 + 4 * h14 + 1 * h15 + 1 * h16 + 2 * h17 + 1 * h18 + 5 * h19 + 4 * h20 + 4 * h21 + 2 * h22
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 684 would falsify these necessary sign disjuncts. -/
theorem conflict684 (x : Fin 35 → ℝ)
    (h0 : form1687 x < 0)
    (h1 : form1686 x < 0)
    (h2 : 0 < form1260 x)
    (h3 : 0 < form1005 x)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form719 x)
    (h7 : 0 < form717 x)
    (h8 : 0 < form629 x)
    (h9 : 0 < form627 x)
    (h10 : 0 < form620 x)
    (h11 : 0 < form615 x)
    (h12 : 0 < form515 x)
    (h13 : 0 < form510 x)
    (h14 : 0 < form471 x)
    (h15 : 0 < form252 x)
    (h16 : 0 < form181 x)
    (h17 : 0 < form179 x)
    (h18 : form1252 x ≤ 0)
    (h19 : 0 ≤ form1487 x)
    (h20 : form1540 x ≤ 0)
    (h21 : 0 ≤ form1685 x)
    (h22 : form1700 x ≤ 0)
    : False := by
  unfold form1687 form1686 form1260 form1005 form731 form729 form719 form717 form629 form627 form620 form615 form515 form510 form471 form252 form181 form179 form1252 form1487 form1540 form1685 form1700 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 3 * h1 + 3 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 10 * h8 + 7 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 6 * h14 + 1 * h15 + 2 * h16 + 1 * h17 + 1 * h18 + 1 * h19 + 3 * h20 + 6 * h21 + 2 * h22
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 685 would falsify these necessary sign disjuncts. -/
theorem conflict685 (x : Fin 35 → ℝ)
    (h0 : form1687 x < 0)
    (h1 : form1686 x < 0)
    (h2 : 0 < form1005 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form629 x)
    (h8 : 0 < form627 x)
    (h9 : 0 < form620 x)
    (h10 : 0 < form615 x)
    (h11 : 0 < form524 x)
    (h12 : 0 < form510 x)
    (h13 : 0 < form471 x)
    (h14 : 0 < form465 x)
    (h15 : form404 x < 0)
    (h16 : form1290 x ≤ 0)
    (h17 : form1292 x ≤ 0)
    (h18 : 0 ≤ form1487 x)
    (h19 : 0 ≤ form1540 x)
    (h20 : 0 ≤ form1648 x)
    (h21 : 0 ≤ form1685 x)
    (h22 : form1700 x ≤ 0)
    : False := by
  unfold form1687 form1686 form1005 form731 form729 form719 form717 form629 form627 form620 form615 form524 form510 form471 form465 form404 form1290 form1292 form1487 form1540 form1648 form1685 form1700 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 6 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 10 * h7 + 5 * h8 + 1 * h9 + 1 * h10 + 5 * h11 + 1 * h12 + 4 * h13 + 4 * h14 + 3 * h15 + 1 * h16 + 6 * h17 + 3 * h18 + 2 * h19 + 1 * h20 + 6 * h21 + 5 * h22
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 686 would falsify these necessary sign disjuncts. -/
theorem conflict686 (x : Fin 35 → ℝ)
    (h0 : form1687 x < 0)
    (h1 : 0 < form1685 x)
    (h2 : form1298 x < 0)
    (h3 : 0 < form1260 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form714 x)
    (h6 : 0 < form629 x)
    (h7 : 0 < form627 x)
    (h8 : 0 < form620 x)
    (h9 : 0 < form615 x)
    (h10 : 0 < form522 x)
    (h11 : 0 < form519 x)
    (h12 : 0 < form515 x)
    (h13 : 0 < form510 x)
    (h14 : 0 < form471 x)
    (h15 : 0 < form252 x)
    (h16 : 0 < form181 x)
    (h17 : 0 < form179 x)
    (h18 : 0 ≤ form1250 x)
    (h19 : form1252 x ≤ 0)
    (h20 : form1540 x ≤ 0)
    (h21 : form1686 x ≤ 0)
    (h22 : form1700 x ≤ 0)
    : False := by
  unfold form1687 form1685 form1298 form1260 form717 form714 form629 form627 form620 form615 form522 form519 form515 form510 form471 form252 form181 form179 form1250 form1252 form1540 form1686 form1700 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 6 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 7 * h6 + 4 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 3 * h14 + 1 * h15 + 3 * h16 + 1 * h17 + 1 * h18 + 1 * h19 + 1 * h20 + 2 * h21 + 1 * h22
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 687 would falsify these necessary sign disjuncts. -/
theorem conflict687 (x : Fin 35 → ℝ)
    (h0 : form1687 x < 0)
    (h1 : 0 < form1685 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form714 x)
    (h5 : 0 < form629 x)
    (h6 : 0 < form627 x)
    (h7 : 0 < form620 x)
    (h8 : 0 < form615 x)
    (h9 : 0 < form524 x)
    (h10 : 0 < form522 x)
    (h11 : 0 < form519 x)
    (h12 : 0 < form515 x)
    (h13 : 0 < form510 x)
    (h14 : 0 < form465 x)
    (h15 : 0 < form252 x)
    (h16 : 0 < form181 x)
    (h17 : 0 < form179 x)
    (h18 : form116 x < 0)
    (h19 : 0 ≤ form1226 x)
    (h20 : form1252 x ≤ 0)
    (h21 : form1686 x ≤ 0)
    (h22 : 0 ≤ form1738 x)
    : False := by
  unfold form1687 form1685 form719 form717 form714 form629 form627 form620 form615 form524 form522 form519 form515 form510 form465 form252 form181 form179 form116 form1226 form1252 form1686 form1738 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 5 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 4 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 5 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 3 * h16 + 1 * h17 + 3 * h18 + 1 * h19 + 1 * h20 + 1 * h21 + 1 * h22
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 688 would falsify these necessary sign disjuncts. -/
theorem conflict688 (x : Fin 35 → ℝ)
    (h0 : form1687 x < 0)
    (h1 : 0 < form1685 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form714 x)
    (h5 : 0 < form629 x)
    (h6 : 0 < form627 x)
    (h7 : 0 < form620 x)
    (h8 : 0 < form615 x)
    (h9 : 0 < form524 x)
    (h10 : 0 < form522 x)
    (h11 : 0 < form519 x)
    (h12 : 0 < form515 x)
    (h13 : 0 < form510 x)
    (h14 : 0 < form465 x)
    (h15 : 0 < form252 x)
    (h16 : 0 < form181 x)
    (h17 : 0 < form179 x)
    (h18 : form116 x < 0)
    (h19 : 0 ≤ form1226 x)
    (h20 : form1348 x ≤ 0)
    (h21 : form1686 x ≤ 0)
    (h22 : 0 ≤ form1738 x)
    : False := by
  unfold form1687 form1685 form719 form717 form714 form629 form627 form620 form615 form524 form522 form519 form515 form510 form465 form252 form181 form179 form116 form1226 form1348 form1686 form1738 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 3 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 3 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 3 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 2 * h16 + 1 * h17 + 1 * h18 + 1 * h19 + 1 * h20 + 1 * h21 + 1 * h22
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 689 would falsify these necessary sign disjuncts. -/
theorem conflict689 (x : Fin 35 → ℝ)
    (h0 : form1687 x < 0)
    (h1 : 0 < form1684 x)
    (h2 : form1487 x < 0)
    (h3 : 0 < form717 x)
    (h4 : 0 < form714 x)
    (h5 : 0 < form629 x)
    (h6 : 0 < form627 x)
    (h7 : 0 < form620 x)
    (h8 : 0 < form615 x)
    (h9 : 0 < form524 x)
    (h10 : 0 < form522 x)
    (h11 : 0 < form515 x)
    (h12 : 0 < form510 x)
    (h13 : 0 < form471 x)
    (h14 : 0 < form465 x)
    (h15 : 0 < form252 x)
    (h16 : 0 < form181 x)
    (h17 : 0 < form179 x)
    (h18 : 0 ≤ form1250 x)
    (h19 : form1252 x ≤ 0)
    (h20 : 0 ≤ form1400 x)
    (h21 : form1540 x ≤ 0)
    (h22 : 0 ≤ form1700 x)
    : False := by
  unfold form1687 form1684 form1487 form717 form714 form629 form627 form620 form615 form524 form522 form515 form510 form471 form465 form252 form181 form179 form1250 form1252 form1400 form1540 form1700 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 4 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 3 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 6 * h9 + 5 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 2 * h14 + 1 * h15 + 3 * h16 + 1 * h17 + 1 * h18 + 1 * h19 + 1 * h20 + 1 * h21 + 1 * h22
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 690 would falsify these necessary sign disjuncts. -/
theorem conflict690 (x : Fin 35 → ℝ)
    (h0 : form1687 x < 0)
    (h1 : form1436 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form714 x)
    (h7 : 0 < form629 x)
    (h8 : 0 < form627 x)
    (h9 : 0 < form620 x)
    (h10 : 0 < form615 x)
    (h11 : 0 < form524 x)
    (h12 : 0 < form519 x)
    (h13 : 0 < form515 x)
    (h14 : 0 < form510 x)
    (h15 : 0 < form471 x)
    (h16 : form1290 x ≤ 0)
    (h17 : 0 ≤ form1292 x)
    (h18 : form1321 x ≤ 0)
    (h19 : 0 ≤ form1424 x)
    (h20 : form1686 x ≤ 0)
    (h21 : form1700 x ≤ 0)
    (h22 : 0 ≤ form1776 x)
    : False := by
  unfold form1687 form1436 form731 form729 form719 form717 form714 form629 form627 form620 form615 form524 form519 form515 form510 form471 form1290 form1292 form1321 form1424 form1686 form1700 form1776 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 8 * h1 + 4 * h2 + 4 * h3 + 1 * h4 + 5 * h5 + 1 * h6 + 12 * h7 + 7 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 3 * h12 + 1 * h13 + 1 * h14 + 6 * h15 + 1 * h16 + 6 * h17 + 3 * h18 + 3 * h19 + 6 * h20 + 5 * h21 + 1 * h22
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 691 would falsify these necessary sign disjuncts. -/
theorem conflict691 (x : Fin 35 → ℝ)
    (h0 : form1686 x < 0)
    (h1 : 0 < form1260 x)
    (h2 : form1256 x < 0)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form629 x)
    (h6 : 0 < form627 x)
    (h7 : 0 < form620 x)
    (h8 : 0 < form615 x)
    (h9 : 0 < form524 x)
    (h10 : 0 < form515 x)
    (h11 : 0 < form510 x)
    (h12 : 0 < form471 x)
    (h13 : 0 < form465 x)
    (h14 : form404 x < 0)
    (h15 : 0 < form181 x)
    (h16 : 0 < form179 x)
    (h17 : form1252 x ≤ 0)
    (h18 : 0 ≤ form1487 x)
    (h19 : form1556 x ≤ 0)
    (h20 : 0 ≤ form1685 x)
    (h21 : form1700 x ≤ 0)
    (h22 : 0 ≤ form1730 x)
    : False := by
  unfold form1686 form1260 form1256 form719 form717 form629 form627 form620 form615 form524 form515 form510 form471 form465 form404 form181 form179 form1252 form1487 form1556 form1685 form1700 form1730 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 5 * h0 + 3 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 14 * h5 + 9 * h6 + 2 * h7 + 2 * h8 + 3 * h9 + 2 * h10 + 2 * h11 + 7 * h12 + 1 * h13 + 2 * h14 + 4 * h15 + 2 * h16 + 1 * h17 + 2 * h18 + 2 * h19 + 7 * h20 + 3 * h21 + 2 * h22
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 692 would falsify these necessary sign disjuncts. -/
theorem conflict692 (x : Fin 35 → ℝ)
    (h0 : form1686 x < 0)
    (h1 : 0 < form1260 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form629 x)
    (h7 : 0 < form627 x)
    (h8 : 0 < form620 x)
    (h9 : 0 < form615 x)
    (h10 : 0 < form524 x)
    (h11 : 0 < form522 x)
    (h12 : 0 < form515 x)
    (h13 : 0 < form510 x)
    (h14 : 0 < form471 x)
    (h15 : 0 < form252 x)
    (h16 : 0 < form181 x)
    (h17 : 0 < form179 x)
    (h18 : form1268 x ≤ 0)
    (h19 : 0 ≤ form1487 x)
    (h20 : form1540 x ≤ 0)
    (h21 : 0 ≤ form1685 x)
    (h22 : form1700 x ≤ 0)
    : False := by
  unfold form1686 form1260 form731 form729 form719 form717 form629 form627 form620 form615 form524 form522 form515 form510 form471 form252 form181 form179 form1268 form1487 form1540 form1685 form1700 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 5 * h6 + 4 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 3 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 1 * h18 + 1 * h19 + 1 * h20 + 2 * h21 + 1 * h22
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 693 would falsify these necessary sign disjuncts. -/
theorem conflict693 (x : Fin 35 → ℝ)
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
    (h17 : 0 ≤ form1250 x)
    (h18 : form1290 x ≤ 0)
    (h19 : 0 ≤ form1400 x)
    (h20 : form1540 x ≤ 0)
    (h21 : form1585 x ≤ 0)
    (h22 : form1685 x ≤ 0)
    : False := by
  unfold form1684 form731 form729 form719 form717 form629 form627 form624 form620 form615 form524 form522 form515 form510 form465 form252 form181 form1250 form1290 form1400 form1540 form1585 form1685 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 3 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 2 * h4 + 3 * h5 + 3 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 5 * h10 + 5 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 2 * h17 + 1 * h18 + 2 * h19 + 2 * h20 + 3 * h21 + 1 * h22
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 694 would falsify these necessary sign disjuncts. -/
theorem conflict694 (x : Fin 35 → ℝ)
    (h0 : form1245 x < 0)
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
    (h12 : 0 < form519 x)
    (h13 : 0 < form515 x)
    (h14 : 0 < form510 x)
    (h15 : 0 < form504 x)
    (h16 : 0 < form471 x)
    (h17 : 0 < form465 x)
    (h18 : 0 < form252 x)
    (h19 : 0 < form181 x)
    (h20 : form116 x < 0)
    (h21 : form80 x < 0)
    (h22 : form78 x < 0)
    : False := by
  unfold form1245 form731 form729 form719 form717 form629 form627 form624 form620 form615 form524 form522 form519 form515 form510 form504 form471 form465 form252 form181 form116 form80 form78 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 2 * h11 + 2 * h12 + 2 * h13 + 2 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 1 * h18 + 1 * h19 + 1 * h20 + 1 * h21 + 2 * h22
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 695 would falsify these necessary sign disjuncts. -/
theorem conflict695 (x : Fin 35 → ℝ)
    (h0 : form1687 x < 0)
    (h1 : form1686 x < 0)
    (h2 : 0 < form1684 x)
    (h3 : 0 < form1321 x)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form714 x)
    (h8 : 0 < form629 x)
    (h9 : 0 < form627 x)
    (h10 : 0 < form620 x)
    (h11 : 0 < form615 x)
    (h12 : 0 < form524 x)
    (h13 : 0 < form522 x)
    (h14 : 0 < form515 x)
    (h15 : 0 < form510 x)
    (h16 : 0 < form471 x)
    (h17 : 0 < form465 x)
    (h18 : 0 < form252 x)
    (h19 : 0 < form179 x)
    (h20 : 0 ≤ form1258 x)
    (h21 : form1260 x ≤ 0)
    (h22 : form1290 x ≤ 0)
    (h23 : form1685 x ≤ 0)
    : False := by
  unfold form1687 form1686 form1684 form1321 form731 form729 form717 form714 form629 form627 form620 form615 form524 form522 form515 form510 form471 form465 form252 form179 form1258 form1260 form1290 form1685 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 3 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 5 * h12 + 5 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 3 * h17 + 1 * h18 + 1 * h19 + 1 * h20 + 2 * h21 + 2 * h22 + 2 * h23
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 696 would falsify these necessary sign disjuncts. -/
theorem conflict696 (x : Fin 35 → ℝ)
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
    (h20 : 0 ≤ form1540 x)
    (h21 : 0 ≤ form1593 x)
    (h22 : 0 ≤ form1685 x)
    (h23 : form1700 x ≤ 0)
    : False := by
  unfold form1687 form1686 form1013 form1005 form731 form729 form719 form717 form629 form627 form620 form615 form524 form510 form471 form465 form404 form1290 form1292 form1487 form1540 form1593 form1685 form1700 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 7 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 11 * h8 + 6 * h9 + 1 * h10 + 1 * h11 + 5 * h12 + 1 * h13 + 4 * h14 + 4 * h15 + 3 * h16 + 1 * h17 + 7 * h18 + 3 * h19 + 3 * h20 + 1 * h21 + 7 * h22 + 6 * h23
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 697 would falsify these necessary sign disjuncts. -/
theorem conflict697 (x : Fin 35 → ℝ)
    (h0 : form1687 x < 0)
    (h1 : 0 < form1685 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form714 x)
    (h7 : 0 < form629 x)
    (h8 : 0 < form627 x)
    (h9 : 0 < form620 x)
    (h10 : 0 < form615 x)
    (h11 : 0 < form524 x)
    (h12 : 0 < form522 x)
    (h13 : 0 < form519 x)
    (h14 : 0 < form515 x)
    (h15 : 0 < form510 x)
    (h16 : 0 < form465 x)
    (h17 : 0 ≤ form1258 x)
    (h18 : form1260 x ≤ 0)
    (h19 : form1290 x ≤ 0)
    (h20 : form1540 x ≤ 0)
    (h21 : form1686 x ≤ 0)
    (h22 : 0 ≤ form1706 x)
    (h23 : 0 ≤ form1756 x)
    : False := by
  unfold form1687 form1685 form731 form729 form719 form717 form714 form629 form627 form620 form615 form524 form522 form519 form515 form510 form465 form1258 form1260 form1290 form1540 form1686 form1706 form1756 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 3 * h1 + 4 * h2 + 4 * h3 + 1 * h4 + 5 * h5 + 1 * h6 + 4 * h7 + 4 * h8 + 1 * h9 + 1 * h10 + 5 * h11 + 11 * h12 + 6 * h13 + 1 * h14 + 1 * h15 + 6 * h16 + 1 * h17 + 3 * h18 + 2 * h19 + 2 * h20 + 1 * h21 + 3 * h22 + 1 * h23
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 698 would falsify these necessary sign disjuncts. -/
theorem conflict698 (x : Fin 35 → ℝ)
    (h0 : form1687 x < 0)
    (h1 : form1436 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form714 x)
    (h7 : 0 < form629 x)
    (h8 : 0 < form627 x)
    (h9 : 0 < form620 x)
    (h10 : 0 < form615 x)
    (h11 : 0 < form524 x)
    (h12 : 0 < form519 x)
    (h13 : 0 < form515 x)
    (h14 : 0 < form510 x)
    (h15 : 0 < form471 x)
    (h16 : 0 < form179 x)
    (h17 : form1290 x ≤ 0)
    (h18 : 0 ≤ form1292 x)
    (h19 : form1321 x ≤ 0)
    (h20 : 0 ≤ form1424 x)
    (h21 : form1686 x ≤ 0)
    (h22 : form1700 x ≤ 0)
    (h23 : 0 ≤ form1745 x)
    : False := by
  unfold form1687 form1436 form731 form729 form719 form717 form714 form629 form627 form620 form615 form524 form519 form515 form510 form471 form179 form1290 form1292 form1321 form1424 form1686 form1700 form1745 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 8 * h1 + 4 * h2 + 4 * h3 + 1 * h4 + 5 * h5 + 1 * h6 + 12 * h7 + 7 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 3 * h12 + 1 * h13 + 1 * h14 + 6 * h15 + 1 * h16 + 1 * h17 + 6 * h18 + 3 * h19 + 3 * h20 + 6 * h21 + 5 * h22 + 1 * h23
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 699 would falsify these necessary sign disjuncts. -/
theorem conflict699 (x : Fin 35 → ℝ)
    (h0 : form1685 x < 0)
    (h1 : 0 < form1639 x)
    (h2 : 0 < form995 x)
    (h3 : 0 < form978 x)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form629 x)
    (h7 : 0 < form627 x)
    (h8 : 0 < form620 x)
    (h9 : 0 < form615 x)
    (h10 : 0 < form524 x)
    (h11 : 0 < form522 x)
    (h12 : 0 < form510 x)
    (h13 : 0 < form465 x)
    (h14 : form404 x < 0)
    (h15 : 0 < form179 x)
    (h16 : form116 x < 0)
    (h17 : form1348 x ≤ 0)
    (h18 : form1540 x ≤ 0)
    (h19 : 0 ≤ form1562 x)
    (h20 : 0 ≤ form1609 x)
    (h21 : 0 ≤ form1640 x)
    (h22 : 0 ≤ form1732 x)
    (h23 : 0 ≤ form1748 x)
    : False := by
  unfold form1685 form1639 form995 form978 form731 form729 form629 form627 form620 form615 form524 form522 form510 form465 form404 form179 form116 form1348 form1540 form1562 form1609 form1640 form1732 form1748 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 7 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 14 * h10 + 12 * h11 + 1 * h12 + 6 * h13 + 9 * h14 + 2 * h15 + 2 * h16 + 1 * h17 + 5 * h18 + 8 * h19 + 1 * h20 + 8 * h21 + 5 * h22 + 2 * h23
  exact (lt_irrefl _ impossible)

#print axioms conflict699
end E827Upper.Hard34293612544
