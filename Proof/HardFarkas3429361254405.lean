module

public import Proof.HardForms34293612544
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace E827Upper.Hard34293612544
set_option maxHeartbeats 0
set_option maxRecDepth 20000

/-- Falsifying clause 500 would falsify these necessary sign disjuncts. -/
theorem conflict500 (x : Fin 35 → ℝ)
    (h0 : form1687 x < 0)
    (h1 : 0 < form1685 x)
    (h2 : 0 < form717 x)
    (h3 : 0 < form714 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form519 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form465 x)
    (h9 : 0 < form252 x)
    (h10 : 0 < form181 x)
    (h11 : 0 < form179 x)
    (h12 : 0 ≤ form1321 x)
    (h13 : form1516 x ≤ 0)
    (h14 : 0 ≤ form1686 x)
    : False := by
  unfold form1687 form1685 form717 form714 form524 form522 form519 form515 form465 form252 form181 form179 form1321 form1516 form1686 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 501 would falsify these necessary sign disjuncts. -/
theorem conflict501 (x : Fin 35 → ℝ)
    (h0 : form1687 x < 0)
    (h1 : 0 < form1684 x)
    (h2 : 0 < form1005 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form524 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form465 x)
    (h10 : form116 x < 0)
    (h11 : form1260 x ≤ 0)
    (h12 : form1290 x ≤ 0)
    (h13 : 0 ≤ form1432 x)
    (h14 : form1685 x ≤ 0)
    : False := by
  unfold form1687 form1684 form1005 form731 form729 form719 form717 form524 form522 form465 form116 form1260 form1290 form1432 form1685 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 6 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 7 * h7 + 4 * h8 + 3 * h9 + 4 * h10 + 3 * h11 + 1 * h12 + 1 * h13 + 3 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 502 would falsify these necessary sign disjuncts. -/
theorem conflict502 (x : Fin 35 → ℝ)
    (h0 : form1687 x < 0)
    (h1 : 0 < form1684 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form714 x)
    (h7 : 0 < form524 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form465 x)
    (h10 : form1260 x ≤ 0)
    (h11 : form1290 x ≤ 0)
    (h12 : form1292 x ≤ 0)
    (h13 : 0 ≤ form1432 x)
    (h14 : form1685 x ≤ 0)
    : False := by
  unfold form1687 form1684 form731 form729 form719 form717 form714 form524 form522 form465 form1260 form1290 form1292 form1432 form1685 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 4 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 7 * h7 + 5 * h8 + 4 * h9 + 2 * h10 + 1 * h11 + 2 * h12 + 1 * h13 + 2 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 503 would falsify these necessary sign disjuncts. -/
theorem conflict503 (x : Fin 35 → ℝ)
    (h0 : form1686 x < 0)
    (h1 : 0 < form1684 x)
    (h2 : 0 < form620 x)
    (h3 : 0 < form615 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form510 x)
    (h8 : 0 < form252 x)
    (h9 : form116 x < 0)
    (h10 : 0 ≤ form1250 x)
    (h11 : form1260 x ≤ 0)
    (h12 : form1290 x ≤ 0)
    (h13 : 0 ≤ form1540 x)
    (h14 : form1685 x ≤ 0)
    : False := by
  unfold form1686 form1684 form620 form615 form524 form522 form515 form510 form252 form116 form1250 form1260 form1290 form1540 form1685 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 504 would falsify these necessary sign disjuncts. -/
theorem conflict504 (x : Fin 35 → ℝ)
    (h0 : form1686 x < 0)
    (h1 : 0 < form1260 x)
    (h2 : 0 < form629 x)
    (h3 : 0 < form627 x)
    (h4 : 0 < form620 x)
    (h5 : 0 < form615 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form510 x)
    (h8 : 0 < form471 x)
    (h9 : 0 < form181 x)
    (h10 : 0 < form179 x)
    (h11 : form1364 x ≤ 0)
    (h12 : 0 ≤ form1685 x)
    (h13 : form1700 x ≤ 0)
    (h14 : 0 ≤ form1730 x)
    : False := by
  unfold form1686 form1260 form629 form627 form620 form615 form515 form510 form471 form181 form179 form1364 form1685 form1700 form1730 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 4 * h2 + 3 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 505 would falsify these necessary sign disjuncts. -/
theorem conflict505 (x : Fin 35 → ℝ)
    (h0 : form1686 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form629 x)
    (h5 : 0 < form627 x)
    (h6 : 0 < form620 x)
    (h7 : 0 < form615 x)
    (h8 : 0 < form510 x)
    (h9 : 0 < form471 x)
    (h10 : 0 < form179 x)
    (h11 : form1290 x ≤ 0)
    (h12 : 0 ≤ form1538 x)
    (h13 : 0 ≤ form1685 x)
    (h14 : form1700 x ≤ 0)
    : False := by
  unfold form1686 form731 form729 form717 form629 form627 form620 form615 form510 form471 form179 form1290 form1538 form1685 form1700 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 3 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 5 * h4 + 4 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 3 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 3 * h13 + 2 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 506 would falsify these necessary sign disjuncts. -/
theorem conflict506 (x : Fin 35 → ℝ)
    (h0 : form1686 x < 0)
    (h1 : 0 < form629 x)
    (h2 : 0 < form627 x)
    (h3 : 0 < form620 x)
    (h4 : 0 < form615 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form510 x)
    (h7 : 0 < form471 x)
    (h8 : 0 < form465 x)
    (h9 : 0 < form181 x)
    (h10 : 0 < form17 x)
    (h11 : 0 < form16 x)
    (h12 : form1348 x ≤ 0)
    (h13 : 0 ≤ form1685 x)
    (h14 : 0 ≤ form1730 x)
    : False := by
  unfold form1686 form629 form627 form620 form615 form515 form510 form471 form465 form181 form17 form16 form1348 form1685 form1730 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 3 * h1 + 2 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 2 * h6 + 2 * h7 + 2 * h8 + 1 * h9 + 2 * h10 + 2 * h11 + 2 * h12 + 2 * h13 + 2 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 507 would falsify these necessary sign disjuncts. -/
theorem conflict507 (x : Fin 35 → ℝ)
    (h0 : 0 < form1685 x)
    (h1 : 0 < form1260 x)
    (h2 : 0 < form629 x)
    (h3 : 0 < form627 x)
    (h4 : 0 < form620 x)
    (h5 : 0 < form615 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form510 x)
    (h8 : 0 < form471 x)
    (h9 : 0 < form252 x)
    (h10 : 0 < form181 x)
    (h11 : form78 x < 0)
    (h12 : form1284 x ≤ 0)
    (h13 : 0 ≤ form1321 x)
    (h14 : form1686 x ≤ 0)
    : False := by
  unfold form1685 form1260 form629 form627 form620 form615 form515 form510 form471 form252 form181 form78 form1284 form1321 form1686 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 508 would falsify these necessary sign disjuncts. -/
theorem conflict508 (x : Fin 35 → ℝ)
    (h0 : 0 < form1685 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form629 x)
    (h6 : 0 < form627 x)
    (h7 : 0 < form524 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form519 x)
    (h10 : 0 < form465 x)
    (h11 : form1260 x ≤ 0)
    (h12 : 0 ≤ form1372 x)
    (h13 : form1540 x ≤ 0)
    (h14 : 0 ≤ form1706 x)
    : False := by
  unfold form1685 form731 form729 form719 form717 form629 form627 form524 form522 form519 form465 form1260 form1372 form1540 form1706 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 2 * h4 + 2 * h5 + 2 * h6 + 2 * h7 + 4 * h8 + 2 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 2 * h13 + 2 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 509 would falsify these necessary sign disjuncts. -/
theorem conflict509 (x : Fin 35 → ℝ)
    (h0 : 0 < form1685 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form629 x)
    (h5 : 0 < form627 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form519 x)
    (h9 : 0 < form181 x)
    (h10 : 0 ≤ form1250 x)
    (h11 : form1540 x ≤ 0)
    (h12 : form1585 x ≤ 0)
    (h13 : 0 ≤ form1706 x)
    (h14 : form1738 x ≤ 0)
    : False := by
  unfold form1685 form731 form729 form717 form629 form627 form524 form522 form519 form181 form1250 form1540 form1585 form1706 form1738 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 2 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 510 would falsify these necessary sign disjuncts. -/
theorem conflict510 (x : Fin 35 → ℝ)
    (h0 : 0 < form1685 x)
    (h1 : 0 < form629 x)
    (h2 : 0 < form627 x)
    (h3 : 0 < form620 x)
    (h4 : 0 < form615 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form519 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form510 x)
    (h10 : 0 < form471 x)
    (h11 : 0 < form465 x)
    (h12 : form1364 x ≤ 0)
    (h13 : form1686 x ≤ 0)
    (h14 : 0 ≤ form1756 x)
    : False := by
  unfold form1685 form629 form627 form620 form615 form524 form522 form519 form515 form510 form471 form465 form1364 form1686 form1756 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 511 would falsify these necessary sign disjuncts. -/
theorem conflict511 (x : Fin 35 → ℝ)
    (h0 : 0 < form1596 x)
    (h1 : 0 < form851 x)
    (h2 : 0 < form734 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form629 x)
    (h5 : 0 < form627 x)
    (h6 : 0 < form620 x)
    (h7 : 0 < form615 x)
    (h8 : 0 < form524 x)
    (h9 : 0 < form522 x)
    (h10 : 0 < form510 x)
    (h11 : 0 < form179 x)
    (h12 : form1260 x ≤ 0)
    (h13 : form1364 x ≤ 0)
    (h14 : 0 ≤ form1585 x)
    : False := by
  unfold form1596 form851 form734 form731 form629 form627 form620 form615 form524 form522 form510 form179 form1260 form1364 form1585 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 512 would falsify these necessary sign disjuncts. -/
theorem conflict512 (x : Fin 35 → ℝ)
    (h0 : 0 < form1596 x)
    (h1 : form824 x < 0)
    (h2 : 0 < form629 x)
    (h3 : 0 < form627 x)
    (h4 : 0 < form620 x)
    (h5 : 0 < form615 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form510 x)
    (h9 : 0 < form465 x)
    (h10 : form1132 x ≤ 0)
    (h11 : form1260 x ≤ 0)
    (h12 : 0 ≤ form1400 x)
    (h13 : form1540 x ≤ 0)
    (h14 : 0 ≤ form1562 x)
    : False := by
  unfold form1596 form824 form629 form627 form620 form615 form524 form522 form510 form465 form1132 form1260 form1400 form1540 form1562 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 513 would falsify these necessary sign disjuncts. -/
theorem conflict513 (x : Fin 35 → ℝ)
    (h0 : form1540 x < 0)
    (h1 : 0 < form1260 x)
    (h2 : 0 < form629 x)
    (h3 : 0 < form627 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form519 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form471 x)
    (h8 : 0 < form252 x)
    (h9 : 0 < form181 x)
    (h10 : 0 < form179 x)
    (h11 : 0 < form176 x)
    (h12 : 0 ≤ form1292 x)
    (h13 : form1516 x ≤ 0)
    (h14 : 0 ≤ form1585 x)
    : False := by
  unfold form1540 form1260 form629 form627 form522 form519 form515 form471 form252 form181 form179 form176 form1292 form1516 form1585 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 514 would falsify these necessary sign disjuncts. -/
theorem conflict514 (x : Fin 35 → ℝ)
    (h0 : form1461 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form627 x)
    (h6 : 0 < form624 x)
    (h7 : 0 < form620 x)
    (h8 : 0 < form615 x)
    (h9 : 0 < form524 x)
    (h10 : 0 < form522 x)
    (h11 : 0 < form471 x)
    (h12 : 0 < form252 x)
    (h13 : form80 x < 0)
    (h14 : form78 x < 0)
    : False := by
  unfold form1461 form731 form729 form719 form717 form627 form624 form620 form615 form524 form522 form471 form252 form80 form78 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 515 would falsify these necessary sign disjuncts. -/
theorem conflict515 (x : Fin 35 → ℝ)
    (h0 : form824 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form627 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form519 x)
    (h8 : 0 < form465 x)
    (h9 : 0 < form252 x)
    (h10 : 0 < form181 x)
    (h11 : 0 < form179 x)
    (h12 : 0 ≤ form1057 x)
    (h13 : form1260 x ≤ 0)
    (h14 : 0 ≤ form1400 x)
    : False := by
  unfold form824 form731 form729 form717 form627 form524 form522 form519 form465 form252 form181 form179 form1057 form1260 form1400 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 5 * h6 + 2 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 2 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 516 would falsify these necessary sign disjuncts. -/
theorem conflict516 (x : Fin 35 → ℝ)
    (h0 : form824 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form627 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form519 x)
    (h8 : 0 < form465 x)
    (h9 : 0 < form252 x)
    (h10 : 0 < form181 x)
    (h11 : 0 < form179 x)
    (h12 : 0 ≤ form1096 x)
    (h13 : form1260 x ≤ 0)
    (h14 : 0 ≤ form1400 x)
    : False := by
  unfold form824 form731 form729 form717 form627 form524 form522 form519 form465 form252 form181 form179 form1096 form1260 form1400 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 5 * h6 + 2 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 2 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 517 would falsify these necessary sign disjuncts. -/
theorem conflict517 (x : Fin 35 → ℝ)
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
    (h11 : form116 x < 0)
    (h12 : form80 x < 0)
    (h13 : form78 x < 0)
    (h14 : form1105 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form629 form627 form624 form524 form522 form519 form471 form116 form80 form78 form1105 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 518 would falsify these necessary sign disjuncts. -/
theorem conflict518 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form629 x)
    (h5 : 0 < form627 x)
    (h6 : 0 < form252 x)
    (h7 : 0 < form181 x)
    (h8 : 0 < form179 x)
    (h9 : 0 ≤ form1400 x)
    (h10 : form1686 x ≤ 0)
    (h11 : form1700 x ≤ 0)
    (h12 : 0 ≤ form1714 x)
    (h13 : 0 ≤ form1738 x)
    (h14 : form1756 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form629 form627 form252 form181 form179 form1400 form1686 form1700 form1714 form1738 form1756 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 3 * h0 + 3 * h1 + 2 * h2 + 3 * h3 + 6 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 4 * h8 + 2 * h9 + 4 * h10 + 4 * h11 + 1 * h12 + 4 * h13 + 3 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 519 would falsify these necessary sign disjuncts. -/
theorem conflict519 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form627 x)
    (h5 : 0 < form624 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form519 x)
    (h8 : 0 < form471 x)
    (h9 : 0 < form252 x)
    (h10 : 0 < form181 x)
    (h11 : 0 < form179 x)
    (h12 : form116 x < 0)
    (h13 : form78 x < 0)
    (h14 : form1310 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form627 form624 form522 form519 form471 form252 form181 form179 form116 form78 form1310 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 520 would falsify these necessary sign disjuncts. -/
theorem conflict520 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form717 x)
    (h3 : 0 < form627 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form519 x)
    (h7 : 0 < form471 x)
    (h8 : 0 < form465 x)
    (h9 : 0 < form179 x)
    (h10 : form1226 x ≤ 0)
    (h11 : form1260 x ≤ 0)
    (h12 : 0 ≤ form1640 x)
    (h13 : form1692 x ≤ 0)
    (h14 : 0 ≤ form1772 x)
    : False := by
  unfold form731 form729 form717 form627 form524 form522 form519 form471 form465 form179 form1226 form1260 form1640 form1692 form1772 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 2 * h2 + 2 * h3 + 3 * h4 + 6 * h5 + 3 * h6 + 1 * h7 + 3 * h8 + 1 * h9 + 1 * h10 + 3 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 521 would falsify these necessary sign disjuncts. -/
theorem conflict521 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form717 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form519 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form465 x)
    (h8 : 0 < form252 x)
    (h9 : 0 < form181 x)
    (h10 : 0 < form179 x)
    (h11 : 0 < form176 x)
    (h12 : form78 x < 0)
    (h13 : 0 ≤ form1400 x)
    (h14 : form1516 x ≤ 0)
    : False := by
  unfold form731 form729 form717 form524 form522 form519 form515 form465 form252 form181 form179 form176 form78 form1400 form1516 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 3 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 522 would falsify these necessary sign disjuncts. -/
theorem conflict522 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form629 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form519 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form471 x)
    (h7 : 0 < form465 x)
    (h8 : 0 < form252 x)
    (h9 : 0 < form181 x)
    (h10 : 0 < form179 x)
    (h11 : 0 < form176 x)
    (h12 : form80 x < 0)
    (h13 : 0 ≤ form1514 x)
    (h14 : form1516 x ≤ 0)
    : False := by
  unfold form719 form629 form524 form522 form519 form515 form471 form465 form252 form181 form179 form176 form80 form1514 form1516 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 3 * h2 + 2 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 523 would falsify these necessary sign disjuncts. -/
theorem conflict523 (x : Fin 35 → ℝ)
    (h0 : 0 < form1700 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form519 x)
    (h8 : 0 < form252 x)
    (h9 : 0 < form181 x)
    (h10 : 0 < form179 x)
    (h11 : form79 x < 0)
    (h12 : 0 ≤ form1226 x)
    (h13 : 0 ≤ form1424 x)
    (h14 : form1596 x ≤ 0)
    (h15 : form1708 x ≤ 0)
    : False := by
  unfold form1700 form731 form729 form719 form717 form524 form522 form519 form252 form181 form179 form79 form1226 form1424 form1596 form1708 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 2 * h6 + 1 * h7 + 2 * h8 + 3 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 2 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 524 would falsify these necessary sign disjuncts. -/
theorem conflict524 (x : Fin 35 → ℝ)
    (h0 : form1688 x < 0)
    (h1 : 0 < form1684 x)
    (h2 : form824 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form627 x)
    (h7 : 0 < form524 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form465 x)
    (h10 : 0 < form179 x)
    (h11 : form1260 x ≤ 0)
    (h12 : form1290 x ≤ 0)
    (h13 : 0 ≤ form1353 x)
    (h14 : 0 ≤ form1424 x)
    (h15 : form1685 x ≤ 0)
    : False := by
  unfold form1688 form1684 form824 form731 form729 form717 form627 form524 form522 form465 form179 form1260 form1290 form1353 form1424 form1685 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 4 * h1 + 4 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 3 * h6 + 9 * h7 + 10 * h8 + 4 * h9 + 3 * h10 + 4 * h11 + 1 * h12 + 1 * h13 + 2 * h14 + 4 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 525 would falsify these necessary sign disjuncts. -/
theorem conflict525 (x : Fin 35 → ℝ)
    (h0 : form1688 x < 0)
    (h1 : 0 < form1684 x)
    (h2 : form824 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form627 x)
    (h7 : 0 < form524 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form465 x)
    (h10 : 0 < form179 x)
    (h11 : form1260 x ≤ 0)
    (h12 : form1290 x ≤ 0)
    (h13 : 0 ≤ form1424 x)
    (h14 : 0 ≤ form1432 x)
    (h15 : form1685 x ≤ 0)
    : False := by
  unfold form1688 form1684 form824 form731 form729 form717 form627 form524 form522 form465 form179 form1260 form1290 form1424 form1432 form1685 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 4 * h1 + 4 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 2 * h6 + 9 * h7 + 9 * h8 + 4 * h9 + 2 * h10 + 4 * h11 + 1 * h12 + 2 * h13 + 1 * h14 + 4 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 526 would falsify these necessary sign disjuncts. -/
theorem conflict526 (x : Fin 35 → ℝ)
    (h0 : form1687 x < 0)
    (h1 : form1686 x < 0)
    (h2 : 0 < form1684 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form714 x)
    (h5 : 0 < form629 x)
    (h6 : 0 < form627 x)
    (h7 : 0 < form524 x)
    (h8 : 0 < form181 x)
    (h9 : 0 < form179 x)
    (h10 : 0 ≤ form1290 x)
    (h11 : form1292 x ≤ 0)
    (h12 : form1348 x ≤ 0)
    (h13 : 0 ≤ form1540 x)
    (h14 : 0 ≤ form1685 x)
    (h15 : form1700 x ≤ 0)
    : False := by
  unfold form1687 form1686 form1684 form717 form714 form629 form627 form524 form181 form179 form1290 form1292 form1348 form1540 form1685 form1700 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 3 * h5 + 1 * h6 + 2 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 2 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 527 would falsify these necessary sign disjuncts. -/
theorem conflict527 (x : Fin 35 → ℝ)
    (h0 : form1687 x < 0)
    (h1 : 0 < form1685 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form714 x)
    (h5 : 0 < form629 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form519 x)
    (h9 : 0 < form515 x)
    (h10 : 0 < form465 x)
    (h11 : 0 < form181 x)
    (h12 : form116 x < 0)
    (h13 : form1516 x ≤ 0)
    (h14 : 0 ≤ form1686 x)
    (h15 : 0 ≤ form1756 x)
    : False := by
  unfold form1687 form1685 form719 form717 form714 form629 form524 form522 form519 form515 form465 form181 form116 form1516 form1686 form1756 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 3 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 4 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 2 * h12 + 1 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 528 would falsify these necessary sign disjuncts. -/
theorem conflict528 (x : Fin 35 → ℝ)
    (h0 : form1686 x < 0)
    (h1 : 0 < form1684 x)
    (h2 : 0 < form1321 x)
    (h3 : 0 < form629 x)
    (h4 : 0 < form627 x)
    (h5 : 0 < form620 x)
    (h6 : 0 < form615 x)
    (h7 : 0 < form524 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form515 x)
    (h10 : 0 < form510 x)
    (h11 : 0 < form471 x)
    (h12 : 0 < form465 x)
    (h13 : 0 < form252 x)
    (h14 : 0 < form181 x)
    (h15 : form1284 x ≤ 0)
    : False := by
  unfold form1686 form1684 form1321 form629 form627 form620 form615 form524 form522 form515 form510 form471 form465 form252 form181 form1284 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 529 would falsify these necessary sign disjuncts. -/
theorem conflict529 (x : Fin 35 → ℝ)
    (h0 : form1686 x < 0)
    (h1 : 0 < form1260 x)
    (h2 : 0 < form629 x)
    (h3 : 0 < form627 x)
    (h4 : 0 < form620 x)
    (h5 : 0 < form615 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form510 x)
    (h8 : 0 < form471 x)
    (h9 : 0 < form465 x)
    (h10 : form404 x < 0)
    (h11 : form1290 x ≤ 0)
    (h12 : 0 ≤ form1487 x)
    (h13 : 0 ≤ form1685 x)
    (h14 : form1700 x ≤ 0)
    (h15 : 0 ≤ form1730 x)
    : False := by
  unfold form1686 form1260 form629 form627 form620 form615 form515 form510 form471 form465 form404 form1290 form1487 form1685 form1700 form1730 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 3 * h0 + 1 * h1 + 4 * h2 + 3 * h3 + 2 * h4 + 2 * h5 + 2 * h6 + 2 * h7 + 3 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 2 * h13 + 1 * h14 + 2 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 530 would falsify these necessary sign disjuncts. -/
theorem conflict530 (x : Fin 35 → ℝ)
    (h0 : 0 < form1685 x)
    (h1 : 0 < form734 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form629 x)
    (h4 : 0 < form627 x)
    (h5 : 0 < form620 x)
    (h6 : 0 < form615 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form510 x)
    (h9 : 0 < form179 x)
    (h10 : 0 ≤ form910 x)
    (h11 : 0 ≤ form1321 x)
    (h12 : form1364 x ≤ 0)
    (h13 : 0 ≤ form1540 x)
    (h14 : form1686 x ≤ 0)
    (h15 : form1700 x ≤ 0)
    : False := by
  unfold form1685 form734 form731 form629 form627 form620 form615 form515 form510 form179 form910 form1321 form1364 form1540 form1686 form1700 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 3 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 2 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 531 would falsify these necessary sign disjuncts. -/
theorem conflict531 (x : Fin 35 → ℝ)
    (h0 : 0 < form1685 x)
    (h1 : 0 < form719 x)
    (h2 : 0 < form629 x)
    (h3 : 0 < form620 x)
    (h4 : 0 < form615 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form519 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form510 x)
    (h9 : 0 < form465 x)
    (h10 : 0 < form252 x)
    (h11 : form116 x < 0)
    (h12 : 0 ≤ form1226 x)
    (h13 : form1290 x ≤ 0)
    (h14 : form1686 x ≤ 0)
    (h15 : 0 ≤ form1738 x)
    : False := by
  unfold form1685 form719 form629 form620 form615 form522 form519 form515 form510 form465 form252 form116 form1226 form1290 form1686 form1738 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 532 would falsify these necessary sign disjuncts. -/
theorem conflict532 (x : Fin 35 → ℝ)
    (h0 : form1685 x < 0)
    (h1 : form824 x < 0)
    (h2 : 0 < form627 x)
    (h3 : 0 < form624 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form519 x)
    (h7 : 0 < form465 x)
    (h8 : 0 < form181 x)
    (h9 : 0 < form179 x)
    (h10 : 0 ≤ form1250 x)
    (h11 : form1260 x ≤ 0)
    (h12 : 0 ≤ form1400 x)
    (h13 : 0 ≤ form1540 x)
    (h14 : form1585 x ≤ 0)
    (h15 : form1780 x ≤ 0)
    : False := by
  unfold form1685 form824 form627 form624 form524 form522 form519 form465 form181 form179 form1250 form1260 form1400 form1540 form1585 form1780 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 2 * h3 + 2 * h4 + 4 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 2 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 533 would falsify these necessary sign disjuncts. -/
theorem conflict533 (x : Fin 35 → ℝ)
    (h0 : form1685 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form519 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form465 x)
    (h10 : 0 < form252 x)
    (h11 : 0 < form181 x)
    (h12 : form80 x < 0)
    (h13 : form78 x < 0)
    (h14 : 0 ≤ form1463 x)
    (h15 : form1548 x ≤ 0)
    : False := by
  unfold form1685 form731 form729 form719 form717 form524 form522 form519 form515 form465 form252 form181 form80 form78 form1463 form1548 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 534 would falsify these necessary sign disjuncts. -/
theorem conflict534 (x : Fin 35 → ℝ)
    (h0 : form1486 x < 0)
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
    (h14 : form80 x < 0)
    (h15 : form78 x < 0)
    : False := by
  unfold form1486 form731 form729 form719 form717 form629 form627 form524 form522 form519 form515 form471 form465 form252 form80 form78 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 535 would falsify these necessary sign disjuncts. -/
theorem conflict535 (x : Fin 35 → ℝ)
    (h0 : form1326 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form627 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form519 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form471 x)
    (h10 : 0 < form465 x)
    (h11 : 0 < form252 x)
    (h12 : 0 < form181 x)
    (h13 : 0 < form179 x)
    (h14 : 0 < form176 x)
    (h15 : form78 x < 0)
    : False := by
  unfold form1326 form731 form729 form717 form627 form524 form522 form519 form515 form471 form465 form252 form181 form179 form176 form78 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 3 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 536 would falsify these necessary sign disjuncts. -/
theorem conflict536 (x : Fin 35 → ℝ)
    (h0 : form1301 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form629 x)
    (h5 : 0 < form627 x)
    (h6 : 0 < form624 x)
    (h7 : 0 < form620 x)
    (h8 : 0 < form615 x)
    (h9 : 0 < form522 x)
    (h10 : 0 < form471 x)
    (h11 : 0 < form252 x)
    (h12 : 0 < form181 x)
    (h13 : 0 < form179 x)
    (h14 : 0 < form176 x)
    (h15 : form78 x < 0)
    : False := by
  unfold form1301 form731 form729 form717 form629 form627 form624 form620 form615 form522 form471 form252 form181 form179 form176 form78 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 537 would falsify these necessary sign disjuncts. -/
theorem conflict537 (x : Fin 35 → ℝ)
    (h0 : 0 < form1260 x)
    (h1 : 0 < form629 x)
    (h2 : 0 < form627 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form471 x)
    (h5 : 0 < form465 x)
    (h6 : form404 x < 0)
    (h7 : 0 < form179 x)
    (h8 : form116 x < 0)
    (h9 : 0 ≤ form1250 x)
    (h10 : 0 ≤ form1463 x)
    (h11 : 0 ≤ form1540 x)
    (h12 : form1686 x ≤ 0)
    (h13 : form1700 x ≤ 0)
    (h14 : form1730 x ≤ 0)
    (h15 : 0 ≤ form1761 x)
    : False := by
  unfold form1260 form629 form627 form524 form471 form465 form404 form179 form116 form1250 form1463 form1540 form1686 form1700 form1730 form1761 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 7 * h1 + 3 * h2 + 3 * h3 + 2 * h4 + 2 * h5 + 6 * h6 + 1 * h7 + 3 * h8 + 1 * h9 + 5 * h10 + 2 * h11 + 4 * h12 + 4 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 538 would falsify these necessary sign disjuncts. -/
theorem conflict538 (x : Fin 35 → ℝ)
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
    (h11 : 0 < form465 x)
    (h12 : form116 x < 0)
    (h13 : form80 x < 0)
    (h14 : form78 x < 0)
    (h15 : form1113 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form629 form627 form624 form524 form522 form519 form471 form465 form116 form80 form78 form1113 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 539 would falsify these necessary sign disjuncts. -/
theorem conflict539 (x : Fin 35 → ℝ)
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
    (h11 : 0 < form465 x)
    (h12 : form1260 x ≤ 0)
    (h13 : form1321 x ≤ 0)
    (h14 : form1556 x ≤ 0)
    (h15 : 0 ≤ form1679 x)
    : False := by
  unfold form731 form729 form719 form717 form629 form627 form624 form524 form522 form519 form471 form465 form1260 form1321 form1556 form1679 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 2 * h7 + 3 * h8 + 2 * h9 + 2 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 540 would falsify these necessary sign disjuncts. -/
theorem conflict540 (x : Fin 35 → ℝ)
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
    (h12 : form116 x < 0)
    (h13 : form80 x < 0)
    (h14 : form78 x < 0)
    (h15 : form1318 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form629 form627 form624 form524 form522 form519 form471 form252 form116 form80 form78 form1318 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 2 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 541 would falsify these necessary sign disjuncts. -/
theorem conflict541 (x : Fin 35 → ℝ)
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
    (h12 : form116 x < 0)
    (h13 : form80 x < 0)
    (h14 : form78 x < 0)
    (h15 : form1398 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form629 form627 form624 form524 form522 form519 form471 form252 form116 form80 form78 form1398 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 542 would falsify these necessary sign disjuncts. -/
theorem conflict542 (x : Fin 35 → ℝ)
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
    (h13 : form80 x < 0)
    (h14 : form78 x < 0)
    (h15 : form1486 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form629 form627 form524 form522 form519 form515 form471 form465 form252 form80 form78 form1486 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 543 would falsify these necessary sign disjuncts. -/
theorem conflict543 (x : Fin 35 → ℝ)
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
    (h10 : 0 < form181 x)
    (h11 : 0 < form179 x)
    (h12 : form80 x < 0)
    (h13 : form1260 x ≤ 0)
    (h14 : form1692 x ≤ 0)
    (h15 : 0 ≤ form1772 x)
    : False := by
  unfold form731 form729 form719 form717 form629 form627 form524 form522 form519 form465 form181 form179 form80 form1260 form1692 form1772 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 4 * h6 + 4 * h7 + 2 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 2 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 544 would falsify these necessary sign disjuncts. -/
theorem conflict544 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form629 x)
    (h5 : 0 < form627 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form471 x)
    (h9 : 0 < form252 x)
    (h10 : 0 < form181 x)
    (h11 : 0 < form179 x)
    (h12 : 0 < form176 x)
    (h13 : form80 x < 0)
    (h14 : form78 x < 0)
    (h15 : form1206 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form629 form627 form524 form522 form471 form252 form181 form179 form176 form80 form78 form1206 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 545 would falsify these necessary sign disjuncts. -/
theorem conflict545 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form629 x)
    (h5 : 0 < form627 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form471 x)
    (h9 : 0 < form252 x)
    (h10 : 0 < form181 x)
    (h11 : 0 < form179 x)
    (h12 : 0 < form176 x)
    (h13 : form80 x < 0)
    (h14 : 0 ≤ form1092 x)
    (h15 : form1540 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form629 form627 form524 form522 form471 form252 form181 form179 form176 form80 form1092 form1540 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 546 would falsify these necessary sign disjuncts. -/
theorem conflict546 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form717 x)
    (h3 : 0 < form627 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form519 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form471 x)
    (h9 : 0 < form465 x)
    (h10 : 0 < form252 x)
    (h11 : 0 < form181 x)
    (h12 : 0 < form179 x)
    (h13 : 0 < form176 x)
    (h14 : form78 x < 0)
    (h15 : form1326 x ≤ 0)
    : False := by
  unfold form731 form729 form717 form627 form524 form522 form519 form515 form471 form465 form252 form181 form179 form176 form78 form1326 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 3 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 547 would falsify these necessary sign disjuncts. -/
theorem conflict547 (x : Fin 35 → ℝ)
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
    (h12 : 0 < form179 x)
    (h13 : 0 < form176 x)
    (h14 : form1428 x ≤ 0)
    (h15 : 0 ≤ form1761 x)
    : False := by
  unfold form629 form627 form624 form620 form615 form524 form522 form519 form515 form510 form471 form465 form179 form176 form1428 form1761 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 548 would falsify these necessary sign disjuncts. -/
theorem conflict548 (x : Fin 35 → ℝ)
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
    (h11 : 0 < form252 x)
    (h12 : 0 < form181 x)
    (h13 : 0 < form179 x)
    (h14 : 0 ≤ form1250 x)
    (h15 : form1364 x ≤ 0)
    : False := by
  unfold form629 form627 form624 form620 form615 form524 form522 form519 form515 form510 form471 form252 form181 form179 form1250 form1364 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 549 would falsify these necessary sign disjuncts. -/
theorem conflict549 (x : Fin 35 → ℝ)
    (h0 : 0 < form629 x)
    (h1 : 0 < form627 x)
    (h2 : 0 < form624 x)
    (h3 : 0 < form620 x)
    (h4 : 0 < form615 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form510 x)
    (h9 : 0 < form471 x)
    (h10 : 0 < form252 x)
    (h11 : 0 < form181 x)
    (h12 : 0 < form179 x)
    (h13 : 0 < form15 x)
    (h14 : 0 ≤ form1250 x)
    (h15 : form1348 x ≤ 0)
    : False := by
  unfold form629 form627 form624 form620 form615 form524 form522 form515 form510 form471 form252 form181 form179 form15 form1250 form1348 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 2 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 550 would falsify these necessary sign disjuncts. -/
theorem conflict550 (x : Fin 35 → ℝ)
    (h0 : 0 < form1744 x)
    (h1 : form1687 x < 0)
    (h2 : 0 < form1006 x)
    (h3 : form978 x < 0)
    (h4 : form883 x < 0)
    (h5 : form868 x < 0)
    (h6 : 0 < form719 x)
    (h7 : 0 < form627 x)
    (h8 : 0 < form524 x)
    (h9 : 0 < form522 x)
    (h10 : 0 < form471 x)
    (h11 : 0 < form179 x)
    (h12 : 0 ≤ form1260 x)
    (h13 : 0 ≤ form1298 x)
    (h14 : 0 ≤ form1463 x)
    (h15 : form1540 x ≤ 0)
    (h16 : form1730 x ≤ 0)
    : False := by
  unfold form1744 form1687 form1006 form978 form883 form868 form719 form627 form524 form522 form471 form179 form1260 form1298 form1463 form1540 form1730 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 6 * h4 + 16 * h5 + 5 * h6 + 10 * h7 + 4 * h8 + 4 * h9 + 15 * h10 + 2 * h11 + 3 * h12 + 4 * h13 + 3 * h14 + 7 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 551 would falsify these necessary sign disjuncts. -/
theorem conflict551 (x : Fin 35 → ℝ)
    (h0 : 0 < form1744 x)
    (h1 : form1687 x < 0)
    (h2 : 0 < form1006 x)
    (h3 : form868 x < 0)
    (h4 : 0 < form719 x)
    (h5 : 0 < form627 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form471 x)
    (h9 : 0 < form179 x)
    (h10 : form883 x ≤ 0)
    (h11 : form892 x ≤ 0)
    (h12 : 0 ≤ form1260 x)
    (h13 : 0 ≤ form1298 x)
    (h14 : 0 ≤ form1463 x)
    (h15 : form1540 x ≤ 0)
    (h16 : form1730 x ≤ 0)
    : False := by
  unfold form1744 form1687 form1006 form868 form719 form627 form524 form522 form471 form179 form883 form892 form1260 form1298 form1463 form1540 form1730 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 16 * h3 + 5 * h4 + 10 * h5 + 4 * h6 + 4 * h7 + 15 * h8 + 2 * h9 + 4 * h10 + 1 * h11 + 3 * h12 + 4 * h13 + 3 * h14 + 7 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 552 would falsify these necessary sign disjuncts. -/
theorem conflict552 (x : Fin 35 → ℝ)
    (h0 : 0 < form1730 x)
    (h1 : form1687 x < 0)
    (h2 : form1250 x < 0)
    (h3 : 0 < form1005 x)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form627 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form471 x)
    (h10 : 0 < form465 x)
    (h11 : 0 < form61 x)
    (h12 : form1260 x ≤ 0)
    (h13 : 0 ≤ form1487 x)
    (h14 : form1540 x ≤ 0)
    (h15 : 0 ≤ form1686 x)
    (h16 : form1740 x ≤ 0)
    : False := by
  unfold form1730 form1687 form1250 form1005 form731 form729 form717 form627 form522 form471 form465 form61 form1260 form1487 form1540 form1686 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 553 would falsify these necessary sign disjuncts. -/
theorem conflict553 (x : Fin 35 → ℝ)
    (h0 : 0 < form1700 x)
    (h1 : 0 < form1684 x)
    (h2 : 0 < form1321 x)
    (h3 : 0 < form627 x)
    (h4 : 0 < form620 x)
    (h5 : 0 < form615 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form510 x)
    (h10 : 0 < form465 x)
    (h11 : 0 < form252 x)
    (h12 : 0 < form181 x)
    (h13 : 0 < form179 x)
    (h14 : form1260 x ≤ 0)
    (h15 : form1268 x ≤ 0)
    (h16 : form1685 x ≤ 0)
    : False := by
  unfold form1700 form1684 form1321 form627 form620 form615 form524 form522 form515 form510 form465 form252 form181 form179 form1260 form1268 form1685 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 4 * h6 + 4 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 2 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 554 would falsify these necessary sign disjuncts. -/
theorem conflict554 (x : Fin 35 → ℝ)
    (h0 : 0 < form1700 x)
    (h1 : form1260 x < 0)
    (h2 : 0 < form627 x)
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
    (h16 : form1348 x ≤ 0)
    : False := by
  unfold form1700 form1260 form627 form620 form615 form524 form522 form519 form515 form510 form465 form252 form181 form179 form15 form1250 form1348 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 4 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 2 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 555 would falsify these necessary sign disjuncts. -/
theorem conflict555 (x : Fin 35 → ℝ)
    (h0 : 0 < form1696 x)
    (h1 : form1688 x < 0)
    (h2 : 0 < form1685 x)
    (h3 : form868 x < 0)
    (h4 : 0 < form627 x)
    (h5 : 0 < form620 x)
    (h6 : 0 < form615 x)
    (h7 : 0 < form524 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form510 x)
    (h10 : 0 < form471 x)
    (h11 : form79 x < 0)
    (h12 : form1292 x ≤ 0)
    (h13 : form1364 x ≤ 0)
    (h14 : 0 ≤ form1540 x)
    (h15 : form1686 x ≤ 0)
    (h16 : form1700 x ≤ 0)
    : False := by
  unfold form1696 form1688 form1685 form868 form627 form620 form615 form524 form515 form510 form471 form79 form1292 form1364 form1540 form1686 form1700 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 4 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 2 * h14 + 2 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 556 would falsify these necessary sign disjuncts. -/
theorem conflict556 (x : Fin 35 → ℝ)
    (h0 : form1687 x < 0)
    (h1 : 0 < form1685 x)
    (h2 : 0 < form1005 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form629 x)
    (h5 : 0 < form627 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form471 x)
    (h9 : 0 < form181 x)
    (h10 : 0 ≤ form1250 x)
    (h11 : 0 ≤ form1260 x)
    (h12 : 0 ≤ form1298 x)
    (h13 : form1400 x ≤ 0)
    (h14 : form1540 x ≤ 0)
    (h15 : form1730 x ≤ 0)
    (h16 : 0 ≤ form1776 x)
    : False := by
  unfold form1687 form1685 form1005 form719 form629 form627 form524 form522 form471 form181 form1250 form1260 form1298 form1400 form1540 form1730 form1776 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 5 * h1 + 1 * h2 + 3 * h3 + 9 * h4 + 8 * h5 + 1 * h6 + 2 * h7 + 7 * h8 + 1 * h9 + 1 * h10 + 5 * h11 + 1 * h12 + 1 * h13 + 7 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 557 would falsify these necessary sign disjuncts. -/
theorem conflict557 (x : Fin 35 → ℝ)
    (h0 : form1687 x < 0)
    (h1 : 0 < form1684 x)
    (h2 : 0 < form1005 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form627 x)
    (h8 : 0 < form524 x)
    (h9 : 0 < form522 x)
    (h10 : 0 < form465 x)
    (h11 : 0 < form179 x)
    (h12 : form116 x < 0)
    (h13 : form1260 x ≤ 0)
    (h14 : form1290 x ≤ 0)
    (h15 : 0 ≤ form1353 x)
    (h16 : form1685 x ≤ 0)
    : False := by
  unfold form1687 form1684 form1005 form731 form729 form719 form717 form627 form524 form522 form465 form179 form116 form1260 form1290 form1353 form1685 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 6 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 7 * h8 + 5 * h9 + 3 * h10 + 1 * h11 + 4 * h12 + 3 * h13 + 1 * h14 + 1 * h15 + 3 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 558 would falsify these necessary sign disjuncts. -/
theorem conflict558 (x : Fin 35 → ℝ)
    (h0 : form1687 x < 0)
    (h1 : 0 < form1684 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form714 x)
    (h7 : 0 < form627 x)
    (h8 : 0 < form524 x)
    (h9 : 0 < form522 x)
    (h10 : 0 < form465 x)
    (h11 : 0 < form179 x)
    (h12 : form1260 x ≤ 0)
    (h13 : form1290 x ≤ 0)
    (h14 : form1292 x ≤ 0)
    (h15 : 0 ≤ form1353 x)
    (h16 : form1685 x ≤ 0)
    : False := by
  unfold form1687 form1684 form731 form729 form719 form717 form714 form627 form524 form522 form465 form179 form1260 form1290 form1292 form1353 form1685 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 4 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 7 * h8 + 6 * h9 + 4 * h10 + 1 * h11 + 2 * h12 + 1 * h13 + 2 * h14 + 1 * h15 + 2 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 559 would falsify these necessary sign disjuncts. -/
theorem conflict559 (x : Fin 35 → ℝ)
    (h0 : form1687 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form714 x)
    (h5 : 0 < form627 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form519 x)
    (h9 : 0 < form465 x)
    (h10 : 0 < form252 x)
    (h11 : 0 < form181 x)
    (h12 : 0 < form179 x)
    (h13 : form1260 x ≤ 0)
    (h14 : 0 ≤ form1400 x)
    (h15 : 0 ≤ form1698 x)
    (h16 : form1756 x ≤ 0)
    : False := by
  unfold form1687 form731 form729 form717 form714 form627 form524 form522 form519 form465 form252 form181 form179 form1260 form1400 form1698 form1756 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 3 * h3 + 1 * h4 + 1 * h5 + 3 * h6 + 6 * h7 + 3 * h8 + 3 * h9 + 1 * h10 + 2 * h11 + 3 * h12 + 3 * h13 + 1 * h14 + 1 * h15 + 2 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 560 would falsify these necessary sign disjuncts. -/
theorem conflict560 (x : Fin 35 → ℝ)
    (h0 : form1687 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form714 x)
    (h5 : 0 < form627 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form519 x)
    (h9 : 0 < form465 x)
    (h10 : 0 < form252 x)
    (h11 : 0 < form181 x)
    (h12 : 0 < form179 x)
    (h13 : form1260 x ≤ 0)
    (h14 : 0 ≤ form1400 x)
    (h15 : form1756 x ≤ 0)
    (h16 : 0 ≤ form1776 x)
    : False := by
  unfold form1687 form731 form729 form717 form714 form627 form524 form522 form519 form465 form252 form181 form179 form1260 form1400 form1756 form1776 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 3 * h3 + 1 * h4 + 1 * h5 + 3 * h6 + 6 * h7 + 3 * h8 + 3 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 3 * h13 + 1 * h14 + 2 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 561 would falsify these necessary sign disjuncts. -/
theorem conflict561 (x : Fin 35 → ℝ)
    (h0 : form1686 x < 0)
    (h1 : 0 < form1684 x)
    (h2 : 0 < form1321 x)
    (h3 : 0 < form629 x)
    (h4 : 0 < form627 x)
    (h5 : 0 < form620 x)
    (h6 : 0 < form615 x)
    (h7 : 0 < form524 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form515 x)
    (h10 : 0 < form510 x)
    (h11 : 0 < form471 x)
    (h12 : 0 < form465 x)
    (h13 : 0 < form252 x)
    (h14 : 0 < form181 x)
    (h15 : 0 < form179 x)
    (h16 : form1268 x ≤ 0)
    : False := by
  unfold form1686 form1684 form1321 form629 form627 form620 form615 form524 form522 form515 form510 form471 form465 form252 form181 form179 form1268 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 562 would falsify these necessary sign disjuncts. -/
theorem conflict562 (x : Fin 35 → ℝ)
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
    (h11 : 0 < form465 x)
    (h12 : 0 < form252 x)
    (h13 : 0 < form181 x)
    (h14 : 0 < form179 x)
    (h15 : form1268 x ≤ 0)
    (h16 : 0 ≤ form1585 x)
    : False := by
  unfold form1686 form1684 form629 form627 form620 form615 form524 form522 form515 form510 form471 form465 form252 form181 form179 form1268 form1585 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 563 would falsify these necessary sign disjuncts. -/
theorem conflict563 (x : Fin 35 → ℝ)
    (h0 : form1686 x < 0)
    (h1 : 0 < form1684 x)
    (h2 : 0 < form629 x)
    (h3 : 0 < form620 x)
    (h4 : 0 < form615 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form510 x)
    (h8 : 0 < form252 x)
    (h9 : 0 < form181 x)
    (h10 : form116 x < 0)
    (h11 : 0 < form18 x)
    (h12 : 0 ≤ form1250 x)
    (h13 : form1260 x ≤ 0)
    (h14 : form1364 x ≤ 0)
    (h15 : 0 ≤ form1540 x)
    (h16 : form1685 x ≤ 0)
    : False := by
  unfold form1686 form1684 form629 form620 form615 form524 form515 form510 form252 form181 form116 form18 form1250 form1260 form1364 form1540 form1685 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 3 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 564 would falsify these necessary sign disjuncts. -/
theorem conflict564 (x : Fin 35 → ℝ)
    (h0 : form1686 x < 0)
    (h1 : 0 < form1260 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form629 x)
    (h4 : 0 < form627 x)
    (h5 : 0 < form620 x)
    (h6 : 0 < form615 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form510 x)
    (h9 : 0 < form471 x)
    (h10 : 0 < form181 x)
    (h11 : 0 < form179 x)
    (h12 : form1268 x ≤ 0)
    (h13 : form1540 x ≤ 0)
    (h14 : 0 ≤ form1685 x)
    (h15 : form1700 x ≤ 0)
    (h16 : 0 ≤ form1730 x)
    : False := by
  unfold form1686 form1260 form719 form629 form627 form620 form615 form515 form510 form471 form181 form179 form1268 form1540 form1685 form1700 form1730 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 3 * h1 + 1 * h2 + 7 * h3 + 5 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 4 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 2 * h13 + 4 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 565 would falsify these necessary sign disjuncts. -/
theorem conflict565 (x : Fin 35 → ℝ)
    (h0 : form1686 x < 0)
    (h1 : 0 < form629 x)
    (h2 : 0 < form627 x)
    (h3 : 0 < form620 x)
    (h4 : 0 < form615 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form519 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form510 x)
    (h10 : 0 < form471 x)
    (h11 : 0 < form252 x)
    (h12 : 0 < form181 x)
    (h13 : 0 < form179 x)
    (h14 : 0 ≤ form1250 x)
    (h15 : form1364 x ≤ 0)
    (h16 : 0 ≤ form1685 x)
    : False := by
  unfold form1686 form629 form627 form620 form615 form524 form522 form519 form515 form510 form471 form252 form181 form179 form1250 form1364 form1685 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 566 would falsify these necessary sign disjuncts. -/
theorem conflict566 (x : Fin 35 → ℝ)
    (h0 : form1686 x < 0)
    (h1 : 0 < form629 x)
    (h2 : 0 < form627 x)
    (h3 : 0 < form620 x)
    (h4 : 0 < form615 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form510 x)
    (h9 : 0 < form471 x)
    (h10 : 0 < form252 x)
    (h11 : 0 < form181 x)
    (h12 : 0 < form179 x)
    (h13 : 0 < form15 x)
    (h14 : 0 ≤ form1250 x)
    (h15 : form1348 x ≤ 0)
    (h16 : 0 ≤ form1685 x)
    : False := by
  unfold form1686 form629 form627 form620 form615 form524 form522 form515 form510 form471 form252 form181 form179 form15 form1250 form1348 form1685 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 2 * h13 + 1 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 567 would falsify these necessary sign disjuncts. -/
theorem conflict567 (x : Fin 35 → ℝ)
    (h0 : 0 < form1685 x)
    (h1 : 0 < form629 x)
    (h2 : 0 < form627 x)
    (h3 : 0 < form620 x)
    (h4 : 0 < form615 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form519 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form510 x)
    (h10 : 0 < form471 x)
    (h11 : 0 < form252 x)
    (h12 : 0 < form181 x)
    (h13 : 0 < form179 x)
    (h14 : 0 ≤ form1250 x)
    (h15 : form1364 x ≤ 0)
    (h16 : form1686 x ≤ 0)
    : False := by
  unfold form1685 form629 form627 form620 form615 form524 form522 form519 form515 form510 form471 form252 form181 form179 form1250 form1364 form1686 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 568 would falsify these necessary sign disjuncts. -/
theorem conflict568 (x : Fin 35 → ℝ)
    (h0 : form1685 x < 0)
    (h1 : form1369 x < 0)
    (h2 : 0 < form629 x)
    (h3 : 0 < form620 x)
    (h4 : 0 < form615 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form510 x)
    (h8 : 0 < form465 x)
    (h9 : form404 x < 0)
    (h10 : form116 x < 0)
    (h11 : form1540 x ≤ 0)
    (h12 : 0 ≤ form1562 x)
    (h13 : 0 ≤ form1609 x)
    (h14 : 0 ≤ form1640 x)
    (h15 : 0 ≤ form1732 x)
    (h16 : 0 ≤ form1748 x)
    : False := by
  unfold form1685 form1369 form629 form620 form615 form524 form522 form510 form465 form404 form116 form1540 form1562 form1609 form1640 form1732 form1748 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 3 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 1 * h13 + 2 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 569 would falsify these necessary sign disjuncts. -/
theorem conflict569 (x : Fin 35 → ℝ)
    (h0 : form1685 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form519 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form465 x)
    (h10 : 0 < form252 x)
    (h11 : 0 < form181 x)
    (h12 : 0 < form179 x)
    (h13 : form80 x < 0)
    (h14 : form78 x < 0)
    (h15 : 0 ≤ form1463 x)
    (h16 : form1532 x ≤ 0)
    : False := by
  unfold form1685 form731 form729 form719 form717 form524 form522 form519 form515 form465 form252 form181 form179 form80 form78 form1463 form1532 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 3 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 570 would falsify these necessary sign disjuncts. -/
theorem conflict570 (x : Fin 35 → ℝ)
    (h0 : form1414 x < 0)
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
    (h15 : form116 x < 0)
    (h16 : form78 x < 0)
    : False := by
  unfold form1414 form731 form729 form719 form717 form627 form624 form524 form522 form519 form515 form471 form465 form252 form181 form116 form78 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 571 would falsify these necessary sign disjuncts. -/
theorem conflict571 (x : Fin 35 → ℝ)
    (h0 : form1397 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form627 x)
    (h6 : 0 < form624 x)
    (h7 : 0 < form620 x)
    (h8 : 0 < form615 x)
    (h9 : 0 < form524 x)
    (h10 : 0 < form522 x)
    (h11 : 0 < form519 x)
    (h12 : 0 < form471 x)
    (h13 : 0 < form252 x)
    (h14 : form116 x < 0)
    (h15 : form80 x < 0)
    (h16 : form78 x < 0)
    : False := by
  unfold form1397 form731 form729 form719 form717 form627 form624 form620 form615 form524 form522 form519 form471 form252 form116 form80 form78 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 572 would falsify these necessary sign disjuncts. -/
theorem conflict572 (x : Fin 35 → ℝ)
    (h0 : form1389 x < 0)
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
    (h15 : form116 x < 0)
    (h16 : form78 x < 0)
    : False := by
  unfold form1389 form731 form729 form719 form717 form629 form627 form624 form620 form615 form522 form519 form471 form252 form181 form116 form78 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 573 would falsify these necessary sign disjuncts. -/
theorem conflict573 (x : Fin 35 → ℝ)
    (h0 : form1317 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form627 x)
    (h6 : 0 < form624 x)
    (h7 : 0 < form620 x)
    (h8 : 0 < form615 x)
    (h9 : 0 < form524 x)
    (h10 : 0 < form522 x)
    (h11 : 0 < form519 x)
    (h12 : 0 < form471 x)
    (h13 : 0 < form252 x)
    (h14 : form116 x < 0)
    (h15 : form80 x < 0)
    (h16 : form78 x < 0)
    : False := by
  unfold form1317 form731 form729 form719 form717 form627 form624 form620 form615 form524 form522 form519 form471 form252 form116 form80 form78 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 2 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 574 would falsify these necessary sign disjuncts. -/
theorem conflict574 (x : Fin 35 → ℝ)
    (h0 : 0 < form1260 x)
    (h1 : 0 < form629 x)
    (h2 : 0 < form627 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form471 x)
    (h5 : 0 < form465 x)
    (h6 : form404 x < 0)
    (h7 : 0 < form181 x)
    (h8 : 0 < form179 x)
    (h9 : form116 x < 0)
    (h10 : 0 ≤ form1250 x)
    (h11 : 0 ≤ form1463 x)
    (h12 : 0 ≤ form1540 x)
    (h13 : form1686 x ≤ 0)
    (h14 : form1700 x ≤ 0)
    (h15 : 0 ≤ form1714 x)
    (h16 : form1730 x ≤ 0)
    : False := by
  unfold form1260 form629 form627 form524 form471 form465 form404 form181 form179 form116 form1250 form1463 form1540 form1686 form1700 form1714 form1730 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 7 * h1 + 3 * h2 + 3 * h3 + 2 * h4 + 2 * h5 + 6 * h6 + 1 * h7 + 1 * h8 + 3 * h9 + 1 * h10 + 5 * h11 + 2 * h12 + 4 * h13 + 4 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 575 would falsify these necessary sign disjuncts. -/
theorem conflict575 (x : Fin 35 → ℝ)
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
    (h13 : form116 x < 0)
    (h14 : form80 x < 0)
    (h15 : form78 x < 0)
    (h16 : form1222 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form629 form627 form624 form524 form522 form519 form471 form252 form181 form116 form80 form78 form1222 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 2 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 576 would falsify these necessary sign disjuncts. -/
theorem conflict576 (x : Fin 35 → ℝ)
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
    (h14 : 0 ≤ form1463 x)
    (h15 : form1540 x ≤ 0)
    (h16 : form1548 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form629 form627 form524 form522 form519 form515 form471 form465 form252 form181 form1463 form1540 form1548 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 3 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 577 would falsify these necessary sign disjuncts. -/
theorem conflict577 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form629 x)
    (h5 : 0 < form627 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form471 x)
    (h9 : 0 < form252 x)
    (h10 : 0 < form181 x)
    (h11 : 0 < form179 x)
    (h12 : 0 < form176 x)
    (h13 : form80 x < 0)
    (h14 : form78 x < 0)
    (h15 : 0 ≤ form1052 x)
    (h16 : form1540 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form629 form627 form524 form522 form471 form252 form181 form179 form176 form80 form78 form1052 form1540 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 578 would falsify these necessary sign disjuncts. -/
theorem conflict578 (x : Fin 35 → ℝ)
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
    (h14 : form116 x < 0)
    (h15 : form78 x < 0)
    (h16 : form1414 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form627 form624 form524 form522 form519 form515 form471 form465 form252 form181 form116 form78 form1414 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 579 would falsify these necessary sign disjuncts. -/
theorem conflict579 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form717 x)
    (h3 : 0 < form627 x)
    (h4 : 0 < form624 x)
    (h5 : 0 < form620 x)
    (h6 : 0 < form615 x)
    (h7 : 0 < form524 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form519 x)
    (h10 : 0 < form510 x)
    (h11 : 0 < form471 x)
    (h12 : 0 < form465 x)
    (h13 : 0 < form179 x)
    (h14 : form1260 x ≤ 0)
    (h15 : form1290 x ≤ 0)
    (h16 : 0 ≤ form1538 x)
    : False := by
  unfold form731 form729 form717 form627 form624 form620 form615 form524 form522 form519 form510 form471 form465 form179 form1260 form1290 form1538 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 4 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 1 * h13 + 2 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 580 would falsify these necessary sign disjuncts. -/
theorem conflict580 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form717 x)
    (h3 : 0 < form627 x)
    (h4 : 0 < form624 x)
    (h5 : 0 < form620 x)
    (h6 : 0 < form615 x)
    (h7 : 0 < form524 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form519 x)
    (h10 : 0 < form510 x)
    (h11 : 0 < form465 x)
    (h12 : form1260 x ≤ 0)
    (h13 : form1290 x ≤ 0)
    (h14 : 0 ≤ form1400 x)
    (h15 : 0 ≤ form1554 x)
    (h16 : form1585 x ≤ 0)
    : False := by
  unfold form731 form729 form717 form627 form624 form620 form615 form524 form522 form519 form510 form465 form1260 form1290 form1400 form1554 form1585 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 581 would falsify these necessary sign disjuncts. -/
theorem conflict581 (x : Fin 35 → ℝ)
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
    (h15 : 0 ≤ form1226 x)
    (h16 : form1364 x ≤ 0)
    : False := by
  unfold form629 form627 form624 form620 form615 form524 form522 form519 form515 form510 form471 form465 form252 form181 form179 form1226 form1364 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 582 would falsify these necessary sign disjuncts. -/
theorem conflict582 (x : Fin 35 → ℝ)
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
    (h15 : form1364 x ≤ 0)
    (h16 : 0 ≤ form1514 x)
    : False := by
  unfold form629 form627 form624 form620 form615 form524 form522 form519 form515 form510 form471 form465 form252 form181 form179 form1364 form1514 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 583 would falsify these necessary sign disjuncts. -/
theorem conflict583 (x : Fin 35 → ℝ)
    (h0 : 0 < form629 x)
    (h1 : 0 < form627 x)
    (h2 : 0 < form620 x)
    (h3 : 0 < form615 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form519 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form510 x)
    (h9 : 0 < form471 x)
    (h10 : 0 < form252 x)
    (h11 : 0 < form181 x)
    (h12 : 0 < form179 x)
    (h13 : 0 ≤ form1250 x)
    (h14 : form1364 x ≤ 0)
    (h15 : 0 ≤ form1685 x)
    (h16 : form1686 x ≤ 0)
    : False := by
  unfold form629 form627 form620 form615 form524 form522 form519 form515 form510 form471 form252 form181 form179 form1250 form1364 form1685 form1686 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 584 would falsify these necessary sign disjuncts. -/
theorem conflict584 (x : Fin 35 → ℝ)
    (h0 : 0 < form1697 x)
    (h1 : 0 < form1696 x)
    (h2 : form1687 x < 0)
    (h3 : form1226 x < 0)
    (h4 : 0 < form1005 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form719 x)
    (h7 : 0 < form627 x)
    (h8 : 0 < form524 x)
    (h9 : 0 < form522 x)
    (h10 : 0 < form471 x)
    (h11 : form116 x < 0)
    (h12 : form1400 x ≤ 0)
    (h13 : 0 ≤ form1487 x)
    (h14 : form1540 x ≤ 0)
    (h15 : 0 ≤ form1686 x)
    (h16 : 0 ≤ form1700 x)
    (h17 : form1772 x ≤ 0)
    : False := by
  unfold form1697 form1696 form1687 form1226 form1005 form729 form719 form627 form524 form522 form471 form116 form1400 form1487 form1540 form1686 form1700 form1772 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 4 * h2 + 2 * h3 + 4 * h4 + 1 * h5 + 2 * h6 + 3 * h7 + 2 * h8 + 2 * h9 + 4 * h10 + 4 * h11 + 4 * h12 + 6 * h13 + 6 * h14 + 4 * h15 + 2 * h16 + 2 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 585 would falsify these necessary sign disjuncts. -/
theorem conflict585 (x : Fin 35 → ℝ)
    (h0 : form1688 x < 0)
    (h1 : 0 < form627 x)
    (h2 : 0 < form620 x)
    (h3 : 0 < form615 x)
    (h4 : 0 < form515 x)
    (h5 : 0 < form510 x)
    (h6 : form99 x < 0)
    (h7 : form97 x < 0)
    (h8 : form80 x < 0)
    (h9 : 0 < form60 x)
    (h10 : 0 < form41 x)
    (h11 : form1290 x ≤ 0)
    (h12 : 0 ≤ form1292 x)
    (h13 : 0 ≤ form1321 x)
    (h14 : form1424 x ≤ 0)
    (h15 : 0 ≤ form1540 x)
    (h16 : form1686 x ≤ 0)
    (h17 : 0 ≤ form1698 x)
    : False := by
  unfold form1688 form627 form620 form615 form515 form510 form99 form97 form80 form60 form41 form1290 form1292 form1321 form1424 form1540 form1686 form1698 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 586 would falsify these necessary sign disjuncts. -/
theorem conflict586 (x : Fin 35 → ℝ)
    (h0 : form1687 x < 0)
    (h1 : form1686 x < 0)
    (h2 : 0 < form1005 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form629 x)
    (h7 : 0 < form627 x)
    (h8 : 0 < form620 x)
    (h9 : 0 < form615 x)
    (h10 : 0 < form515 x)
    (h11 : 0 < form510 x)
    (h12 : 0 < form471 x)
    (h13 : 0 < form252 x)
    (h14 : form1290 x ≤ 0)
    (h15 : 0 ≤ form1487 x)
    (h16 : form1644 x ≤ 0)
    (h17 : form1700 x ≤ 0)
    : False := by
  unfold form1687 form1686 form1005 form731 form729 form717 form629 form627 form620 form615 form515 form510 form471 form252 form1290 form1487 form1644 form1700 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 2 * h12 + 2 * h13 + 1 * h14 + 2 * h15 + 1 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 587 would falsify these necessary sign disjuncts. -/
theorem conflict587 (x : Fin 35 → ℝ)
    (h0 : form1687 x < 0)
    (h1 : 0 < form1685 x)
    (h2 : 0 < form1005 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form629 x)
    (h5 : 0 < form627 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form471 x)
    (h9 : 0 < form181 x)
    (h10 : 0 < form179 x)
    (h11 : 0 ≤ form1250 x)
    (h12 : 0 ≤ form1260 x)
    (h13 : 0 ≤ form1298 x)
    (h14 : form1400 x ≤ 0)
    (h15 : form1540 x ≤ 0)
    (h16 : 0 ≤ form1698 x)
    (h17 : form1730 x ≤ 0)
    : False := by
  unfold form1687 form1685 form1005 form719 form629 form627 form524 form522 form471 form181 form179 form1250 form1260 form1298 form1400 form1540 form1698 form1730 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 5 * h1 + 1 * h2 + 3 * h3 + 9 * h4 + 8 * h5 + 1 * h6 + 2 * h7 + 7 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 5 * h12 + 1 * h13 + 1 * h14 + 7 * h15 + 1 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 588 would falsify these necessary sign disjuncts. -/
theorem conflict588 (x : Fin 35 → ℝ)
    (h0 : form1687 x < 0)
    (h1 : 0 < form1685 x)
    (h2 : 0 < form1005 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form629 x)
    (h5 : 0 < form627 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form471 x)
    (h9 : 0 < form181 x)
    (h10 : 0 < form179 x)
    (h11 : 0 ≤ form1250 x)
    (h12 : 0 ≤ form1260 x)
    (h13 : 0 ≤ form1298 x)
    (h14 : form1400 x ≤ 0)
    (h15 : form1540 x ≤ 0)
    (h16 : 0 ≤ form1698 x)
    (h17 : form1756 x ≤ 0)
    : False := by
  unfold form1687 form1685 form1005 form719 form629 form627 form524 form522 form471 form181 form179 form1250 form1260 form1298 form1400 form1540 form1698 form1756 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 5 * h1 + 1 * h2 + 3 * h3 + 9 * h4 + 8 * h5 + 1 * h6 + 2 * h7 + 7 * h8 + 3 * h9 + 2 * h10 + 1 * h11 + 5 * h12 + 1 * h13 + 1 * h14 + 7 * h15 + 1 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 589 would falsify these necessary sign disjuncts. -/
theorem conflict589 (x : Fin 35 → ℝ)
    (h0 : form1687 x < 0)
    (h1 : 0 < form1685 x)
    (h2 : 0 < form1005 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form629 x)
    (h5 : 0 < form627 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form471 x)
    (h9 : 0 < form181 x)
    (h10 : 0 < form179 x)
    (h11 : 0 ≤ form1250 x)
    (h12 : 0 ≤ form1260 x)
    (h13 : 0 ≤ form1298 x)
    (h14 : form1400 x ≤ 0)
    (h15 : form1540 x ≤ 0)
    (h16 : form1730 x ≤ 0)
    (h17 : 0 ≤ form1745 x)
    : False := by
  unfold form1687 form1685 form1005 form719 form629 form627 form524 form522 form471 form181 form179 form1250 form1260 form1298 form1400 form1540 form1730 form1745 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 5 * h1 + 1 * h2 + 3 * h3 + 9 * h4 + 8 * h5 + 1 * h6 + 2 * h7 + 7 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 5 * h12 + 1 * h13 + 1 * h14 + 7 * h15 + 1 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 590 would falsify these necessary sign disjuncts. -/
theorem conflict590 (x : Fin 35 → ℝ)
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
    (h13 : form1260 x ≤ 0)
    (h14 : form1290 x ≤ 0)
    (h15 : 0 ≤ form1432 x)
    (h16 : form1540 x ≤ 0)
    (h17 : 0 ≤ form1706 x)
    : False := by
  unfold form1687 form1685 form731 form729 form719 form717 form714 form629 form627 form524 form522 form519 form465 form1260 form1290 form1432 form1540 form1706 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 3 * h2 + 3 * h3 + 1 * h4 + 4 * h5 + 1 * h6 + 2 * h7 + 2 * h8 + 3 * h9 + 7 * h10 + 4 * h11 + 4 * h12 + 2 * h13 + 1 * h14 + 1 * h15 + 2 * h16 + 2 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 591 would falsify these necessary sign disjuncts. -/
theorem conflict591 (x : Fin 35 → ℝ)
    (h0 : form1687 x < 0)
    (h1 : 0 < form1006 x)
    (h2 : form868 x < 0)
    (h3 : 0 < form719 x)
    (h4 : 0 < form627 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form471 x)
    (h8 : form404 x < 0)
    (h9 : 0 < form181 x)
    (h10 : form116 x < 0)
    (h11 : 0 ≤ form1250 x)
    (h12 : 0 ≤ form1260 x)
    (h13 : 0 ≤ form1298 x)
    (h14 : 0 ≤ form1463 x)
    (h15 : form1540 x ≤ 0)
    (h16 : form1730 x ≤ 0)
    (h17 : 0 ≤ form1776 x)
    : False := by
  unfold form1687 form1006 form868 form719 form627 form524 form522 form471 form404 form181 form116 form1250 form1260 form1298 form1463 form1540 form1730 form1776 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 18 * h2 + 7 * h3 + 8 * h4 + 7 * h5 + 3 * h6 + 16 * h7 + 5 * h8 + 1 * h9 + 4 * h10 + 1 * h11 + 5 * h12 + 6 * h13 + 4 * h14 + 7 * h15 + 1 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 592 would falsify these necessary sign disjuncts. -/
theorem conflict592 (x : Fin 35 → ℝ)
    (h0 : form1686 x < 0)
    (h1 : 0 < form1684 x)
    (h2 : 0 < form1321 x)
    (h3 : 0 < form629 x)
    (h4 : 0 < form627 x)
    (h5 : 0 < form620 x)
    (h6 : 0 < form615 x)
    (h7 : 0 < form524 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form515 x)
    (h10 : 0 < form510 x)
    (h11 : 0 < form471 x)
    (h12 : 0 < form465 x)
    (h13 : 0 < form252 x)
    (h14 : 0 < form181 x)
    (h15 : 0 < form179 x)
    (h16 : 0 < form176 x)
    (h17 : form1252 x ≤ 0)
    : False := by
  unfold form1686 form1684 form1321 form629 form627 form620 form615 form524 form522 form515 form510 form471 form465 form252 form181 form179 form176 form1252 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 3 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 3 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 593 would falsify these necessary sign disjuncts. -/
theorem conflict593 (x : Fin 35 → ℝ)
    (h0 : form1686 x < 0)
    (h1 : form955 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form629 x)
    (h7 : 0 < form627 x)
    (h8 : 0 < form615 x)
    (h9 : 0 < form515 x)
    (h10 : 0 < form510 x)
    (h11 : 0 < form471 x)
    (h12 : 0 < form252 x)
    (h13 : 0 < form179 x)
    (h14 : form1290 x ≤ 0)
    (h15 : 0 ≤ form1487 x)
    (h16 : 0 ≤ form1685 x)
    (h17 : form1700 x ≤ 0)
    : False := by
  unfold form1686 form955 form731 form729 form719 form717 form629 form627 form615 form515 form510 form471 form252 form179 form1290 form1487 form1685 form1700 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 2 * h2 + 2 * h3 + 1 * h4 + 2 * h5 + 3 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 3 * h11 + 2 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 2 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 594 would falsify these necessary sign disjuncts. -/
theorem conflict594 (x : Fin 35 → ℝ)
    (h0 : form1686 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form629 x)
    (h6 : 0 < form627 x)
    (h7 : 0 < form615 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form510 x)
    (h10 : 0 < form471 x)
    (h11 : 0 < form252 x)
    (h12 : 0 < form179 x)
    (h13 : form955 x ≤ 0)
    (h14 : form1290 x ≤ 0)
    (h15 : 0 ≤ form1487 x)
    (h16 : 0 ≤ form1685 x)
    (h17 : form1700 x ≤ 0)
    : False := by
  unfold form1686 form731 form729 form719 form717 form629 form627 form615 form515 form510 form471 form252 form179 form955 form1290 form1487 form1685 form1700 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 2 * h4 + 3 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 3 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 2 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 595 would falsify these necessary sign disjuncts. -/
theorem conflict595 (x : Fin 35 → ℝ)
    (h0 : 0 < form1685 x)
    (h1 : 0 < form629 x)
    (h2 : 0 < form627 x)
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
    (h15 : form1268 x ≤ 0)
    (h16 : 0 ≤ form1321 x)
    (h17 : form1686 x ≤ 0)
    : False := by
  unfold form1685 form629 form627 form620 form615 form524 form522 form519 form515 form510 form471 form465 form252 form181 form179 form1268 form1321 form1686 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 596 would falsify these necessary sign disjuncts. -/
theorem conflict596 (x : Fin 35 → ℝ)
    (h0 : 0 < form1684 x)
    (h1 : 0 < form719 x)
    (h2 : 0 < form629 x)
    (h3 : 0 < form624 x)
    (h4 : 0 < form620 x)
    (h5 : 0 < form615 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form510 x)
    (h9 : 0 < form252 x)
    (h10 : 0 < form181 x)
    (h11 : form116 x < 0)
    (h12 : 0 < form18 x)
    (h13 : 0 ≤ form1250 x)
    (h14 : form1260 x ≤ 0)
    (h15 : form1268 x ≤ 0)
    (h16 : 0 ≤ form1540 x)
    (h17 : form1685 x ≤ 0)
    : False := by
  unfold form1684 form719 form629 form624 form620 form615 form524 form515 form510 form252 form181 form116 form18 form1250 form1260 form1268 form1540 form1685 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 5 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 3 * h11 + 2 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 2 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 597 would falsify these necessary sign disjuncts. -/
theorem conflict597 (x : Fin 35 → ℝ)
    (h0 : 0 < form1596 x)
    (h1 : form1141 x < 0)
    (h2 : form824 x < 0)
    (h3 : 0 < form629 x)
    (h4 : 0 < form627 x)
    (h5 : 0 < form620 x)
    (h6 : 0 < form615 x)
    (h7 : 0 < form524 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form519 x)
    (h10 : 0 < form515 x)
    (h11 : 0 < form510 x)
    (h12 : 0 < form504 x)
    (h13 : 0 < form465 x)
    (h14 : form1260 x ≤ 0)
    (h15 : 0 ≤ form1400 x)
    (h16 : form1540 x ≤ 0)
    (h17 : 0 ≤ form1562 x)
    : False := by
  unfold form1596 form1141 form824 form629 form627 form620 form615 form524 form522 form519 form515 form510 form504 form465 form1260 form1400 form1540 form1562 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 3 * h7 + 3 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 2 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 598 would falsify these necessary sign disjuncts. -/
theorem conflict598 (x : Fin 35 → ℝ)
    (h0 : form1422 x < 0)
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
    (h15 : form116 x < 0)
    (h16 : form80 x < 0)
    (h17 : form78 x < 0)
    : False := by
  unfold form1422 form731 form729 form719 form717 form629 form627 form624 form524 form522 form519 form515 form471 form465 form252 form116 form80 form78 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 599 would falsify these necessary sign disjuncts. -/
theorem conflict599 (x : Fin 35 → ℝ)
    (h0 : form1342 x < 0)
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
    (h15 : form116 x < 0)
    (h16 : form80 x < 0)
    (h17 : form78 x < 0)
    : False := by
  unfold form1342 form731 form729 form719 form717 form629 form627 form624 form524 form522 form519 form515 form471 form465 form252 form116 form80 form78 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 3 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 2 * h17
  exact (lt_irrefl _ impossible)

#print axioms conflict599
end E827Upper.Hard34293612544
