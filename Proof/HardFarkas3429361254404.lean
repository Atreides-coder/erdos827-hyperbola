module

public import Proof.HardForms34293612544
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace E827Upper.Hard34293612544
set_option maxHeartbeats 0
set_option maxRecDepth 20000

/-- Falsifying clause 400 would falsify these necessary sign disjuncts. -/
theorem conflict400 (x : Fin 35 → ℝ)
    (h0 : form1637 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form519 x)
    (h8 : 0 < form252 x)
    (h9 : form116 x < 0)
    (h10 : form80 x < 0)
    (h11 : form78 x < 0)
    : False := by
  unfold form1637 form731 form729 form719 form717 form524 form522 form519 form252 form116 form80 form78 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 401 would falsify these necessary sign disjuncts. -/
theorem conflict401 (x : Fin 35 → ℝ)
    (h0 : form1581 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form519 x)
    (h8 : 0 < form252 x)
    (h9 : form116 x < 0)
    (h10 : form80 x < 0)
    (h11 : form78 x < 0)
    : False := by
  unfold form1581 form731 form729 form719 form717 form524 form522 form519 form252 form116 form80 form78 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 2 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 402 would falsify these necessary sign disjuncts. -/
theorem conflict402 (x : Fin 35 → ℝ)
    (h0 : form1573 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form519 x)
    (h7 : 0 < form252 x)
    (h8 : 0 < form181 x)
    (h9 : 0 < form179 x)
    (h10 : form116 x < 0)
    (h11 : form78 x < 0)
    : False := by
  unfold form1573 form731 form729 form719 form717 form522 form519 form252 form181 form179 form116 form78 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 403 would falsify these necessary sign disjuncts. -/
theorem conflict403 (x : Fin 35 → ℝ)
    (h0 : form1554 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form627 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form519 x)
    (h8 : 0 < form465 x)
    (h9 : 0 < form179 x)
    (h10 : form1260 x ≤ 0)
    (h11 : 0 ≤ form1538 x)
    : False := by
  unfold form1554 form731 form729 form717 form627 form524 form522 form519 form465 form179 form1260 form1538 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 4 * h6 + 2 * h7 + 2 * h8 + 1 * h9 + 2 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 404 would falsify these necessary sign disjuncts. -/
theorem conflict404 (x : Fin 35 → ℝ)
    (h0 : form1540 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form627 x)
    (h3 : 0 < form624 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form519 x)
    (h7 : 0 < form471 x)
    (h8 : 0 < form465 x)
    (h9 : form1292 x ≤ 0)
    (h10 : 0 ≤ form1372 x)
    (h11 : 0 ≤ form1686 x)
    : False := by
  unfold form1540 form719 form627 form624 form524 form522 form519 form471 form465 form1292 form1372 form1686 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 405 would falsify these necessary sign disjuncts. -/
theorem conflict405 (x : Fin 35 → ℝ)
    (h0 : 0 < form1260 x)
    (h1 : 0 < form719 x)
    (h2 : 0 < form629 x)
    (h3 : 0 < form627 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form519 x)
    (h7 : 0 < form471 x)
    (h8 : 0 < form465 x)
    (h9 : form1540 x ≤ 0)
    (h10 : 0 ≤ form1685 x)
    (h11 : 0 ≤ form1764 x)
    : False := by
  unfold form1260 form719 form629 form627 form524 form522 form519 form471 form465 form1540 form1685 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 406 would falsify these necessary sign disjuncts. -/
theorem conflict406 (x : Fin 35 → ℝ)
    (h0 : form1104 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form629 x)
    (h3 : 0 < form627 x)
    (h4 : 0 < form624 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form519 x)
    (h8 : 0 < form471 x)
    (h9 : form116 x < 0)
    (h10 : form80 x < 0)
    (h11 : form78 x < 0)
    : False := by
  unfold form1104 form719 form629 form627 form624 form524 form522 form519 form471 form116 form80 form78 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 407 would falsify these necessary sign disjuncts. -/
theorem conflict407 (x : Fin 35 → ℝ)
    (h0 : form1024 x < 0)
    (h1 : 0 < form981 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form629 x)
    (h5 : 0 < form627 x)
    (h6 : 0 < form471 x)
    (h7 : 0 < form465 x)
    (h8 : form1250 x ≤ 0)
    (h9 : 0 ≤ form1463 x)
    (h10 : form1686 x ≤ 0)
    (h11 : form1700 x ≤ 0)
    : False := by
  unfold form1024 form981 form731 form729 form629 form627 form471 form465 form1250 form1463 form1686 form1700 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 408 would falsify these necessary sign disjuncts. -/
theorem conflict408 (x : Fin 35 → ℝ)
    (h0 : 0 < form981 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form629 x)
    (h4 : 0 < form627 x)
    (h5 : 0 < form471 x)
    (h6 : 0 < form465 x)
    (h7 : form1024 x ≤ 0)
    (h8 : form1250 x ≤ 0)
    (h9 : 0 ≤ form1463 x)
    (h10 : form1686 x ≤ 0)
    (h11 : form1700 x ≤ 0)
    : False := by
  unfold form981 form731 form729 form629 form627 form471 form465 form1024 form1250 form1463 form1686 form1700 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 409 would falsify these necessary sign disjuncts. -/
theorem conflict409 (x : Fin 35 → ℝ)
    (h0 : 0 < form981 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form629 x)
    (h4 : 0 < form627 x)
    (h5 : 0 < form471 x)
    (h6 : 0 < form252 x)
    (h7 : 0 < form179 x)
    (h8 : 0 ≤ form1463 x)
    (h9 : form1686 x ≤ 0)
    (h10 : form1700 x ≤ 0)
    (h11 : form1756 x ≤ 0)
    : False := by
  unfold form981 form731 form729 form629 form627 form471 form252 form179 form1463 form1686 form1700 form1756 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 410 would falsify these necessary sign disjuncts. -/
theorem conflict410 (x : Fin 35 → ℝ)
    (h0 : 0 < form978 x)
    (h1 : form868 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form471 x)
    (h5 : 0 < form252 x)
    (h6 : 0 < form179 x)
    (h7 : 0 ≤ form1400 x)
    (h8 : form1686 x ≤ 0)
    (h9 : form1700 x ≤ 0)
    (h10 : form1756 x ≤ 0)
    (h11 : 0 ≤ form1784 x)
    : False := by
  unfold form978 form868 form731 form729 form471 form252 form179 form1400 form1686 form1700 form1756 form1784 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 411 would falsify these necessary sign disjuncts. -/
theorem conflict411 (x : Fin 35 → ℝ)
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
    (h10 : form1540 x ≤ 0)
    (h11 : 0 ≤ form1722 x)
    : False := by
  unfold form731 form729 form719 form717 form629 form627 form524 form522 form519 form465 form1540 form1722 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 412 would falsify these necessary sign disjuncts. -/
theorem conflict412 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form629 x)
    (h5 : 0 < form627 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form471 x)
    (h9 : form80 x < 0)
    (h10 : form78 x < 0)
    (h11 : form1161 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form629 form627 form524 form522 form471 form80 form78 form1161 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 413 would falsify these necessary sign disjuncts. -/
theorem conflict413 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form629 x)
    (h5 : 0 < form627 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form471 x)
    (h9 : form1321 x ≤ 0)
    (h10 : 0 ≤ form1487 x)
    (h11 : form1540 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form629 form627 form524 form522 form471 form1321 form1487 form1540 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 414 would falsify these necessary sign disjuncts. -/
theorem conflict414 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form629 x)
    (h5 : 0 < form627 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : 0 ≤ form1298 x)
    (h9 : 0 ≤ form1400 x)
    (h10 : form1540 x ≤ 0)
    (h11 : form1585 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form629 form627 form524 form522 form1298 form1400 form1540 form1585 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 415 would falsify these necessary sign disjuncts. -/
theorem conflict415 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form627 x)
    (h5 : 0 < form624 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form519 x)
    (h8 : 0 < form471 x)
    (h9 : form116 x < 0)
    (h10 : form78 x < 0)
    (h11 : form1074 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form627 form624 form522 form519 form471 form116 form78 form1074 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 416 would falsify these necessary sign disjuncts. -/
theorem conflict416 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form519 x)
    (h7 : 0 < form465 x)
    (h8 : form116 x < 0)
    (h9 : form80 x < 0)
    (h10 : form78 x < 0)
    (h11 : form1121 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form524 form522 form519 form465 form116 form80 form78 form1121 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 417 would falsify these necessary sign disjuncts. -/
theorem conflict417 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form519 x)
    (h7 : 0 < form465 x)
    (h8 : form1260 x ≤ 0)
    (h9 : form1292 x ≤ 0)
    (h10 : form1321 x ≤ 0)
    (h11 : 0 ≤ form1487 x)
    : False := by
  unfold form731 form729 form719 form717 form524 form522 form519 form465 form1260 form1292 form1321 form1487 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 418 would falsify these necessary sign disjuncts. -/
theorem conflict418 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form519 x)
    (h7 : 0 < form252 x)
    (h8 : form116 x < 0)
    (h9 : form80 x < 0)
    (h10 : form78 x < 0)
    (h11 : form1581 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form524 form522 form519 form252 form116 form80 form78 form1581 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 419 would falsify these necessary sign disjuncts. -/
theorem conflict419 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form519 x)
    (h7 : 0 < form252 x)
    (h8 : form116 x < 0)
    (h9 : form80 x < 0)
    (h10 : form78 x < 0)
    (h11 : form1637 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form524 form522 form519 form252 form116 form80 form78 form1637 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 420 would falsify these necessary sign disjuncts. -/
theorem conflict420 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form519 x)
    (h6 : 0 < form252 x)
    (h7 : 0 < form181 x)
    (h8 : 0 < form179 x)
    (h9 : form116 x < 0)
    (h10 : form78 x < 0)
    (h11 : form1573 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form522 form519 form252 form181 form179 form116 form78 form1573 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 421 would falsify these necessary sign disjuncts. -/
theorem conflict421 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form717 x)
    (h3 : 0 < form627 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form519 x)
    (h7 : 0 < form471 x)
    (h8 : 0 < form465 x)
    (h9 : form1260 x ≤ 0)
    (h10 : form1321 x ≤ 0)
    (h11 : 0 ≤ form1640 x)
    : False := by
  unfold form731 form729 form717 form627 form524 form522 form519 form471 form465 form1260 form1321 form1640 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 422 would falsify these necessary sign disjuncts. -/
theorem conflict422 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form717 x)
    (h3 : 0 < form627 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form471 x)
    (h6 : 0 < form252 x)
    (h7 : 0 < form181 x)
    (h8 : 0 < form179 x)
    (h9 : 0 < form176 x)
    (h10 : form78 x < 0)
    (h11 : form1302 x ≤ 0)
    : False := by
  unfold form731 form729 form717 form627 form522 form471 form252 form181 form179 form176 form78 form1302 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 423 would falsify these necessary sign disjuncts. -/
theorem conflict423 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form629 x)
    (h2 : 0 < form627 x)
    (h3 : 0 < form624 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form519 x)
    (h7 : 0 < form471 x)
    (h8 : form116 x < 0)
    (h9 : form80 x < 0)
    (h10 : form78 x < 0)
    (h11 : form1104 x ≤ 0)
    : False := by
  unfold form719 form629 form627 form624 form524 form522 form519 form471 form116 form80 form78 form1104 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 424 would falsify these necessary sign disjuncts. -/
theorem conflict424 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form629 x)
    (h2 : 0 < form627 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form519 x)
    (h6 : 0 < form471 x)
    (h7 : 0 < form465 x)
    (h8 : form78 x < 0)
    (h9 : 0 ≤ form1372 x)
    (h10 : form1556 x ≤ 0)
    (h11 : 0 ≤ form1685 x)
    : False := by
  unfold form719 form629 form627 form524 form522 form519 form471 form465 form78 form1372 form1556 form1685 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 425 would falsify these necessary sign disjuncts. -/
theorem conflict425 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form629 x)
    (h2 : 0 < form627 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form519 x)
    (h6 : 0 < form471 x)
    (h7 : 0 < form465 x)
    (h8 : 0 ≤ form1260 x)
    (h9 : form1540 x ≤ 0)
    (h10 : 0 ≤ form1685 x)
    (h11 : 0 ≤ form1764 x)
    : False := by
  unfold form719 form629 form627 form524 form522 form519 form471 form465 form1260 form1540 form1685 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 426 would falsify these necessary sign disjuncts. -/
theorem conflict426 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form629 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form519 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form465 x)
    (h7 : 0 < form252 x)
    (h8 : 0 < form181 x)
    (h9 : form80 x < 0)
    (h10 : 0 ≤ form1226 x)
    (h11 : form1548 x ≤ 0)
    : False := by
  unfold form719 form629 form524 form522 form519 form515 form465 form252 form181 form80 form1226 form1548 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 3 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 2 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 427 would falsify these necessary sign disjuncts. -/
theorem conflict427 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form629 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form519 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form252 x)
    (h7 : 0 < form181 x)
    (h8 : 0 < form179 x)
    (h9 : form80 x < 0)
    (h10 : 0 ≤ form1250 x)
    (h11 : form1532 x ≤ 0)
    : False := by
  unfold form719 form629 form524 form522 form519 form515 form252 form181 form179 form80 form1250 form1532 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 3 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 428 would falsify these necessary sign disjuncts. -/
theorem conflict428 (x : Fin 35 → ℝ)
    (h0 : 0 < form629 x)
    (h1 : 0 < form627 x)
    (h2 : 0 < form624 x)
    (h3 : 0 < form620 x)
    (h4 : 0 < form615 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form510 x)
    (h7 : 0 < form471 x)
    (h8 : 0 < form181 x)
    (h9 : form1076 x ≤ 0)
    (h10 : 0 ≤ form1538 x)
    (h11 : form1772 x ≤ 0)
    : False := by
  unfold form629 form627 form624 form620 form615 form524 form510 form471 form181 form1076 form1538 form1772 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 429 would falsify these necessary sign disjuncts. -/
theorem conflict429 (x : Fin 35 → ℝ)
    (h0 : 0 < form627 x)
    (h1 : 0 < form624 x)
    (h2 : 0 < form620 x)
    (h3 : 0 < form615 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form519 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form510 x)
    (h8 : 0 < form471 x)
    (h9 : 0 < form252 x)
    (h10 : 0 ≤ form1250 x)
    (h11 : form1290 x ≤ 0)
    : False := by
  unfold form627 form624 form620 form615 form522 form519 form515 form510 form471 form252 form1250 form1290 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 430 would falsify these necessary sign disjuncts. -/
theorem conflict430 (x : Fin 35 → ℝ)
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
    (h10 : 0 ≤ form1514 x)
    (h11 : form1588 x ≤ 0)
    : False := by
  unfold form524 form522 form519 form515 form471 form465 form252 form181 form179 form176 form1514 form1588 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 431 would falsify these necessary sign disjuncts. -/
theorem conflict431 (x : Fin 35 → ℝ)
    (h0 : 0 < form1764 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form629 x)
    (h6 : 0 < form252 x)
    (h7 : 0 < form179 x)
    (h8 : 0 ≤ form1400 x)
    (h9 : form1686 x ≤ 0)
    (h10 : form1700 x ≤ 0)
    (h11 : 0 ≤ form1738 x)
    (h12 : form1756 x ≤ 0)
    : False := by
  unfold form1764 form731 form729 form719 form717 form629 form252 form179 form1400 form1686 form1700 form1738 form1756 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 2 * h4 + 4 * h5 + 2 * h6 + 2 * h7 + 2 * h8 + 3 * h9 + 3 * h10 + 2 * h11 + 2 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 432 would falsify these necessary sign disjuncts. -/
theorem conflict432 (x : Fin 35 → ℝ)
    (h0 : 0 < form1700 x)
    (h1 : 0 < form719 x)
    (h2 : 0 < form627 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form519 x)
    (h6 : 0 < form160 x)
    (h7 : 0 ≤ form1250 x)
    (h8 : 0 ≤ form1260 x)
    (h9 : form1540 x ≤ 0)
    (h10 : form1585 x ≤ 0)
    (h11 : form1596 x ≤ 0)
    (h12 : 0 ≤ form1685 x)
    : False := by
  unfold form1700 form719 form627 form524 form522 form519 form160 form1250 form1260 form1540 form1585 form1596 form1685 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 433 would falsify these necessary sign disjuncts. -/
theorem conflict433 (x : Fin 35 → ℝ)
    (h0 : form1687 x < 0)
    (h1 : 0 < form1684 x)
    (h2 : 0 < form1290 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form714 x)
    (h5 : 0 < form629 x)
    (h6 : 0 < form627 x)
    (h7 : 0 < form524 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form181 x)
    (h10 : 0 < form179 x)
    (h11 : form1348 x ≤ 0)
    (h12 : 0 ≤ form1685 x)
    : False := by
  unfold form1687 form1684 form1290 form717 form714 form629 form627 form524 form522 form181 form179 form1348 form1685 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 434 would falsify these necessary sign disjuncts. -/
theorem conflict434 (x : Fin 35 → ℝ)
    (h0 : form1686 x < 0)
    (h1 : 0 < form1684 x)
    (h2 : form809 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form629 x)
    (h7 : 0 < form627 x)
    (h8 : 0 < form524 x)
    (h9 : form1260 x ≤ 0)
    (h10 : 0 ≤ form1424 x)
    (h11 : form1585 x ≤ 0)
    (h12 : form1700 x ≤ 0)
    : False := by
  unfold form1686 form1684 form809 form731 form729 form717 form629 form627 form524 form1260 form1424 form1585 form1700 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 2 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 435 would falsify these necessary sign disjuncts. -/
theorem conflict435 (x : Fin 35 → ℝ)
    (h0 : form1686 x < 0)
    (h1 : 0 < form1684 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form629 x)
    (h6 : 0 < form627 x)
    (h7 : 0 < form524 x)
    (h8 : form809 x ≤ 0)
    (h9 : form1260 x ≤ 0)
    (h10 : 0 ≤ form1424 x)
    (h11 : form1585 x ≤ 0)
    (h12 : form1700 x ≤ 0)
    : False := by
  unfold form1686 form1684 form731 form729 form717 form629 form627 form524 form809 form1260 form1424 form1585 form1700 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 2 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 2 * h10 + 2 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 436 would falsify these necessary sign disjuncts. -/
theorem conflict436 (x : Fin 35 → ℝ)
    (h0 : form1686 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : form824 x < 0)
    (h3 : 0 < form719 x)
    (h4 : 0 < form629 x)
    (h5 : 0 < form627 x)
    (h6 : 0 < form524 x)
    (h7 : form1292 x ≤ 0)
    (h8 : 0 ≤ form1487 x)
    (h9 : 0 ≤ form1540 x)
    (h10 : 0 ≤ form1656 x)
    (h11 : 0 ≤ form1685 x)
    (h12 : form1700 x ≤ 0)
    : False := by
  unfold form1686 form1013 form824 form719 form629 form627 form524 form1292 form1487 form1540 form1656 form1685 form1700 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 3 * h4 + 2 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 2 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 437 would falsify these necessary sign disjuncts. -/
theorem conflict437 (x : Fin 35 → ℝ)
    (h0 : 0 < form1684 x)
    (h1 : form1487 x < 0)
    (h2 : 0 < form1260 x)
    (h3 : 0 < form629 x)
    (h4 : 0 < form627 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form181 x)
    (h8 : 0 ≤ form1250 x)
    (h9 : 0 ≤ form1400 x)
    (h10 : form1540 x ≤ 0)
    (h11 : form1585 x ≤ 0)
    (h12 : 0 ≤ form1685 x)
    : False := by
  unfold form1684 form1487 form1260 form629 form627 form524 form522 form181 form1250 form1400 form1540 form1585 form1685 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 438 would falsify these necessary sign disjuncts. -/
theorem conflict438 (x : Fin 35 → ℝ)
    (h0 : 0 < form1684 x)
    (h1 : form824 x < 0)
    (h2 : 0 < form629 x)
    (h3 : 0 < form627 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form465 x)
    (h7 : 0 < form181 x)
    (h8 : 0 < form179 x)
    (h9 : 0 ≤ form1226 x)
    (h10 : 0 ≤ form1424 x)
    (h11 : form1540 x ≤ 0)
    (h12 : form1585 x ≤ 0)
    : False := by
  unfold form1684 form824 form629 form627 form524 form522 form465 form181 form179 form1226 form1424 form1540 form1585 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 2 * h3 + 3 * h4 + 3 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 439 would falsify these necessary sign disjuncts. -/
theorem conflict439 (x : Fin 35 → ℝ)
    (h0 : 0 < form1684 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form629 x)
    (h5 : 0 < form627 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : 0 ≤ form1424 x)
    (h9 : form1540 x ≤ 0)
    (h10 : form1585 x ≤ 0)
    (h11 : form1700 x ≤ 0)
    (h12 : 0 ≤ form1748 x)
    : False := by
  unfold form1684 form731 form729 form717 form629 form627 form524 form522 form1424 form1540 form1585 form1700 form1748 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 440 would falsify these necessary sign disjuncts. -/
theorem conflict440 (x : Fin 35 → ℝ)
    (h0 : 0 < form1684 x)
    (h1 : 0 < form719 x)
    (h2 : 0 < form629 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form252 x)
    (h7 : 0 < form181 x)
    (h8 : 0 < form179 x)
    (h9 : form116 x < 0)
    (h10 : 0 ≤ form1250 x)
    (h11 : form1532 x ≤ 0)
    (h12 : form1685 x ≤ 0)
    : False := by
  unfold form1684 form719 form629 form524 form522 form515 form252 form181 form179 form116 form1250 form1532 form1685 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 3 * h0 + 1 * h1 + 1 * h2 + 4 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 441 would falsify these necessary sign disjuncts. -/
theorem conflict441 (x : Fin 35 → ℝ)
    (h0 : form1554 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form627 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form519 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form465 x)
    (h10 : 0 < form179 x)
    (h11 : form1260 x ≤ 0)
    (h12 : 0 ≤ form1714 x)
    : False := by
  unfold form1554 form731 form729 form717 form627 form524 form522 form519 form515 form465 form179 form1260 form1714 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 5 * h6 + 3 * h7 + 1 * h8 + 3 * h9 + 1 * h10 + 2 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 442 would falsify these necessary sign disjuncts. -/
theorem conflict442 (x : Fin 35 → ℝ)
    (h0 : 0 < form1548 x)
    (h1 : 0 < form629 x)
    (h2 : 0 < form627 x)
    (h3 : 0 < form624 x)
    (h4 : 0 < form620 x)
    (h5 : 0 < form615 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form519 x)
    (h8 : 0 < form510 x)
    (h9 : 0 < form471 x)
    (h10 : 0 < form179 x)
    (h11 : 0 < form176 x)
    (h12 : form1252 x ≤ 0)
    : False := by
  unfold form1548 form629 form627 form624 form620 form615 form522 form519 form510 form471 form179 form176 form1252 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 443 would falsify these necessary sign disjuncts. -/
theorem conflict443 (x : Fin 35 → ℝ)
    (h0 : form1509 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form519 x)
    (h8 : 0 < form252 x)
    (h9 : 0 < form181 x)
    (h10 : form116 x < 0)
    (h11 : form80 x < 0)
    (h12 : form78 x < 0)
    : False := by
  unfold form1509 form731 form729 form719 form717 form524 form522 form519 form252 form181 form116 form80 form78 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 2 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 444 would falsify these necessary sign disjuncts. -/
theorem conflict444 (x : Fin 35 → ℝ)
    (h0 : form1493 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form252 x)
    (h8 : 0 < form181 x)
    (h9 : 0 < form179 x)
    (h10 : 0 < form176 x)
    (h11 : form80 x < 0)
    (h12 : form78 x < 0)
    : False := by
  unfold form1493 form731 form729 form719 form717 form524 form522 form252 form181 form179 form176 form80 form78 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 445 would falsify these necessary sign disjuncts. -/
theorem conflict445 (x : Fin 35 → ℝ)
    (h0 : form1290 x < 0)
    (h1 : 0 < form627 x)
    (h2 : 0 < form624 x)
    (h3 : 0 < form620 x)
    (h4 : 0 < form615 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form519 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form510 x)
    (h9 : 0 < form471 x)
    (h10 : 0 < form465 x)
    (h11 : 0 < form252 x)
    (h12 : 0 ≤ form1514 x)
    : False := by
  unfold form1290 form627 form624 form620 form615 form522 form519 form515 form510 form471 form465 form252 form1514 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 446 would falsify these necessary sign disjuncts. -/
theorem conflict446 (x : Fin 35 → ℝ)
    (h0 : form1112 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form629 x)
    (h3 : 0 < form627 x)
    (h4 : 0 < form624 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form519 x)
    (h8 : 0 < form471 x)
    (h9 : 0 < form465 x)
    (h10 : form116 x < 0)
    (h11 : form80 x < 0)
    (h12 : form78 x < 0)
    : False := by
  unfold form1112 form719 form629 form627 form624 form524 form522 form519 form471 form465 form116 form80 form78 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 447 would falsify these necessary sign disjuncts. -/
theorem conflict447 (x : Fin 35 → ℝ)
    (h0 : 0 < form978 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form629 x)
    (h4 : 0 < form627 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form465 x)
    (h8 : form404 x < 0)
    (h9 : 0 ≤ form1487 x)
    (h10 : form1540 x ≤ 0)
    (h11 : form1685 x ≤ 0)
    (h12 : 0 ≤ form1706 x)
    : False := by
  unfold form978 form731 form729 form629 form627 form524 form522 form465 form404 form1487 form1540 form1685 form1706 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 448 would falsify these necessary sign disjuncts. -/
theorem conflict448 (x : Fin 35 → ℝ)
    (h0 : 0 < form958 x)
    (h1 : 0 < form629 x)
    (h2 : 0 < form627 x)
    (h3 : 0 < form620 x)
    (h4 : 0 < form524 x)
    (h5 : form404 x < 0)
    (h6 : form116 x < 0)
    (h7 : 0 ≤ form1250 x)
    (h8 : 0 ≤ form1463 x)
    (h9 : 0 ≤ form1540 x)
    (h10 : form1686 x ≤ 0)
    (h11 : form1700 x ≤ 0)
    (h12 : form1730 x ≤ 0)
    : False := by
  unfold form958 form629 form627 form620 form524 form404 form116 form1250 form1463 form1540 form1686 form1700 form1730 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 449 would falsify these necessary sign disjuncts. -/
theorem conflict449 (x : Fin 35 → ℝ)
    (h0 : 0 < form734 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form629 x)
    (h6 : 0 < form179 x)
    (h7 : 0 ≤ form965 x)
    (h8 : 0 ≤ form1400 x)
    (h9 : form1686 x ≤ 0)
    (h10 : form1700 x ≤ 0)
    (h11 : 0 ≤ form1738 x)
    (h12 : form1756 x ≤ 0)
    : False := by
  unfold form734 form731 form729 form719 form717 form629 form179 form965 form1400 form1686 form1700 form1738 form1756 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 450 would falsify these necessary sign disjuncts. -/
theorem conflict450 (x : Fin 35 → ℝ)
    (h0 : 0 < form734 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form629 x)
    (h3 : 0 < form627 x)
    (h4 : 0 < form515 x)
    (h5 : 0 < form510 x)
    (h6 : 0 < form179 x)
    (h7 : 0 ≤ form908 x)
    (h8 : 0 ≤ form1321 x)
    (h9 : form1364 x ≤ 0)
    (h10 : 0 ≤ form1540 x)
    (h11 : form1686 x ≤ 0)
    (h12 : form1700 x ≤ 0)
    : False := by
  unfold form734 form731 form629 form627 form515 form510 form179 form908 form1321 form1364 form1540 form1686 form1700 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 451 would falsify these necessary sign disjuncts. -/
theorem conflict451 (x : Fin 35 → ℝ)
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
    (h10 : 0 ≤ form1463 x)
    (h11 : form1540 x ≤ 0)
    (h12 : form1585 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form629 form627 form524 form522 form519 form465 form1463 form1540 form1585 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 452 would falsify these necessary sign disjuncts. -/
theorem conflict452 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form629 x)
    (h5 : 0 < form627 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form471 x)
    (h9 : 0 < form465 x)
    (h10 : form80 x < 0)
    (h11 : form78 x < 0)
    (h12 : form1169 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form629 form627 form524 form522 form471 form465 form80 form78 form1169 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 453 would falsify these necessary sign disjuncts. -/
theorem conflict453 (x : Fin 35 → ℝ)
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
    (h10 : form80 x < 0)
    (h11 : form78 x < 0)
    (h12 : form1462 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form629 form627 form524 form522 form471 form252 form80 form78 form1462 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 454 would falsify these necessary sign disjuncts. -/
theorem conflict454 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form627 x)
    (h5 : 0 < form624 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form519 x)
    (h8 : 0 < form471 x)
    (h9 : 0 < form465 x)
    (h10 : form116 x < 0)
    (h11 : form78 x < 0)
    (h12 : form1082 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form627 form624 form522 form519 form471 form465 form116 form78 form1082 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 455 would falsify these necessary sign disjuncts. -/
theorem conflict455 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form519 x)
    (h7 : 0 < form252 x)
    (h8 : 0 < form181 x)
    (h9 : form116 x < 0)
    (h10 : form80 x < 0)
    (h11 : form78 x < 0)
    (h12 : form1509 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form524 form522 form519 form252 form181 form116 form80 form78 form1509 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 456 would falsify these necessary sign disjuncts. -/
theorem conflict456 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form252 x)
    (h7 : 0 < form181 x)
    (h8 : 0 < form179 x)
    (h9 : 0 < form176 x)
    (h10 : form80 x < 0)
    (h11 : form78 x < 0)
    (h12 : form1493 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form524 form522 form252 form181 form179 form176 form80 form78 form1493 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 457 would falsify these necessary sign disjuncts. -/
theorem conflict457 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form717 x)
    (h3 : 0 < form629 x)
    (h4 : 0 < form627 x)
    (h5 : 0 < form624 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form519 x)
    (h9 : 0 < form465 x)
    (h10 : 0 ≤ form1400 x)
    (h11 : form1524 x ≤ 0)
    (h12 : form1585 x ≤ 0)
    : False := by
  unfold form731 form729 form717 form629 form627 form624 form524 form522 form519 form465 form1400 form1524 form1585 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 458 would falsify these necessary sign disjuncts. -/
theorem conflict458 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form717 x)
    (h3 : 0 < form627 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form519 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form465 x)
    (h9 : 0 < form179 x)
    (h10 : form1260 x ≤ 0)
    (h11 : form1604 x ≤ 0)
    (h12 : 0 ≤ form1761 x)
    : False := by
  unfold form731 form729 form717 form627 form524 form522 form519 form515 form465 form179 form1260 form1604 form1761 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 3 * h4 + 6 * h5 + 3 * h6 + 1 * h7 + 3 * h8 + 2 * h9 + 2 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 459 would falsify these necessary sign disjuncts. -/
theorem conflict459 (x : Fin 35 → ℝ)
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
    (h10 : form78 x < 0)
    (h11 : 0 ≤ form1400 x)
    (h12 : form1548 x ≤ 0)
    : False := by
  unfold form731 form729 form717 form524 form522 form519 form515 form465 form252 form181 form78 form1400 form1548 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 460 would falsify these necessary sign disjuncts. -/
theorem conflict460 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form717 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form519 x)
    (h6 : 0 < form465 x)
    (h7 : 0 < form252 x)
    (h8 : 0 < form181 x)
    (h9 : 0 < form179 x)
    (h10 : form1260 x ≤ 0)
    (h11 : 0 ≤ form1400 x)
    (h12 : form1708 x ≤ 0)
    : False := by
  unfold form731 form729 form717 form524 form522 form519 form465 form252 form181 form179 form1260 form1400 form1708 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 461 would falsify these necessary sign disjuncts. -/
theorem conflict461 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form629 x)
    (h2 : 0 < form627 x)
    (h3 : 0 < form624 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form519 x)
    (h7 : 0 < form471 x)
    (h8 : 0 < form465 x)
    (h9 : form116 x < 0)
    (h10 : form80 x < 0)
    (h11 : form78 x < 0)
    (h12 : form1112 x ≤ 0)
    : False := by
  unfold form719 form629 form627 form624 form524 form522 form519 form471 form465 form116 form80 form78 form1112 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 462 would falsify these necessary sign disjuncts. -/
theorem conflict462 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form629 x)
    (h2 : 0 < form627 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form181 x)
    (h6 : form80 x < 0)
    (h7 : 0 ≤ form1226 x)
    (h8 : 0 ≤ form1298 x)
    (h9 : form1585 x ≤ 0)
    (h10 : form1596 x ≤ 0)
    (h11 : form1732 x ≤ 0)
    (h12 : 0 ≤ form1748 x)
    : False := by
  unfold form719 form629 form627 form524 form522 form181 form80 form1226 form1298 form1585 form1596 form1732 form1748 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 3 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 463 would falsify these necessary sign disjuncts. -/
theorem conflict463 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form629 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form519 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form252 x)
    (h7 : 0 < form181 x)
    (h8 : 0 < form179 x)
    (h9 : 0 < form176 x)
    (h10 : form80 x < 0)
    (h11 : 0 ≤ form1250 x)
    (h12 : form1516 x ≤ 0)
    : False := by
  unfold form719 form629 form524 form522 form519 form515 form252 form181 form179 form176 form80 form1250 form1516 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 3 * h2 + 2 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 464 would falsify these necessary sign disjuncts. -/
theorem conflict464 (x : Fin 35 → ℝ)
    (h0 : 0 < form627 x)
    (h1 : 0 < form624 x)
    (h2 : 0 < form620 x)
    (h3 : 0 < form615 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form519 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form510 x)
    (h8 : 0 < form471 x)
    (h9 : 0 < form465 x)
    (h10 : 0 < form252 x)
    (h11 : 0 ≤ form1226 x)
    (h12 : form1290 x ≤ 0)
    : False := by
  unfold form627 form624 form620 form615 form522 form519 form515 form510 form471 form465 form252 form1226 form1290 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 465 would falsify these necessary sign disjuncts. -/
theorem conflict465 (x : Fin 35 → ℝ)
    (h0 : 0 < form627 x)
    (h1 : 0 < form624 x)
    (h2 : 0 < form620 x)
    (h3 : 0 < form615 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form519 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form510 x)
    (h8 : 0 < form471 x)
    (h9 : 0 < form465 x)
    (h10 : 0 < form252 x)
    (h11 : form1290 x ≤ 0)
    (h12 : 0 ≤ form1514 x)
    : False := by
  unfold form627 form624 form620 form615 form522 form519 form515 form510 form471 form465 form252 form1290 form1514 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 466 would falsify these necessary sign disjuncts. -/
theorem conflict466 (x : Fin 35 → ℝ)
    (h0 : 0 < form1700 x)
    (h1 : form1585 x < 0)
    (h2 : 0 < form1292 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form627 x)
    (h8 : 0 < form524 x)
    (h9 : 0 < form522 x)
    (h10 : 0 ≤ form1487 x)
    (h11 : form1540 x ≤ 0)
    (h12 : form1685 x ≤ 0)
    (h13 : 0 ≤ form1686 x)
    : False := by
  unfold form1700 form1585 form1292 form731 form729 form719 form717 form627 form524 form522 form1487 form1540 form1685 form1686 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 467 would falsify these necessary sign disjuncts. -/
theorem conflict467 (x : Fin 35 → ℝ)
    (h0 : 0 < form1700 x)
    (h1 : 0 < form1292 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form627 x)
    (h7 : 0 < form524 x)
    (h8 : 0 < form522 x)
    (h9 : 0 ≤ form1487 x)
    (h10 : form1540 x ≤ 0)
    (h11 : form1585 x ≤ 0)
    (h12 : form1685 x ≤ 0)
    (h13 : 0 ≤ form1686 x)
    : False := by
  unfold form1700 form1292 form731 form729 form719 form717 form627 form524 form522 form1487 form1540 form1585 form1685 form1686 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 468 would falsify these necessary sign disjuncts. -/
theorem conflict468 (x : Fin 35 → ℝ)
    (h0 : form1686 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form629 x)
    (h6 : 0 < form627 x)
    (h7 : 0 < form524 x)
    (h8 : 0 < form471 x)
    (h9 : 0 ≤ form1487 x)
    (h10 : form1556 x ≤ 0)
    (h11 : form1585 x ≤ 0)
    (h12 : 0 ≤ form1685 x)
    (h13 : form1700 x ≤ 0)
    : False := by
  unfold form1686 form731 form729 form719 form717 form629 form627 form524 form471 form1487 form1556 form1585 form1685 form1700 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 3 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 469 would falsify these necessary sign disjuncts. -/
theorem conflict469 (x : Fin 35 → ℝ)
    (h0 : form1686 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form629 x)
    (h6 : 0 < form627 x)
    (h7 : 0 < form524 x)
    (h8 : form404 x < 0)
    (h9 : form1292 x ≤ 0)
    (h10 : 0 ≤ form1487 x)
    (h11 : 0 ≤ form1601 x)
    (h12 : 0 ≤ form1685 x)
    (h13 : form1700 x ≤ 0)
    : False := by
  unfold form1686 form731 form729 form719 form717 form629 form627 form524 form404 form1292 form1487 form1601 form1685 form1700 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 470 would falsify these necessary sign disjuncts. -/
theorem conflict470 (x : Fin 35 → ℝ)
    (h0 : form1686 x < 0)
    (h1 : 0 < form629 x)
    (h2 : 0 < form627 x)
    (h3 : 0 < form620 x)
    (h4 : 0 < form615 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form519 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form510 x)
    (h9 : 0 < form471 x)
    (h10 : 0 < form252 x)
    (h11 : 0 ≤ form1250 x)
    (h12 : form1290 x ≤ 0)
    (h13 : 0 ≤ form1685 x)
    : False := by
  unfold form1686 form629 form627 form620 form615 form522 form519 form515 form510 form471 form252 form1250 form1290 form1685 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 471 would falsify these necessary sign disjuncts. -/
theorem conflict471 (x : Fin 35 → ℝ)
    (h0 : form1686 x < 0)
    (h1 : 0 < form629 x)
    (h2 : 0 < form620 x)
    (h3 : 0 < form615 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form510 x)
    (h7 : 0 < form471 x)
    (h8 : 0 < form252 x)
    (h9 : 0 < form181 x)
    (h10 : form79 x < 0)
    (h11 : form1284 x ≤ 0)
    (h12 : 0 ≤ form1540 x)
    (h13 : 0 ≤ form1585 x)
    : False := by
  unfold form1686 form629 form620 form615 form524 form515 form510 form471 form252 form181 form79 form1284 form1540 form1585 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 472 would falsify these necessary sign disjuncts. -/
theorem conflict472 (x : Fin 35 → ℝ)
    (h0 : 0 < form1685 x)
    (h1 : 0 < form1260 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form629 x)
    (h4 : 0 < form627 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form519 x)
    (h7 : 0 < form471 x)
    (h8 : 0 < form181 x)
    (h9 : 0 ≤ form1250 x)
    (h10 : form1292 x ≤ 0)
    (h11 : form1321 x ≤ 0)
    (h12 : form1686 x ≤ 0)
    (h13 : form1700 x ≤ 0)
    : False := by
  unfold form1685 form1260 form719 form629 form627 form524 form519 form471 form181 form1250 form1292 form1321 form1686 form1700 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 3 * h0 + 1 * h1 + 1 * h2 + 3 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 473 would falsify these necessary sign disjuncts. -/
theorem conflict473 (x : Fin 35 → ℝ)
    (h0 : 0 < form1685 x)
    (h1 : 0 < form629 x)
    (h2 : 0 < form627 x)
    (h3 : 0 < form620 x)
    (h4 : 0 < form615 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form519 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form510 x)
    (h9 : 0 < form471 x)
    (h10 : 0 < form252 x)
    (h11 : 0 ≤ form1250 x)
    (h12 : form1290 x ≤ 0)
    (h13 : form1686 x ≤ 0)
    : False := by
  unfold form1685 form629 form627 form620 form615 form522 form519 form515 form510 form471 form252 form1250 form1290 form1686 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 474 would falsify these necessary sign disjuncts. -/
theorem conflict474 (x : Fin 35 → ℝ)
    (h0 : 0 < form1684 x)
    (h1 : 0 < form1596 x)
    (h2 : form809 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form629 x)
    (h7 : 0 < form627 x)
    (h8 : 0 < form524 x)
    (h9 : form1260 x ≤ 0)
    (h10 : 0 ≤ form1424 x)
    (h11 : form1540 x ≤ 0)
    (h12 : form1585 x ≤ 0)
    (h13 : form1700 x ≤ 0)
    : False := by
  unfold form1684 form1596 form809 form731 form729 form717 form629 form627 form524 form1260 form1424 form1540 form1585 form1700 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 2 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 475 would falsify these necessary sign disjuncts. -/
theorem conflict475 (x : Fin 35 → ℝ)
    (h0 : 0 < form1684 x)
    (h1 : 0 < form1596 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form629 x)
    (h6 : 0 < form627 x)
    (h7 : 0 < form524 x)
    (h8 : form809 x ≤ 0)
    (h9 : form1260 x ≤ 0)
    (h10 : 0 ≤ form1424 x)
    (h11 : form1540 x ≤ 0)
    (h12 : form1585 x ≤ 0)
    (h13 : form1700 x ≤ 0)
    : False := by
  unfold form1684 form1596 form731 form729 form717 form629 form627 form524 form809 form1260 form1424 form1540 form1585 form1700 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 2 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 2 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 476 would falsify these necessary sign disjuncts. -/
theorem conflict476 (x : Fin 35 → ℝ)
    (h0 : 0 < form1684 x)
    (h1 : 0 < form1596 x)
    (h2 : 0 < form620 x)
    (h3 : 0 < form615 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form510 x)
    (h8 : 0 < form465 x)
    (h9 : form116 x < 0)
    (h10 : form1260 x ≤ 0)
    (h11 : form1290 x ≤ 0)
    (h12 : form1685 x ≤ 0)
    (h13 : 0 ≤ form1730 x)
    : False := by
  unfold form1684 form1596 form620 form615 form524 form522 form515 form510 form465 form116 form1260 form1290 form1685 form1730 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 477 would falsify these necessary sign disjuncts. -/
theorem conflict477 (x : Fin 35 → ℝ)
    (h0 : 0 < form1684 x)
    (h1 : 0 < form978 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form629 x)
    (h5 : 0 < form627 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form465 x)
    (h9 : form1298 x ≤ 0)
    (h10 : 0 ≤ form1487 x)
    (h11 : form1540 x ≤ 0)
    (h12 : form1585 x ≤ 0)
    (h13 : form1685 x ≤ 0)
    : False := by
  unfold form1684 form978 form731 form729 form629 form627 form524 form522 form465 form1298 form1487 form1540 form1585 form1685 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 478 would falsify these necessary sign disjuncts. -/
theorem conflict478 (x : Fin 35 → ℝ)
    (h0 : 0 < form1684 x)
    (h1 : 0 < form976 x)
    (h2 : form868 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form627 x)
    (h7 : 0 < form524 x)
    (h8 : 0 < form522 x)
    (h9 : form1260 x ≤ 0)
    (h10 : 0 ≤ form1424 x)
    (h11 : form1540 x ≤ 0)
    (h12 : form1585 x ≤ 0)
    (h13 : form1685 x ≤ 0)
    : False := by
  unfold form1684 form976 form868 form731 form729 form717 form627 form524 form522 form1260 form1424 form1540 form1585 form1685 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 2 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 3 * h7 + 2 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 2 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 479 would falsify these necessary sign disjuncts. -/
theorem conflict479 (x : Fin 35 → ℝ)
    (h0 : 0 < form1684 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form629 x)
    (h6 : 0 < form627 x)
    (h7 : 0 < form524 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form465 x)
    (h10 : form116 x < 0)
    (h11 : form1540 x ≤ 0)
    (h12 : form1685 x ≤ 0)
    (h13 : 0 ≤ form1769 x)
    : False := by
  unfold form1684 form731 form729 form719 form717 form629 form627 form524 form522 form465 form116 form1540 form1685 form1769 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 3 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 480 would falsify these necessary sign disjuncts. -/
theorem conflict480 (x : Fin 35 → ℝ)
    (h0 : 0 < form1684 x)
    (h1 : 0 < form719 x)
    (h2 : 0 < form629 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form252 x)
    (h7 : 0 < form181 x)
    (h8 : 0 < form179 x)
    (h9 : form116 x < 0)
    (h10 : 0 < form57 x)
    (h11 : 0 ≤ form1250 x)
    (h12 : form1516 x ≤ 0)
    (h13 : form1685 x ≤ 0)
    : False := by
  unfold form1684 form719 form629 form524 form522 form515 form252 form181 form179 form116 form57 form1250 form1516 form1685 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 3 * h0 + 1 * h1 + 1 * h2 + 4 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 481 would falsify these necessary sign disjuncts. -/
theorem conflict481 (x : Fin 35 → ℝ)
    (h0 : form1501 x < 0)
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
    (h11 : form116 x < 0)
    (h12 : form80 x < 0)
    (h13 : form78 x < 0)
    : False := by
  unfold form1501 form731 form729 form719 form717 form524 form522 form519 form252 form181 form179 form116 form80 form78 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 482 would falsify these necessary sign disjuncts. -/
theorem conflict482 (x : Fin 35 → ℝ)
    (h0 : form1478 x < 0)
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
    (h13 : form78 x < 0)
    : False := by
  unfold form1478 form731 form729 form717 form627 form524 form522 form519 form515 form471 form465 form252 form181 form78 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 483 would falsify these necessary sign disjuncts. -/
theorem conflict483 (x : Fin 35 → ℝ)
    (h0 : form1453 x < 0)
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
    (h13 : form78 x < 0)
    : False := by
  unfold form1453 form731 form729 form717 form629 form627 form624 form620 form615 form522 form471 form252 form181 form78 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 484 would falsify these necessary sign disjuncts. -/
theorem conflict484 (x : Fin 35 → ℝ)
    (h0 : 0 < form1065 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form629 x)
    (h6 : 0 < form627 x)
    (h7 : 0 < form524 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form471 x)
    (h10 : 0 < form252 x)
    (h11 : 0 < form181 x)
    (h12 : form80 x < 0)
    (h13 : form1540 x ≤ 0)
    : False := by
  unfold form1065 form731 form729 form719 form717 form629 form627 form524 form522 form471 form252 form181 form80 form1540 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 485 would falsify these necessary sign disjuncts. -/
theorem conflict485 (x : Fin 35 → ℝ)
    (h0 : 0 < form734 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form629 x)
    (h4 : 0 < form627 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : form404 x < 0)
    (h8 : 0 ≤ form910 x)
    (h9 : 0 ≤ form1250 x)
    (h10 : 0 ≤ form1260 x)
    (h11 : 0 ≤ form1463 x)
    (h12 : form1540 x ≤ 0)
    (h13 : form1730 x ≤ 0)
    : False := by
  unfold form734 form731 form719 form629 form627 form524 form522 form404 form910 form1250 form1260 form1463 form1540 form1730 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 486 would falsify these necessary sign disjuncts. -/
theorem conflict486 (x : Fin 35 → ℝ)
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
    (h11 : form80 x < 0)
    (h12 : 0 ≤ form1065 x)
    (h13 : form1540 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form629 form627 form524 form522 form471 form252 form181 form80 form1065 form1540 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 487 would falsify these necessary sign disjuncts. -/
theorem conflict487 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form629 x)
    (h5 : 0 < form627 x)
    (h6 : 0 < form252 x)
    (h7 : 0 < form179 x)
    (h8 : 0 ≤ form1400 x)
    (h9 : form1686 x ≤ 0)
    (h10 : form1700 x ≤ 0)
    (h11 : 0 ≤ form1722 x)
    (h12 : 0 ≤ form1738 x)
    (h13 : form1756 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form629 form627 form252 form179 form1400 form1686 form1700 form1722 form1738 form1756 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 2 * h3 + 3 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 488 would falsify these necessary sign disjuncts. -/
theorem conflict488 (x : Fin 35 → ℝ)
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
    (h11 : form116 x < 0)
    (h12 : form78 x < 0)
    (h13 : form1390 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form627 form624 form522 form519 form471 form252 form181 form116 form78 form1390 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 489 would falsify these necessary sign disjuncts. -/
theorem conflict489 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form519 x)
    (h7 : 0 < form252 x)
    (h8 : 0 < form181 x)
    (h9 : 0 < form179 x)
    (h10 : form116 x < 0)
    (h11 : form80 x < 0)
    (h12 : form78 x < 0)
    (h13 : form1501 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form524 form522 form519 form252 form181 form179 form116 form80 form78 form1501 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 490 would falsify these necessary sign disjuncts. -/
theorem conflict490 (x : Fin 35 → ℝ)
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
    (h12 : form78 x < 0)
    (h13 : form1478 x ≤ 0)
    : False := by
  unfold form731 form729 form717 form627 form524 form522 form519 form515 form471 form465 form252 form181 form78 form1478 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 491 would falsify these necessary sign disjuncts. -/
theorem conflict491 (x : Fin 35 → ℝ)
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
    (h11 : form78 x < 0)
    (h12 : 0 ≤ form1400 x)
    (h13 : form1532 x ≤ 0)
    : False := by
  unfold form731 form729 form717 form524 form522 form519 form515 form465 form252 form181 form179 form78 form1400 form1532 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 3 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 492 would falsify these necessary sign disjuncts. -/
theorem conflict492 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form629 x)
    (h2 : 0 < form627 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form471 x)
    (h6 : 0 < form465 x)
    (h7 : form404 x < 0)
    (h8 : 0 < form181 x)
    (h9 : 0 ≤ form1250 x)
    (h10 : 0 ≤ form1260 x)
    (h11 : 0 ≤ form1463 x)
    (h12 : form1540 x ≤ 0)
    (h13 : form1585 x ≤ 0)
    : False := by
  unfold form719 form629 form627 form524 form522 form471 form465 form404 form181 form1250 form1260 form1463 form1540 form1585 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 3 * h1 + 2 * h2 + 2 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 2 * h11 + 2 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 493 would falsify these necessary sign disjuncts. -/
theorem conflict493 (x : Fin 35 → ℝ)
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
    (h11 : form80 x < 0)
    (h12 : 0 ≤ form1514 x)
    (h13 : form1532 x ≤ 0)
    : False := by
  unfold form719 form629 form524 form522 form519 form515 form471 form465 form252 form181 form179 form80 form1514 form1532 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 3 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 494 would falsify these necessary sign disjuncts. -/
theorem conflict494 (x : Fin 35 → ℝ)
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
    (h12 : form1369 x ≤ 0)
    (h13 : 0 ≤ form1761 x)
    : False := by
  unfold form629 form627 form624 form620 form615 form524 form522 form519 form515 form510 form471 form465 form1369 form1761 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 495 would falsify these necessary sign disjuncts. -/
theorem conflict495 (x : Fin 35 → ℝ)
    (h0 : 0 < form629 x)
    (h1 : 0 < form627 x)
    (h2 : 0 < form624 x)
    (h3 : 0 < form620 x)
    (h4 : 0 < form615 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form510 x)
    (h8 : 0 < form471 x)
    (h9 : 0 < form181 x)
    (h10 : 0 < form179 x)
    (h11 : form1036 x ≤ 0)
    (h12 : 0 ≤ form1538 x)
    (h13 : form1772 x ≤ 0)
    : False := by
  unfold form629 form627 form624 form620 form615 form524 form522 form510 form471 form181 form179 form1036 form1538 form1772 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 496 would falsify these necessary sign disjuncts. -/
theorem conflict496 (x : Fin 35 → ℝ)
    (h0 : form1730 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form629 x)
    (h6 : 0 < form627 x)
    (h7 : 0 < form524 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form471 x)
    (h10 : 0 < form179 x)
    (h11 : form1400 x ≤ 0)
    (h12 : 0 ≤ form1487 x)
    (h13 : form1540 x ≤ 0)
    (h14 : 0 ≤ form1714 x)
    : False := by
  unfold form1730 form731 form729 form719 form717 form629 form627 form524 form522 form471 form179 form1400 form1487 form1540 form1714 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 2 * h5 + 3 * h6 + 2 * h7 + 2 * h8 + 2 * h9 + 1 * h10 + 2 * h11 + 2 * h12 + 2 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 497 would falsify these necessary sign disjuncts. -/
theorem conflict497 (x : Fin 35 → ℝ)
    (h0 : 0 < form1700 x)
    (h1 : 0 < form1684 x)
    (h2 : 0 < form1321 x)
    (h3 : 0 < form620 x)
    (h4 : 0 < form615 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form510 x)
    (h9 : 0 < form465 x)
    (h10 : 0 < form252 x)
    (h11 : 0 < form181 x)
    (h12 : form1260 x ≤ 0)
    (h13 : form1284 x ≤ 0)
    (h14 : form1685 x ≤ 0)
    : False := by
  unfold form1700 form1684 form1321 form620 form615 form524 form522 form515 form510 form465 form252 form181 form1260 form1284 form1685 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 4 * h5 + 3 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 2 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 498 would falsify these necessary sign disjuncts. -/
theorem conflict498 (x : Fin 35 → ℝ)
    (h0 : 0 < form1700 x)
    (h1 : 0 < form978 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form627 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : form78 x < 0)
    (h9 : 0 ≤ form1260 x)
    (h10 : 0 ≤ form1487 x)
    (h11 : form1540 x ≤ 0)
    (h12 : form1585 x ≤ 0)
    (h13 : form1685 x ≤ 0)
    (h14 : 0 ≤ form1686 x)
    : False := by
  unfold form1700 form978 form731 form729 form719 form627 form524 form522 form78 form1260 form1487 form1540 form1585 form1685 form1686 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 499 would falsify these necessary sign disjuncts. -/
theorem conflict499 (x : Fin 35 → ℝ)
    (h0 : form1687 x < 0)
    (h1 : 0 < form1685 x)
    (h2 : 0 < form1005 x)
    (h3 : 0 < form629 x)
    (h4 : 0 < form627 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form471 x)
    (h7 : 0 < form252 x)
    (h8 : 0 < form181 x)
    (h9 : 0 < form179 x)
    (h10 : 0 ≤ form1250 x)
    (h11 : 0 ≤ form1260 x)
    (h12 : form1540 x ≤ 0)
    (h13 : 0 ≤ form1686 x)
    (h14 : form1740 x ≤ 0)
    : False := by
  unfold form1687 form1685 form1005 form629 form627 form522 form471 form252 form181 form179 form1250 form1260 form1540 form1686 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 2 * h3 + 2 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

#print axioms conflict499
end E827Upper.Hard34293612544
