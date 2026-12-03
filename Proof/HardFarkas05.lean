module

public import Proof.HardForms
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace E827Upper.Hard34327199744
set_option maxHeartbeats 0
set_option maxRecDepth 20000

/-- Falsifying clause 500 would falsify these necessary sign disjuncts. -/
theorem conflict500 (x : Fin 35 → ℝ)
    (h0 : 0 < form624 x)
    (h1 : 0 < form620 x)
    (h2 : 0 < form615 x)
    (h3 : 0 < form519 x)
    (h4 : 0 < form515 x)
    (h5 : 0 < form510 x)
    (h6 : 0 < form429 x)
    (h7 : 0 < form246 x)
    (h8 : 0 < form41 x)
    (h9 : form1364 x ≤ 0)
    (h10 : 0 ≤ form1504 x)
    : False := by
  unfold form624 form620 form615 form519 form515 form510 form429 form246 form41 form1364 form1504 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 501 would falsify these necessary sign disjuncts. -/
theorem conflict501 (x : Fin 35 → ℝ)
    (h0 : 0 < form624 x)
    (h1 : 0 < form524 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form519 x)
    (h4 : form464 x < 0)
    (h5 : 0 < form463 x)
    (h6 : 0 < form429 x)
    (h7 : form78 x < 0)
    (h8 : form62 x < 0)
    (h9 : 0 < form41 x)
    (h10 : form1143 x ≤ 0)
    : False := by
  unfold form624 form524 form522 form519 form464 form463 form429 form78 form62 form41 form1143 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 502 would falsify these necessary sign disjuncts. -/
theorem conflict502 (x : Fin 35 → ℝ)
    (h0 : 0 < form524 x)
    (h1 : 0 < form522 x)
    (h2 : 0 < form519 x)
    (h3 : 0 < form515 x)
    (h4 : form464 x < 0)
    (h5 : 0 < form463 x)
    (h6 : 0 < form429 x)
    (h7 : 0 < form179 x)
    (h8 : form62 x < 0)
    (h9 : form1036 x ≤ 0)
    (h10 : 0 ≤ form1068 x)
    : False := by
  unfold form524 form522 form519 form515 form464 form463 form429 form179 form62 form1036 form1068 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 3 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 503 would falsify these necessary sign disjuncts. -/
theorem conflict503 (x : Fin 35 → ℝ)
    (h0 : form1735 x < 0)
    (h1 : form1436 x < 0)
    (h2 : form877 x < 0)
    (h3 : 0 < form524 x)
    (h4 : form464 x < 0)
    (h5 : 0 < form429 x)
    (h6 : 0 < form246 x)
    (h7 : 0 < form179 x)
    (h8 : form62 x < 0)
    (h9 : 0 < form41 x)
    (h10 : 0 ≤ form1066 x)
    (h11 : 0 ≤ form1504 x)
    : False := by
  unfold form1735 form1436 form877 form524 form464 form429 form246 form179 form62 form41 form1066 form1504 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 504 would falsify these necessary sign disjuncts. -/
theorem conflict504 (x : Fin 35 → ℝ)
    (h0 : form1735 x < 0)
    (h1 : form1436 x < 0)
    (h2 : 0 < form524 x)
    (h3 : form464 x < 0)
    (h4 : 0 < form429 x)
    (h5 : 0 < form246 x)
    (h6 : 0 < form179 x)
    (h7 : form62 x < 0)
    (h8 : 0 < form41 x)
    (h9 : form877 x ≤ 0)
    (h10 : 0 ≤ form1066 x)
    (h11 : 0 ≤ form1504 x)
    : False := by
  unfold form1735 form1436 form524 form464 form429 form246 form179 form62 form41 form877 form1066 form1504 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 505 would falsify these necessary sign disjuncts. -/
theorem conflict505 (x : Fin 35 → ℝ)
    (h0 : form1734 x < 0)
    (h1 : form1024 x < 0)
    (h2 : 0 < form620 x)
    (h3 : 0 < form615 x)
    (h4 : 0 < form515 x)
    (h5 : 0 < form510 x)
    (h6 : 0 < form246 x)
    (h7 : form1340 x ≤ 0)
    (h8 : form1370 x ≤ 0)
    (h9 : 0 ≤ form1551 x)
    (h10 : 0 ≤ form1604 x)
    (h11 : form1733 x ≤ 0)
    : False := by
  unfold form1734 form1024 form620 form615 form515 form510 form246 form1340 form1370 form1551 form1604 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 506 would falsify these necessary sign disjuncts. -/
theorem conflict506 (x : Fin 35 → ℝ)
    (h0 : form1734 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form515 x)
    (h3 : 0 < form463 x)
    (h4 : 0 < form429 x)
    (h5 : 0 < form246 x)
    (h6 : form80 x < 0)
    (h7 : 0 < form57 x)
    (h8 : 0 < form41 x)
    (h9 : 0 < form20 x)
    (h10 : 0 ≤ form1044 x)
    (h11 : form1494 x ≤ 0)
    : False := by
  unfold form1734 form719 form515 form463 form429 form246 form80 form57 form41 form20 form1044 form1494 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 2 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 2 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 507 would falsify these necessary sign disjuncts. -/
theorem conflict507 (x : Fin 35 → ℝ)
    (h0 : form1733 x < 0)
    (h1 : form1201 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : form62 x < 0)
    (h9 : form1340 x ≤ 0)
    (h10 : 0 ≤ form1551 x)
    (h11 : form1578 x ≤ 0)
    : False := by
  unfold form1733 form1201 form731 form729 form719 form717 form524 form522 form62 form1340 form1551 form1578 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 508 would falsify these necessary sign disjuncts. -/
theorem conflict508 (x : Fin 35 → ℝ)
    (h0 : form1733 x < 0)
    (h1 : 0 < form524 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form515 x)
    (h4 : 0 < form463 x)
    (h5 : 0 < form246 x)
    (h6 : 0 < form179 x)
    (h7 : form1044 x ≤ 0)
    (h8 : 0 ≤ form1068 x)
    (h9 : form1364 x ≤ 0)
    (h10 : 0 ≤ form1480 x)
    (h11 : 0 ≤ form1732 x)
    : False := by
  unfold form1733 form524 form522 form515 form463 form246 form179 form1044 form1068 form1364 form1480 form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 3 * h0 + 5 * h1 + 4 * h2 + 2 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 3 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 509 would falsify these necessary sign disjuncts. -/
theorem conflict509 (x : Fin 35 → ℝ)
    (h0 : 0 < form1732 x)
    (h1 : form1340 x < 0)
    (h2 : form955 x < 0)
    (h3 : form808 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form246 x)
    (h8 : 0 ≤ form1356 x)
    (h9 : 0 ≤ form1504 x)
    (h10 : form1578 x ≤ 0)
    (h11 : form1733 x ≤ 0)
    : False := by
  unfold form1732 form1340 form955 form808 form731 form524 form515 form246 form1356 form1504 form1578 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 2 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 510 would falsify these necessary sign disjuncts. -/
theorem conflict510 (x : Fin 35 → ℝ)
    (h0 : 0 < form1732 x)
    (h1 : form1046 x < 0)
    (h2 : 0 < form902 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form510 x)
    (h7 : form78 x < 0)
    (h8 : form1231 x ≤ 0)
    (h9 : form1372 x ≤ 0)
    (h10 : 0 ≤ form1436 x)
    (h11 : 0 ≤ form1551 x)
    : False := by
  unfold form1732 form1046 form902 form524 form522 form515 form510 form78 form1231 form1372 form1436 form1551 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 2 * h5 + 2 * h6 + 2 * h7 + 1 * h8 + 2 * h9 + 3 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 511 would falsify these necessary sign disjuncts. -/
theorem conflict511 (x : Fin 35 → ℝ)
    (h0 : 0 < form1732 x)
    (h1 : form955 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form689 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form246 x)
    (h9 : form1401 x ≤ 0)
    (h10 : 0 ≤ form1480 x)
    (h11 : form1733 x ≤ 0)
    : False := by
  unfold form1732 form955 form731 form719 form689 form524 form522 form515 form246 form1401 form1480 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 512 would falsify these necessary sign disjuncts. -/
theorem conflict512 (x : Fin 35 → ℝ)
    (h0 : 0 < form1732 x)
    (h1 : form808 x < 0)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form515 x)
    (h5 : 0 < form463 x)
    (h6 : form62 x < 0)
    (h7 : 0 ≤ form1068 x)
    (h8 : form1108 x ≤ 0)
    (h9 : 0 ≤ form1306 x)
    (h10 : form1578 x ≤ 0)
    (h11 : form1733 x ≤ 0)
    : False := by
  unfold form1732 form808 form524 form522 form515 form463 form62 form1068 form1108 form1306 form1578 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 4 * h2 + 2 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 2 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 513 would falsify these necessary sign disjuncts. -/
theorem conflict513 (x : Fin 35 → ℝ)
    (h0 : 0 < form1732 x)
    (h1 : form808 x < 0)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form515 x)
    (h5 : 0 < form463 x)
    (h6 : form62 x < 0)
    (h7 : 0 ≤ form1068 x)
    (h8 : form1108 x ≤ 0)
    (h9 : 0 ≤ form1425 x)
    (h10 : form1649 x ≤ 0)
    (h11 : form1733 x ≤ 0)
    : False := by
  unfold form1732 form808 form524 form522 form515 form463 form62 form1068 form1108 form1425 form1649 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 4 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 2 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 514 would falsify these necessary sign disjuncts. -/
theorem conflict514 (x : Fin 35 → ℝ)
    (h0 : 0 < form1732 x)
    (h1 : form793 x < 0)
    (h2 : 0 < form522 x)
    (h3 : 0 < form515 x)
    (h4 : 0 < form463 x)
    (h5 : 0 < form129 x)
    (h6 : 0 ≤ form1068 x)
    (h7 : form1108 x ≤ 0)
    (h8 : form1252 x ≤ 0)
    (h9 : 0 ≤ form1306 x)
    (h10 : form1578 x ≤ 0)
    (h11 : form1733 x ≤ 0)
    : False := by
  unfold form1732 form793 form522 form515 form463 form129 form1068 form1108 form1252 form1306 form1578 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 6 * h1 + 2 * h2 + 1 * h3 + 5 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 2 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 515 would falsify these necessary sign disjuncts. -/
theorem conflict515 (x : Fin 35 → ℝ)
    (h0 : 0 < form1732 x)
    (h1 : 0 < form719 x)
    (h2 : 0 < form689 x)
    (h3 : 0 < form624 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form463 x)
    (h8 : 0 < form429 x)
    (h9 : 0 < form246 x)
    (h10 : form1494 x ≤ 0)
    (h11 : form1733 x ≤ 0)
    : False := by
  unfold form1732 form719 form689 form624 form524 form522 form515 form463 form429 form246 form1494 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 2 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 516 would falsify these necessary sign disjuncts. -/
theorem conflict516 (x : Fin 35 → ℝ)
    (h0 : 0 < form1577 x)
    (h1 : form824 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form429 x)
    (h6 : 0 < form179 x)
    (h7 : form78 x < 0)
    (h8 : form62 x < 0)
    (h9 : 0 < form41 x)
    (h10 : form1401 x ≤ 0)
    (h11 : 0 ≤ form1504 x)
    : False := by
  unfold form1577 form824 form731 form524 form522 form429 form179 form78 form62 form41 form1401 form1504 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 2 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 517 would falsify these necessary sign disjuncts. -/
theorem conflict517 (x : Fin 35 → ℝ)
    (h0 : form1550 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form689 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form519 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form463 x)
    (h8 : 0 < form429 x)
    (h9 : 0 < form246 x)
    (h10 : form62 x < 0)
    (h11 : 0 < form41 x)
    : False := by
  unfold form1550 form719 form689 form524 form522 form519 form515 form463 form429 form246 form62 form41 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 518 would falsify these necessary sign disjuncts. -/
theorem conflict518 (x : Fin 35 → ℝ)
    (h0 : form1477 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form689 x)
    (h3 : 0 < form624 x)
    (h4 : 0 < form620 x)
    (h5 : 0 < form615 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form519 x)
    (h8 : 0 < form429 x)
    (h9 : 0 < form246 x)
    (h10 : form115 x < 0)
    (h11 : form62 x < 0)
    : False := by
  unfold form1477 form719 form689 form624 form620 form615 form524 form519 form429 form246 form115 form62 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 519 would falsify these necessary sign disjuncts. -/
theorem conflict519 (x : Fin 35 → ℝ)
    (h0 : form1414 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form624 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form519 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form463 x)
    (h8 : 0 < form429 x)
    (h9 : 0 < form246 x)
    (h10 : 0 < form179 x)
    (h11 : form115 x < 0)
    : False := by
  unfold form1414 form719 form624 form524 form522 form519 form515 form463 form429 form246 form179 form115 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 520 would falsify these necessary sign disjuncts. -/
theorem conflict520 (x : Fin 35 → ℝ)
    (h0 : form1381 x < 0)
    (h1 : 0 < form624 x)
    (h2 : 0 < form620 x)
    (h3 : 0 < form615 x)
    (h4 : form464 x < 0)
    (h5 : 0 < form463 x)
    (h6 : 0 < form429 x)
    (h7 : 0 < form246 x)
    (h8 : 0 < form179 x)
    (h9 : 0 < form175 x)
    (h10 : form62 x < 0)
    (h11 : 0 < form41 x)
    : False := by
  unfold form1381 form624 form620 form615 form464 form463 form429 form246 form179 form175 form62 form41 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 521 would falsify these necessary sign disjuncts. -/
theorem conflict521 (x : Fin 35 → ℝ)
    (h0 : 0 < form1356 x)
    (h1 : 0 < form522 x)
    (h2 : 0 < form519 x)
    (h3 : 0 < form515 x)
    (h4 : 0 < form246 x)
    (h5 : 0 < form179 x)
    (h6 : form115 x < 0)
    (h7 : form78 x < 0)
    (h8 : 0 < form69 x)
    (h9 : 0 < form57 x)
    (h10 : form1332 x ≤ 0)
    (h11 : 0 ≤ form1480 x)
    : False := by
  unfold form1356 form522 form519 form515 form246 form179 form115 form78 form69 form57 form1332 form1480 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 522 would falsify these necessary sign disjuncts. -/
theorem conflict522 (x : Fin 35 → ℝ)
    (h0 : 0 < form1353 x)
    (h1 : form1225 x < 0)
    (h2 : form955 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form463 x)
    (h6 : 0 < form429 x)
    (h7 : form62 x < 0)
    (h8 : form1028 x ≤ 0)
    (h9 : form1207 x ≤ 0)
    (h10 : form1425 x ≤ 0)
    (h11 : 0 ≤ form1596 x)
    : False := by
  unfold form1353 form1225 form955 form731 form719 form463 form429 form62 form1028 form1207 form1425 form1596 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 523 would falsify these necessary sign disjuncts. -/
theorem conflict523 (x : Fin 35 → ℝ)
    (h0 : form1330 x < 0)
    (h1 : 0 < form624 x)
    (h2 : form464 x < 0)
    (h3 : 0 < form463 x)
    (h4 : 0 < form429 x)
    (h5 : 0 < form246 x)
    (h6 : form132 x < 0)
    (h7 : form62 x < 0)
    (h8 : 0 < form41 x)
    (h9 : 0 ≤ form1044 x)
    (h10 : 0 ≤ form1207 x)
    (h11 : form1588 x ≤ 0)
    : False := by
  unfold form1330 form624 form464 form463 form429 form246 form132 form62 form41 form1044 form1207 form1588 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 2 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 524 would falsify these necessary sign disjuncts. -/
theorem conflict524 (x : Fin 35 → ℝ)
    (h0 : 0 < form1240 x)
    (h1 : form1201 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form429 x)
    (h6 : 0 < form179 x)
    (h7 : 0 < form129 x)
    (h8 : form62 x < 0)
    (h9 : 0 < form41 x)
    (h10 : 0 ≤ form1401 x)
    (h11 : form1444 x ≤ 0)
    : False := by
  unfold form1240 form1201 form731 form719 form524 form429 form179 form129 form62 form41 form1401 form1444 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 525 would falsify these necessary sign disjuncts. -/
theorem conflict525 (x : Fin 35 → ℝ)
    (h0 : form1225 x < 0)
    (h1 : form955 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form429 x)
    (h5 : 0 < form246 x)
    (h6 : 0 ≤ form905 x)
    (h7 : 0 ≤ form1044 x)
    (h8 : form1191 x ≤ 0)
    (h9 : form1356 x ≤ 0)
    (h10 : 0 ≤ form1378 x)
    (h11 : form1578 x ≤ 0)
    : False := by
  unfold form1225 form955 form731 form719 form429 form246 form905 form1044 form1191 form1356 form1378 form1578 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 3 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 526 would falsify these necessary sign disjuncts. -/
theorem conflict526 (x : Fin 35 → ℝ)
    (h0 : form1225 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form524 x)
    (h4 : form196 x < 0)
    (h5 : form62 x < 0)
    (h6 : 0 < form41 x)
    (h7 : 0 ≤ form1340 x)
    (h8 : 0 ≤ form1425 x)
    (h9 : form1578 x ≤ 0)
    (h10 : form1604 x ≤ 0)
    (h11 : 0 ≤ form1812 x)
    : False := by
  unfold form1225 form731 form719 form524 form196 form62 form41 form1340 form1425 form1578 form1604 form1812 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 527 would falsify these necessary sign disjuncts. -/
theorem conflict527 (x : Fin 35 → ℝ)
    (h0 : form1221 x < 0)
    (h1 : 0 < form624 x)
    (h2 : 0 < form620 x)
    (h3 : 0 < form615 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form519 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form510 x)
    (h8 : 0 < form504 x)
    (h9 : 0 < form463 x)
    (h10 : 0 < form429 x)
    (h11 : form62 x < 0)
    : False := by
  unfold form1221 form624 form620 form615 form522 form519 form515 form510 form504 form463 form429 form62 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 528 would falsify these necessary sign disjuncts. -/
theorem conflict528 (x : Fin 35 → ℝ)
    (h0 : form1201 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form179 x)
    (h6 : form62 x < 0)
    (h7 : 0 < form41 x)
    (h8 : 0 ≤ form1401 x)
    (h9 : form1578 x ≤ 0)
    (h10 : form1596 x ≤ 0)
    (h11 : 0 ≤ form1618 x)
    : False := by
  unfold form1201 form731 form719 form524 form522 form179 form62 form41 form1401 form1578 form1596 form1618 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 2 * h8 + 2 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 529 would falsify these necessary sign disjuncts. -/
theorem conflict529 (x : Fin 35 → ℝ)
    (h0 : form1201 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form246 x)
    (h5 : 0 < form179 x)
    (h6 : 0 < form175 x)
    (h7 : form62 x < 0)
    (h8 : 0 ≤ form1052 x)
    (h9 : form1356 x ≤ 0)
    (h10 : 0 ≤ form1401 x)
    (h11 : form1578 x ≤ 0)
    : False := by
  unfold form1201 form731 form719 form524 form246 form179 form175 form62 form1052 form1356 form1401 form1578 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 530 would falsify these necessary sign disjuncts. -/
theorem conflict530 (x : Fin 35 → ℝ)
    (h0 : form1201 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form524 x)
    (h4 : form62 x < 0)
    (h5 : 0 ≤ form1044 x)
    (h6 : 0 ≤ form1068 x)
    (h7 : form1108 x ≤ 0)
    (h8 : 0 ≤ form1401 x)
    (h9 : 0 ≤ form1486 x)
    (h10 : form1578 x ≤ 0)
    (h11 : form1596 x ≤ 0)
    : False := by
  unfold form1201 form731 form719 form524 form62 form1044 form1068 form1108 form1401 form1486 form1578 form1596 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 531 would falsify these necessary sign disjuncts. -/
theorem conflict531 (x : Fin 35 → ℝ)
    (h0 : form1201 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form429 x)
    (h5 : 0 < form179 x)
    (h6 : form78 x < 0)
    (h7 : form62 x < 0)
    (h8 : 0 < form41 x)
    (h9 : form833 x ≤ 0)
    (h10 : 0 ≤ form976 x)
    (h11 : 0 ≤ form1504 x)
    : False := by
  unfold form1201 form731 form524 form522 form429 form179 form78 form62 form41 form833 form976 form1504 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 532 would falsify these necessary sign disjuncts. -/
theorem conflict532 (x : Fin 35 → ℝ)
    (h0 : form1167 x < 0)
    (h1 : 0 < form689 x)
    (h2 : 0 < form624 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form519 x)
    (h6 : form464 x < 0)
    (h7 : 0 < form463 x)
    (h8 : 0 < form429 x)
    (h9 : form78 x < 0)
    (h10 : form62 x < 0)
    (h11 : 0 < form41 x)
    : False := by
  unfold form1167 form689 form624 form524 form522 form519 form464 form463 form429 form78 form62 form41 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 2 * h8 + 1 * h9 + 2 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 533 would falsify these necessary sign disjuncts. -/
theorem conflict533 (x : Fin 35 → ℝ)
    (h0 : form1109 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form515 x)
    (h3 : 0 < form510 x)
    (h4 : 0 < form504 x)
    (h5 : 0 < form429 x)
    (h6 : form62 x < 0)
    (h7 : 0 ≤ form1068 x)
    (h8 : 0 ≤ form1340 x)
    (h9 : form1480 x ≤ 0)
    (h10 : 0 ≤ form1551 x)
    (h11 : form1604 x ≤ 0)
    : False := by
  unfold form1109 form719 form515 form510 form504 form429 form62 form1068 form1340 form1480 form1551 form1604 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 534 would falsify these necessary sign disjuncts. -/
theorem conflict534 (x : Fin 35 → ℝ)
    (h0 : form1109 x < 0)
    (h1 : 0 < form522 x)
    (h2 : 0 < form505 x)
    (h3 : 0 < form463 x)
    (h4 : form404 x < 0)
    (h5 : form132 x < 0)
    (h6 : form62 x < 0)
    (h7 : 0 ≤ form1028 x)
    (h8 : 0 ≤ form1084 x)
    (h9 : 0 ≤ form1207 x)
    (h10 : form1356 x ≤ 0)
    (h11 : 0 ≤ form1733 x)
    : False := by
  unfold form1109 form522 form505 form463 form404 form132 form62 form1028 form1084 form1207 form1356 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 535 would falsify these necessary sign disjuncts. -/
theorem conflict535 (x : Fin 35 → ℝ)
    (h0 : form1080 x < 0)
    (h1 : 0 < form624 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form519 x)
    (h5 : form464 x < 0)
    (h6 : 0 < form463 x)
    (h7 : 0 < form429 x)
    (h8 : form115 x < 0)
    (h9 : form78 x < 0)
    (h10 : form62 x < 0)
    (h11 : 0 < form41 x)
    : False := by
  unfold form1080 form624 form524 form522 form519 form464 form463 form429 form115 form78 form62 form41 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 536 would falsify these necessary sign disjuncts. -/
theorem conflict536 (x : Fin 35 → ℝ)
    (h0 : 0 < form1066 x)
    (h1 : form793 x < 0)
    (h2 : 0 < form719 x)
    (h3 : 0 < form515 x)
    (h4 : 0 < form510 x)
    (h5 : 0 < form246 x)
    (h6 : 0 ≤ form808 x)
    (h7 : 0 ≤ form902 x)
    (h8 : form1065 x ≤ 0)
    (h9 : form1068 x ≤ 0)
    (h10 : form1486 x ≤ 0)
    (h11 : form1733 x ≤ 0)
    : False := by
  unfold form1066 form793 form719 form515 form510 form246 form808 form902 form1065 form1068 form1486 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 537 would falsify these necessary sign disjuncts. -/
theorem conflict537 (x : Fin 35 → ℝ)
    (h0 : 0 < form1066 x)
    (h1 : 0 < form719 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form515 x)
    (h4 : 0 < form429 x)
    (h5 : 0 < form246 x)
    (h6 : 0 < form58 x)
    (h7 : 0 ≤ form1028 x)
    (h8 : form1065 x ≤ 0)
    (h9 : form1348 x ≤ 0)
    (h10 : 0 ≤ form1704 x)
    (h11 : form1733 x ≤ 0)
    : False := by
  unfold form1066 form719 form524 form515 form429 form246 form58 form1028 form1065 form1348 form1704 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 538 would falsify these necessary sign disjuncts. -/
theorem conflict538 (x : Fin 35 → ℝ)
    (h0 : form1037 x < 0)
    (h1 : 0 < form1028 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form519 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form504 x)
    (h8 : 0 < form246 x)
    (h9 : form115 x < 0)
    (h10 : form1029 x ≤ 0)
    (h11 : 0 ≤ form1066 x)
    : False := by
  unfold form1037 form1028 form719 form524 form522 form519 form515 form504 form246 form115 form1029 form1066 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 539 would falsify these necessary sign disjuncts. -/
theorem conflict539 (x : Fin 35 → ℝ)
    (h0 : form955 x < 0)
    (h1 : form808 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form429 x)
    (h7 : 0 < form246 x)
    (h8 : 0 ≤ form1378 x)
    (h9 : form1578 x ≤ 0)
    (h10 : 0 ≤ form1704 x)
    (h11 : form1733 x ≤ 0)
    : False := by
  unfold form955 form808 form731 form719 form524 form515 form429 form246 form1378 form1578 form1704 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 540 would falsify these necessary sign disjuncts. -/
theorem conflict540 (x : Fin 35 → ℝ)
    (h0 : form867 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : form62 x < 0)
    (h6 : 0 ≤ form978 x)
    (h7 : 0 ≤ form1551 x)
    (h8 : form1578 x ≤ 0)
    (h9 : form1604 x ≤ 0)
    (h10 : form1733 x ≤ 0)
    (h11 : 0 ≤ form1780 x)
    : False := by
  unfold form867 form731 form729 form524 form522 form62 form978 form1551 form1578 form1604 form1733 form1780 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 541 would falsify these necessary sign disjuncts. -/
theorem conflict541 (x : Fin 35 → ℝ)
    (h0 : form824 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : form464 x < 0)
    (h5 : 0 < form429 x)
    (h6 : 0 < form246 x)
    (h7 : 0 < form179 x)
    (h8 : 0 ≤ form1057 x)
    (h9 : 0 ≤ form1066 x)
    (h10 : form1356 x ≤ 0)
    (h11 : 0 ≤ form1504 x)
    : False := by
  unfold form824 form719 form524 form522 form464 form429 form246 form179 form1057 form1066 form1356 form1504 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 542 would falsify these necessary sign disjuncts. -/
theorem conflict542 (x : Fin 35 → ℝ)
    (h0 : form793 x < 0)
    (h1 : 0 < form620 x)
    (h2 : 0 < form615 x)
    (h3 : 0 < form515 x)
    (h4 : 0 < form510 x)
    (h5 : 0 < form463 x)
    (h6 : 0 < form246 x)
    (h7 : 0 ≤ form1191 x)
    (h8 : form1252 x ≤ 0)
    (h9 : 0 ≤ form1551 x)
    (h10 : form1578 x ≤ 0)
    (h11 : form1733 x ≤ 0)
    : False := by
  unfold form793 form620 form615 form515 form510 form463 form246 form1191 form1252 form1551 form1578 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 543 would falsify these necessary sign disjuncts. -/
theorem conflict543 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form689 x)
    (h2 : 0 < form624 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form519 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form463 x)
    (h8 : 0 < form429 x)
    (h9 : 0 < form246 x)
    (h10 : form1494 x ≤ 0)
    (h11 : form1733 x ≤ 0)
    : False := by
  unfold form719 form689 form624 form524 form522 form519 form515 form463 form429 form246 form1494 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 544 would falsify these necessary sign disjuncts. -/
theorem conflict544 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form689 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form519 x)
    (h5 : 0 < form515 x)
    (h6 : form464 x < 0)
    (h7 : 0 < form463 x)
    (h8 : 0 < form246 x)
    (h9 : form132 x < 0)
    (h10 : form62 x < 0)
    (h11 : 0 ≤ form1801 x)
    : False := by
  unfold form719 form689 form524 form522 form519 form515 form464 form463 form246 form132 form62 form1801 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 545 would falsify these necessary sign disjuncts. -/
theorem conflict545 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form689 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form519 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form463 x)
    (h7 : 0 < form429 x)
    (h8 : 0 < form246 x)
    (h9 : form62 x < 0)
    (h10 : 0 < form41 x)
    (h11 : form1550 x ≤ 0)
    : False := by
  unfold form719 form689 form524 form522 form519 form515 form463 form429 form246 form62 form41 form1550 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 546 would falsify these necessary sign disjuncts. -/
theorem conflict546 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form689 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form519 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form463 x)
    (h7 : 0 < form246 x)
    (h8 : form132 x < 0)
    (h9 : form115 x < 0)
    (h10 : form62 x < 0)
    (h11 : form1121 x ≤ 0)
    : False := by
  unfold form719 form689 form524 form522 form519 form515 form463 form246 form132 form115 form62 form1121 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 547 would falsify these necessary sign disjuncts. -/
theorem conflict547 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form689 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form519 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form429 x)
    (h7 : 0 < form246 x)
    (h8 : form132 x < 0)
    (h9 : form62 x < 0)
    (h10 : 0 < form41 x)
    (h11 : form1161 x ≤ 0)
    : False := by
  unfold form719 form689 form524 form522 form519 form515 form429 form246 form132 form62 form41 form1161 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 548 would falsify these necessary sign disjuncts. -/
theorem conflict548 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form624 x)
    (h2 : 0 < form620 x)
    (h3 : 0 < form615 x)
    (h4 : 0 < form519 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form510 x)
    (h7 : 0 < form429 x)
    (h8 : 0 < form246 x)
    (h9 : form115 x < 0)
    (h10 : 0 < form41 x)
    (h11 : form1468 x ≤ 0)
    : False := by
  unfold form719 form624 form620 form615 form519 form515 form510 form429 form246 form115 form41 form1468 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 549 would falsify these necessary sign disjuncts. -/
theorem conflict549 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form624 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form519 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form463 x)
    (h7 : 0 < form429 x)
    (h8 : 0 < form246 x)
    (h9 : 0 < form179 x)
    (h10 : form115 x < 0)
    (h11 : form1414 x ≤ 0)
    : False := by
  unfold form719 form624 form524 form522 form519 form515 form463 form429 form246 form179 form115 form1414 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 550 would falsify these necessary sign disjuncts. -/
theorem conflict550 (x : Fin 35 → ℝ)
    (h0 : 0 < form689 x)
    (h1 : 0 < form624 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form519 x)
    (h5 : form464 x < 0)
    (h6 : 0 < form463 x)
    (h7 : 0 < form429 x)
    (h8 : form78 x < 0)
    (h9 : form62 x < 0)
    (h10 : 0 < form41 x)
    (h11 : form1167 x ≤ 0)
    : False := by
  unfold form689 form624 form524 form522 form519 form464 form463 form429 form78 form62 form41 form1167 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 2 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 551 would falsify these necessary sign disjuncts. -/
theorem conflict551 (x : Fin 35 → ℝ)
    (h0 : 0 < form689 x)
    (h1 : 0 < form524 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form515 x)
    (h4 : 0 < form429 x)
    (h5 : form404 x < 0)
    (h6 : 0 < form246 x)
    (h7 : form132 x < 0)
    (h8 : form62 x < 0)
    (h9 : 0 ≤ form1457 x)
    (h10 : 0 ≤ form1704 x)
    (h11 : form1733 x ≤ 0)
    : False := by
  unfold form689 form524 form522 form515 form429 form404 form246 form132 form62 form1457 form1704 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 552 would falsify these necessary sign disjuncts. -/
theorem conflict552 (x : Fin 35 → ℝ)
    (h0 : 0 < form624 x)
    (h1 : 0 < form620 x)
    (h2 : 0 < form615 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form519 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form510 x)
    (h7 : 0 < form463 x)
    (h8 : 0 < form429 x)
    (h9 : 0 < form246 x)
    (h10 : 0 < form41 x)
    (h11 : form1540 x ≤ 0)
    : False := by
  unfold form624 form620 form615 form522 form519 form515 form510 form463 form429 form246 form41 form1540 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 553 would falsify these necessary sign disjuncts. -/
theorem conflict553 (x : Fin 35 → ℝ)
    (h0 : 0 < form624 x)
    (h1 : 0 < form620 x)
    (h2 : 0 < form615 x)
    (h3 : 0 < form519 x)
    (h4 : 0 < form515 x)
    (h5 : 0 < form510 x)
    (h6 : 0 < form429 x)
    (h7 : 0 < form246 x)
    (h8 : 0 < form41 x)
    (h9 : 0 ≤ form1346 x)
    (h10 : form1364 x ≤ 0)
    (h11 : 0 ≤ form1401 x)
    : False := by
  unfold form624 form620 form615 form519 form515 form510 form429 form246 form41 form1346 form1364 form1401 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 554 would falsify these necessary sign disjuncts. -/
theorem conflict554 (x : Fin 35 → ℝ)
    (h0 : 0 < form624 x)
    (h1 : 0 < form524 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form519 x)
    (h4 : form464 x < 0)
    (h5 : 0 < form463 x)
    (h6 : 0 < form429 x)
    (h7 : form115 x < 0)
    (h8 : form78 x < 0)
    (h9 : form62 x < 0)
    (h10 : 0 < form41 x)
    (h11 : form1080 x ≤ 0)
    : False := by
  unfold form624 form524 form522 form519 form464 form463 form429 form115 form78 form62 form41 form1080 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 555 would falsify these necessary sign disjuncts. -/
theorem conflict555 (x : Fin 35 → ℝ)
    (h0 : form1780 x < 0)
    (h1 : form1733 x < 0)
    (h2 : 0 < form1732 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form429 x)
    (h8 : form62 x < 0)
    (h9 : 0 ≤ form1068 x)
    (h10 : form1108 x ≤ 0)
    (h11 : form1480 x ≤ 0)
    (h12 : 0 ≤ form1551 x)
    : False := by
  unfold form1780 form1733 form1732 form719 form524 form522 form515 form429 form62 form1068 form1108 form1480 form1551 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 556 would falsify these necessary sign disjuncts. -/
theorem conflict556 (x : Fin 35 → ℝ)
    (h0 : 0 < form1772 x)
    (h1 : 0 < form624 x)
    (h2 : 0 < form620 x)
    (h3 : 0 < form615 x)
    (h4 : 0 < form515 x)
    (h5 : 0 < form510 x)
    (h6 : 0 < form429 x)
    (h7 : 0 < form246 x)
    (h8 : 0 ≤ form1065 x)
    (h9 : form1068 x ≤ 0)
    (h10 : form1486 x ≤ 0)
    (h11 : form1578 x ≤ 0)
    (h12 : form1733 x ≤ 0)
    : False := by
  unfold form1772 form624 form620 form615 form515 form510 form429 form246 form1065 form1068 form1486 form1578 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 557 would falsify these necessary sign disjuncts. -/
theorem conflict557 (x : Fin 35 → ℝ)
    (h0 : form1734 x < 0)
    (h1 : 0 < form1577 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form429 x)
    (h6 : 0 < form179 x)
    (h7 : 0 < form175 x)
    (h8 : 0 < form129 x)
    (h9 : form62 x < 0)
    (h10 : 0 < form41 x)
    (h11 : 0 ≤ form1378 x)
    (h12 : form1428 x ≤ 0)
    : False := by
  unfold form1734 form1577 form731 form719 form524 form429 form179 form175 form129 form62 form41 form1378 form1428 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 3 * h9 + 2 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 558 would falsify these necessary sign disjuncts. -/
theorem conflict558 (x : Fin 35 → ℝ)
    (h0 : form1734 x < 0)
    (h1 : form1330 x < 0)
    (h2 : form464 x < 0)
    (h3 : 0 < form463 x)
    (h4 : 0 < form429 x)
    (h5 : 0 < form246 x)
    (h6 : form132 x < 0)
    (h7 : form62 x < 0)
    (h8 : 0 < form41 x)
    (h9 : 0 ≤ form1044 x)
    (h10 : 0 ≤ form1207 x)
    (h11 : form1588 x ≤ 0)
    (h12 : 0 ≤ form1733 x)
    : False := by
  unfold form1734 form1330 form464 form463 form429 form246 form132 form62 form41 form1044 form1207 form1588 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 2 * h6 + 3 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 559 would falsify these necessary sign disjuncts. -/
theorem conflict559 (x : Fin 35 → ℝ)
    (h0 : form1734 x < 0)
    (h1 : 0 < form1066 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form429 x)
    (h6 : 0 < form246 x)
    (h7 : form115 x < 0)
    (h8 : 0 ≤ form981 x)
    (h9 : 0 ≤ form1065 x)
    (h10 : form1330 x ≤ 0)
    (h11 : form1356 x ≤ 0)
    (h12 : 0 ≤ form1704 x)
    : False := by
  unfold form1734 form1066 form731 form729 form719 form429 form246 form115 form981 form1065 form1330 form1356 form1704 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 560 would falsify these necessary sign disjuncts. -/
theorem conflict560 (x : Fin 35 → ℝ)
    (h0 : form1733 x < 0)
    (h1 : form1201 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : form62 x < 0)
    (h7 : form1191 x ≤ 0)
    (h8 : form1340 x ≤ 0)
    (h9 : 0 ≤ form1378 x)
    (h10 : 0 ≤ form1401 x)
    (h11 : form1578 x ≤ 0)
    (h12 : 0 ≤ form1796 x)
    : False := by
  unfold form1733 form1201 form731 form719 form524 form522 form62 form1191 form1340 form1378 form1401 form1578 form1796 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 561 would falsify these necessary sign disjuncts. -/
theorem conflict561 (x : Fin 35 → ℝ)
    (h0 : 0 < form1732 x)
    (h1 : 0 < form1452 x)
    (h2 : form955 x < 0)
    (h3 : form808 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form246 x)
    (h9 : form1356 x ≤ 0)
    (h10 : 0 ≤ form1504 x)
    (h11 : form1578 x ≤ 0)
    (h12 : form1733 x ≤ 0)
    : False := by
  unfold form1732 form1452 form955 form808 form731 form719 form524 form515 form246 form1356 form1504 form1578 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 562 would falsify these necessary sign disjuncts. -/
theorem conflict562 (x : Fin 35 → ℝ)
    (h0 : 0 < form1732 x)
    (h1 : form955 x < 0)
    (h2 : form808 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form463 x)
    (h9 : 0 < form246 x)
    (h10 : 0 ≤ form1527 x)
    (h11 : form1578 x ≤ 0)
    (h12 : form1733 x ≤ 0)
    : False := by
  unfold form1732 form955 form808 form731 form719 form524 form522 form515 form463 form246 form1527 form1578 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 2 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 563 would falsify these necessary sign disjuncts. -/
theorem conflict563 (x : Fin 35 → ℝ)
    (h0 : 0 < form1732 x)
    (h1 : form955 x < 0)
    (h2 : form808 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form246 x)
    (h8 : form1356 x ≤ 0)
    (h9 : 0 ≤ form1452 x)
    (h10 : 0 ≤ form1504 x)
    (h11 : form1578 x ≤ 0)
    (h12 : form1733 x ≤ 0)
    : False := by
  unfold form1732 form955 form808 form731 form719 form524 form515 form246 form1356 form1452 form1504 form1578 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 564 would falsify these necessary sign disjuncts. -/
theorem conflict564 (x : Fin 35 → ℝ)
    (h0 : 0 < form1732 x)
    (h1 : 0 < form524 x)
    (h2 : 0 < form522 x)
    (h3 : form464 x < 0)
    (h4 : 0 < form463 x)
    (h5 : 0 < form429 x)
    (h6 : form404 x < 0)
    (h7 : form132 x < 0)
    (h8 : form62 x < 0)
    (h9 : 0 ≤ form1044 x)
    (h10 : form1108 x ≤ 0)
    (h11 : form1356 x ≤ 0)
    (h12 : 0 ≤ form1449 x)
    : False := by
  unfold form1732 form524 form522 form464 form463 form429 form404 form132 form62 form1044 form1108 form1356 form1449 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 565 would falsify these necessary sign disjuncts. -/
theorem conflict565 (x : Fin 35 → ℝ)
    (h0 : form1685 x < 0)
    (h1 : 0 < form1577 x)
    (h2 : form955 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form246 x)
    (h6 : form62 x < 0)
    (h7 : 0 < form39 x)
    (h8 : 0 < form20 x)
    (h9 : 0 ≤ form1207 x)
    (h10 : form1340 x ≤ 0)
    (h11 : form1401 x ≤ 0)
    (h12 : form1578 x ≤ 0)
    : False := by
  unfold form1685 form1577 form955 form731 form719 form246 form62 form39 form20 form1207 form1340 form1401 form1578 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 3 * h1 + 1 * h2 + 4 * h3 + 2 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 3 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 566 would falsify these necessary sign disjuncts. -/
theorem conflict566 (x : Fin 35 → ℝ)
    (h0 : 0 < form1577 x)
    (h1 : form1378 x < 0)
    (h2 : form1201 x < 0)
    (h3 : form956 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form519 x)
    (h8 : 0 < form246 x)
    (h9 : form62 x < 0)
    (h10 : 0 ≤ form808 x)
    (h11 : 0 ≤ form1527 x)
    (h12 : form1578 x ≤ 0)
    : False := by
  unfold form1577 form1378 form1201 form956 form731 form719 form522 form519 form246 form62 form808 form1527 form1578 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 4 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 2 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 567 would falsify these necessary sign disjuncts. -/
theorem conflict567 (x : Fin 35 → ℝ)
    (h0 : 0 < form1577 x)
    (h1 : form955 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : form62 x < 0)
    (h7 : 0 < form41 x)
    (h8 : form1378 x ≤ 0)
    (h9 : form1401 x ≤ 0)
    (h10 : form1578 x ≤ 0)
    (h11 : 0 ≤ form1618 x)
    (h12 : 0 ≤ form1732 x)
    : False := by
  unfold form1577 form955 form731 form719 form524 form522 form62 form41 form1378 form1401 form1578 form1618 form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 3 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 568 would falsify these necessary sign disjuncts. -/
theorem conflict568 (x : Fin 35 → ℝ)
    (h0 : 0 < form1577 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form246 x)
    (h7 : 0 < form179 x)
    (h8 : form62 x < 0)
    (h9 : form1044 x ≤ 0)
    (h10 : 0 ≤ form1092 x)
    (h11 : form1578 x ≤ 0)
    (h12 : form1733 x ≤ 0)
    : False := by
  unfold form1577 form731 form719 form524 form522 form515 form246 form179 form62 form1044 form1092 form1578 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 569 would falsify these necessary sign disjuncts. -/
theorem conflict569 (x : Fin 35 → ℝ)
    (h0 : 0 < form1577 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form246 x)
    (h7 : 0 < form179 x)
    (h8 : form62 x < 0)
    (h9 : form1044 x ≤ 0)
    (h10 : 0 ≤ form1124 x)
    (h11 : form1578 x ≤ 0)
    (h12 : form1733 x ≤ 0)
    : False := by
  unfold form1577 form731 form719 form524 form522 form515 form246 form179 form62 form1044 form1124 form1578 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 570 would falsify these necessary sign disjuncts. -/
theorem conflict570 (x : Fin 35 → ℝ)
    (h0 : 0 < form1577 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form515 x)
    (h6 : form62 x < 0)
    (h7 : 0 < form41 x)
    (h8 : 0 ≤ form1378 x)
    (h9 : form1578 x ≤ 0)
    (h10 : form1596 x ≤ 0)
    (h11 : form1733 x ≤ 0)
    (h12 : 0 ≤ form1804 x)
    : False := by
  unfold form1577 form731 form719 form524 form522 form515 form62 form41 form1378 form1578 form1596 form1733 form1804 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 3 * h0 + 3 * h1 + 2 * h2 + 3 * h3 + 1 * h4 + 1 * h5 + 3 * h6 + 1 * h7 + 1 * h8 + 3 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 571 would falsify these necessary sign disjuncts. -/
theorem conflict571 (x : Fin 35 → ℝ)
    (h0 : 0 < form1577 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form429 x)
    (h6 : 0 < form179 x)
    (h7 : 0 < form129 x)
    (h8 : form62 x < 0)
    (h9 : 0 < form41 x)
    (h10 : form1401 x ≤ 0)
    (h11 : form1508 x ≤ 0)
    (h12 : form1578 x ≤ 0)
    : False := by
  unfold form1577 form731 form719 form524 form522 form429 form179 form129 form62 form41 form1401 form1508 form1578 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 3 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 572 would falsify these necessary sign disjuncts. -/
theorem conflict572 (x : Fin 35 → ℝ)
    (h0 : form1402 x < 0)
    (h1 : 0 < form734 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form719 x)
    (h4 : form464 x < 0)
    (h5 : 0 < form429 x)
    (h6 : 0 < form246 x)
    (h7 : form132 x < 0)
    (h8 : form62 x < 0)
    (h9 : 0 ≤ form1044 x)
    (h10 : 0 ≤ form1207 x)
    (h11 : form1356 x ≤ 0)
    (h12 : 0 ≤ form1733 x)
    : False := by
  unfold form1402 form734 form731 form719 form464 form429 form246 form132 form62 form1044 form1207 form1356 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 573 would falsify these necessary sign disjuncts. -/
theorem conflict573 (x : Fin 35 → ℝ)
    (h0 : form1401 x < 0)
    (h1 : 0 < form719 x)
    (h2 : form464 x < 0)
    (h3 : 0 < form429 x)
    (h4 : 0 < form246 x)
    (h5 : form132 x < 0)
    (h6 : form80 x < 0)
    (h7 : form62 x < 0)
    (h8 : 0 < form41 x)
    (h9 : 0 ≤ form1044 x)
    (h10 : 0 ≤ form1207 x)
    (h11 : form1356 x ≤ 0)
    (h12 : 0 ≤ form1733 x)
    : False := by
  unfold form1401 form719 form464 form429 form246 form132 form80 form62 form41 form1044 form1207 form1356 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 574 would falsify these necessary sign disjuncts. -/
theorem conflict574 (x : Fin 35 → ℝ)
    (h0 : 0 < form1240 x)
    (h1 : form1201 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form429 x)
    (h6 : 0 < form179 x)
    (h7 : 0 < form129 x)
    (h8 : form62 x < 0)
    (h9 : 0 < form41 x)
    (h10 : 0 ≤ form1401 x)
    (h11 : form1532 x ≤ 0)
    (h12 : form1578 x ≤ 0)
    : False := by
  unfold form1240 form1201 form731 form719 form524 form429 form179 form129 form62 form41 form1401 form1532 form1578 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 3 * h1 + 3 * h2 + 2 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 4 * h8 + 2 * h9 + 2 * h10 + 1 * h11 + 2 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 575 would falsify these necessary sign disjuncts. -/
theorem conflict575 (x : Fin 35 → ℝ)
    (h0 : form1225 x < 0)
    (h1 : form955 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form463 x)
    (h5 : 0 < form429 x)
    (h6 : 0 < form129 x)
    (h7 : form62 x < 0)
    (h8 : 0 < form41 x)
    (h9 : form1028 x ≤ 0)
    (h10 : form1486 x ≤ 0)
    (h11 : form1578 x ≤ 0)
    (h12 : 0 ≤ form1596 x)
    : False := by
  unfold form1225 form955 form731 form719 form463 form429 form129 form62 form41 form1028 form1486 form1578 form1596 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 576 would falsify these necessary sign disjuncts. -/
theorem conflict576 (x : Fin 35 → ℝ)
    (h0 : form1225 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : form62 x < 0)
    (h6 : form1191 x ≤ 0)
    (h7 : form1340 x ≤ 0)
    (h8 : 0 ≤ form1378 x)
    (h9 : 0 ≤ form1425 x)
    (h10 : form1578 x ≤ 0)
    (h11 : form1733 x ≤ 0)
    (h12 : 0 ≤ form1796 x)
    : False := by
  unfold form1225 form731 form719 form524 form522 form62 form1191 form1340 form1378 form1425 form1578 form1733 form1796 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 577 would falsify these necessary sign disjuncts. -/
theorem conflict577 (x : Fin 35 → ℝ)
    (h0 : form1077 x < 0)
    (h1 : 0 < form522 x)
    (h2 : 0 < form510 x)
    (h3 : 0 < form504 x)
    (h4 : 0 < form463 x)
    (h5 : form404 x < 0)
    (h6 : form132 x < 0)
    (h7 : 0 < form20 x)
    (h8 : 0 ≤ form1028 x)
    (h9 : 0 ≤ form1116 x)
    (h10 : 0 ≤ form1207 x)
    (h11 : form1356 x ≤ 0)
    (h12 : 0 ≤ form1733 x)
    : False := by
  unfold form1077 form522 form510 form504 form463 form404 form132 form20 form1028 form1116 form1207 form1356 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 578 would falsify these necessary sign disjuncts. -/
theorem conflict578 (x : Fin 35 → ℝ)
    (h0 : 0 < form1068 x)
    (h1 : 0 < form1066 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form515 x)
    (h6 : form404 x < 0)
    (h7 : 0 < form246 x)
    (h8 : form62 x < 0)
    (h9 : form1065 x ≤ 0)
    (h10 : form1108 x ≤ 0)
    (h11 : form1733 x ≤ 0)
    (h12 : 0 ≤ form1778 x)
    : False := by
  unfold form1068 form1066 form719 form524 form522 form515 form404 form246 form62 form1065 form1108 form1733 form1778 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 5 * h1 + 2 * h2 + 7 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 3 * h8 + 3 * h9 + 1 * h10 + 2 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 579 would falsify these necessary sign disjuncts. -/
theorem conflict579 (x : Fin 35 → ℝ)
    (h0 : 0 < form1066 x)
    (h1 : form1024 x < 0)
    (h2 : form793 x < 0)
    (h3 : 0 < form723 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form246 x)
    (h7 : form1356 x ≤ 0)
    (h8 : form1486 x ≤ 0)
    (h9 : 0 ≤ form1504 x)
    (h10 : form1578 x ≤ 0)
    (h11 : 0 ≤ form1685 x)
    (h12 : form1733 x ≤ 0)
    : False := by
  unfold form1066 form1024 form793 form723 form719 form515 form246 form1356 form1486 form1504 form1578 form1685 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 3 * h0 + 2 * h1 + 4 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 3 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 2 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 580 would falsify these necessary sign disjuncts. -/
theorem conflict580 (x : Fin 35 → ℝ)
    (h0 : 0 < form1066 x)
    (h1 : 0 < form978 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form429 x)
    (h6 : 0 < form246 x)
    (h7 : form115 x < 0)
    (h8 : 0 ≤ form1065 x)
    (h9 : form1330 x ≤ 0)
    (h10 : form1604 x ≤ 0)
    (h11 : 0 ≤ form1704 x)
    (h12 : form1733 x ≤ 0)
    : False := by
  unfold form1066 form978 form731 form729 form719 form429 form246 form115 form1065 form1330 form1604 form1704 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 581 would falsify these necessary sign disjuncts. -/
theorem conflict581 (x : Fin 35 → ℝ)
    (h0 : 0 < form1066 x)
    (h1 : 0 < form978 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form246 x)
    (h6 : 0 < form179 x)
    (h7 : form62 x < 0)
    (h8 : 0 ≤ form955 x)
    (h9 : form1356 x ≤ 0)
    (h10 : 0 ≤ form1504 x)
    (h11 : form1596 x ≤ 0)
    (h12 : form1733 x ≤ 0)
    : False := by
  unfold form1066 form978 form729 form524 form522 form246 form179 form62 form955 form1356 form1504 form1596 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 3 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 582 would falsify these necessary sign disjuncts. -/
theorem conflict582 (x : Fin 35 → ℝ)
    (h0 : 0 < form1066 x)
    (h1 : 0 < form719 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form515 x)
    (h5 : 0 < form429 x)
    (h6 : form404 x < 0)
    (h7 : 0 < form246 x)
    (h8 : 0 < form179 x)
    (h9 : form115 x < 0)
    (h10 : form1596 x ≤ 0)
    (h11 : 0 ≤ form1704 x)
    (h12 : form1733 x ≤ 0)
    : False := by
  unfold form1066 form719 form524 form522 form515 form429 form404 form246 form179 form115 form1596 form1704 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 3 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 583 would falsify these necessary sign disjuncts. -/
theorem conflict583 (x : Fin 35 → ℝ)
    (h0 : 0 < form1066 x)
    (h1 : 0 < form719 x)
    (h2 : 0 < form524 x)
    (h3 : form404 x < 0)
    (h4 : 0 < form246 x)
    (h5 : form115 x < 0)
    (h6 : form62 x < 0)
    (h7 : 0 ≤ form1028 x)
    (h8 : form1065 x ≤ 0)
    (h9 : form1108 x ≤ 0)
    (h10 : 0 ≤ form1207 x)
    (h11 : form1356 x ≤ 0)
    (h12 : form1685 x ≤ 0)
    : False := by
  unfold form1066 form719 form524 form404 form246 form115 form62 form1028 form1065 form1108 form1207 form1356 form1685 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 3 * h0 + 2 * h1 + 3 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 584 would falsify these necessary sign disjuncts. -/
theorem conflict584 (x : Fin 35 → ℝ)
    (h0 : form1046 x < 0)
    (h1 : 0 < form524 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form510 x)
    (h4 : 0 < form463 x)
    (h5 : 0 < form92 x)
    (h6 : form1044 x ≤ 0)
    (h7 : form1068 x ≤ 0)
    (h8 : 0 ≤ form1108 x)
    (h9 : 0 ≤ form1232 x)
    (h10 : 0 ≤ form1306 x)
    (h11 : form1370 x ≤ 0)
    (h12 : form1733 x ≤ 0)
    : False := by
  unfold form1046 form524 form522 form510 form463 form92 form1044 form1068 form1108 form1232 form1306 form1370 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 585 would falsify these necessary sign disjuncts. -/
theorem conflict585 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form689 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form519 x)
    (h5 : 0 < form515 x)
    (h6 : form464 x < 0)
    (h7 : 0 < form463 x)
    (h8 : 0 < form246 x)
    (h9 : form132 x < 0)
    (h10 : form115 x < 0)
    (h11 : form62 x < 0)
    (h12 : 0 ≤ form1817 x)
    : False := by
  unfold form719 form689 form524 form522 form519 form515 form464 form463 form246 form132 form115 form62 form1817 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 586 would falsify these necessary sign disjuncts. -/
theorem conflict586 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form689 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form519 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form463 x)
    (h7 : 0 < form429 x)
    (h8 : 0 < form246 x)
    (h9 : form132 x < 0)
    (h10 : form62 x < 0)
    (h11 : 0 < form41 x)
    (h12 : form1169 x ≤ 0)
    : False := by
  unfold form719 form689 form524 form522 form519 form515 form463 form429 form246 form132 form62 form41 form1169 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 587 would falsify these necessary sign disjuncts. -/
theorem conflict587 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form689 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : form464 x < 0)
    (h5 : 0 < form463 x)
    (h6 : 0 < form429 x)
    (h7 : 0 < form179 x)
    (h8 : 0 < form129 x)
    (h9 : form62 x < 0)
    (h10 : 0 < form41 x)
    (h11 : 0 ≤ form1306 x)
    (h12 : form1348 x ≤ 0)
    : False := by
  unfold form719 form689 form524 form522 form464 form463 form429 form179 form129 form62 form41 form1306 form1348 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 3 * h9 + 2 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 588 would falsify these necessary sign disjuncts. -/
theorem conflict588 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form515 x)
    (h2 : form464 x < 0)
    (h3 : 0 < form429 x)
    (h4 : 0 < form246 x)
    (h5 : 0 < form179 x)
    (h6 : form132 x < 0)
    (h7 : form115 x < 0)
    (h8 : form78 x < 0)
    (h9 : form62 x < 0)
    (h10 : 0 ≤ form1124 x)
    (h11 : 0 ≤ form1207 x)
    (h12 : form1330 x ≤ 0)
    : False := by
  unfold form719 form515 form464 form429 form246 form179 form132 form115 form78 form62 form1124 form1207 form1330 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 589 would falsify these necessary sign disjuncts. -/
theorem conflict589 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : form464 x < 0)
    (h2 : 0 < form463 x)
    (h3 : 0 < form429 x)
    (h4 : 0 < form246 x)
    (h5 : form132 x < 0)
    (h6 : form80 x < 0)
    (h7 : 0 < form41 x)
    (h8 : 0 ≤ form1044 x)
    (h9 : 0 ≤ form1207 x)
    (h10 : form1356 x ≤ 0)
    (h11 : form1612 x ≤ 0)
    (h12 : 0 ≤ form1733 x)
    : False := by
  unfold form719 form464 form463 form429 form246 form132 form80 form41 form1044 form1207 form1356 form1612 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 590 would falsify these necessary sign disjuncts. -/
theorem conflict590 (x : Fin 35 → ℝ)
    (h0 : 0 < form689 x)
    (h1 : 0 < form524 x)
    (h2 : 0 < form522 x)
    (h3 : form464 x < 0)
    (h4 : 0 < form463 x)
    (h5 : 0 < form429 x)
    (h6 : form404 x < 0)
    (h7 : 0 < form179 x)
    (h8 : form132 x < 0)
    (h9 : form78 x < 0)
    (h10 : form62 x < 0)
    (h11 : 0 < form41 x)
    (h12 : 0 ≤ form1602 x)
    : False := by
  unfold form689 form524 form522 form464 form463 form429 form404 form179 form132 form78 form62 form41 form1602 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 591 would falsify these necessary sign disjuncts. -/
theorem conflict591 (x : Fin 35 → ℝ)
    (h0 : 0 < form689 x)
    (h1 : 0 < form524 x)
    (h2 : 0 < form522 x)
    (h3 : form464 x < 0)
    (h4 : 0 < form463 x)
    (h5 : 0 < form429 x)
    (h6 : form404 x < 0)
    (h7 : 0 < form179 x)
    (h8 : form132 x < 0)
    (h9 : form78 x < 0)
    (h10 : form62 x < 0)
    (h11 : 0 < form41 x)
    (h12 : 0 ≤ form1673 x)
    : False := by
  unfold form689 form524 form522 form464 form463 form429 form404 form179 form132 form78 form62 form41 form1673 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 3 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 592 would falsify these necessary sign disjuncts. -/
theorem conflict592 (x : Fin 35 → ℝ)
    (h0 : form1735 x < 0)
    (h1 : form824 x < 0)
    (h2 : form820 x < 0)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : form464 x < 0)
    (h6 : 0 < form429 x)
    (h7 : 0 < form246 x)
    (h8 : 0 < form179 x)
    (h9 : form62 x < 0)
    (h10 : 0 < form41 x)
    (h11 : 0 ≤ form1066 x)
    (h12 : form1356 x ≤ 0)
    (h13 : 0 ≤ form1504 x)
    : False := by
  unfold form1735 form824 form820 form524 form522 form464 form429 form246 form179 form62 form41 form1066 form1356 form1504 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 3 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 2 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 593 would falsify these necessary sign disjuncts. -/
theorem conflict593 (x : Fin 35 → ℝ)
    (h0 : form1735 x < 0)
    (h1 : form824 x < 0)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : form464 x < 0)
    (h5 : 0 < form429 x)
    (h6 : 0 < form246 x)
    (h7 : 0 < form179 x)
    (h8 : form62 x < 0)
    (h9 : 0 < form41 x)
    (h10 : form820 x ≤ 0)
    (h11 : 0 ≤ form1066 x)
    (h12 : form1356 x ≤ 0)
    (h13 : 0 ≤ form1504 x)
    : False := by
  unfold form1735 form824 form524 form522 form464 form429 form246 form179 form62 form41 form820 form1066 form1356 form1504 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 3 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 2 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 594 would falsify these necessary sign disjuncts. -/
theorem conflict594 (x : Fin 35 → ℝ)
    (h0 : form1734 x < 0)
    (h1 : form1733 x < 0)
    (h2 : 0 < form1577 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form429 x)
    (h8 : 0 < form246 x)
    (h9 : form62 x < 0)
    (h10 : 0 < form41 x)
    (h11 : 0 ≤ form1378 x)
    (h12 : form1494 x ≤ 0)
    (h13 : form1578 x ≤ 0)
    : False := by
  unfold form1734 form1733 form1577 form731 form719 form524 form515 form429 form246 form62 form41 form1378 form1494 form1578 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 2 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 595 would falsify these necessary sign disjuncts. -/
theorem conflict595 (x : Fin 35 → ℝ)
    (h0 : form1734 x < 0)
    (h1 : 0 < form1577 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form429 x)
    (h7 : 0 < form246 x)
    (h8 : form62 x < 0)
    (h9 : 0 < form41 x)
    (h10 : 0 ≤ form1378 x)
    (h11 : form1494 x ≤ 0)
    (h12 : form1578 x ≤ 0)
    (h13 : form1733 x ≤ 0)
    : False := by
  unfold form1734 form1577 form731 form719 form524 form515 form429 form246 form62 form41 form1378 form1494 form1578 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 2 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 596 would falsify these necessary sign disjuncts. -/
theorem conflict596 (x : Fin 35 → ℝ)
    (h0 : form1734 x < 0)
    (h1 : 0 < form620 x)
    (h2 : 0 < form615 x)
    (h3 : 0 < form510 x)
    (h4 : 0 < form463 x)
    (h5 : 0 < form429 x)
    (h6 : form62 x < 0)
    (h7 : 0 < form41 x)
    (h8 : form1028 x ≤ 0)
    (h9 : form1425 x ≤ 0)
    (h10 : 0 ≤ form1578 x)
    (h11 : 0 ≤ form1596 x)
    (h12 : form1652 x ≤ 0)
    (h13 : 0 ≤ form1733 x)
    : False := by
  unfold form1734 form620 form615 form510 form463 form429 form62 form41 form1028 form1425 form1578 form1596 form1652 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 2 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 597 would falsify these necessary sign disjuncts. -/
theorem conflict597 (x : Fin 35 → ℝ)
    (h0 : form1733 x < 0)
    (h1 : form1201 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form515 x)
    (h7 : form62 x < 0)
    (h8 : 0 < form41 x)
    (h9 : 0 ≤ form1401 x)
    (h10 : 0 ≤ form1462 x)
    (h11 : form1578 x ≤ 0)
    (h12 : form1684 x ≤ 0)
    (h13 : 0 ≤ form1732 x)
    : False := by
  unfold form1733 form1201 form731 form719 form524 form522 form515 form62 form41 form1401 form1462 form1578 form1684 form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 4 * h4 + 2 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 2 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 598 would falsify these necessary sign disjuncts. -/
theorem conflict598 (x : Fin 35 → ℝ)
    (h0 : form1733 x < 0)
    (h1 : form1201 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form515 x)
    (h7 : form62 x < 0)
    (h8 : 0 ≤ form1378 x)
    (h9 : 0 ≤ form1401 x)
    (h10 : 0 ≤ form1462 x)
    (h11 : form1486 x ≤ 0)
    (h12 : form1578 x ≤ 0)
    (h13 : 0 ≤ form1732 x)
    : False := by
  unfold form1733 form1201 form731 form719 form524 form522 form515 form62 form1378 form1401 form1462 form1486 form1578 form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 3 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 599 would falsify these necessary sign disjuncts. -/
theorem conflict599 (x : Fin 35 → ℝ)
    (h0 : 0 < form1732 x)
    (h1 : form1225 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form515 x)
    (h7 : form62 x < 0)
    (h8 : 0 ≤ form1378 x)
    (h9 : 0 ≤ form1425 x)
    (h10 : 0 ≤ form1462 x)
    (h11 : form1486 x ≤ 0)
    (h12 : form1578 x ≤ 0)
    (h13 : form1733 x ≤ 0)
    : False := by
  unfold form1732 form1225 form731 form719 form524 form522 form515 form62 form1378 form1425 form1462 form1486 form1578 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 3 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 2 * h13
  exact (lt_irrefl _ impossible)

#print axioms conflict599
end E827Upper.Hard34327199744
