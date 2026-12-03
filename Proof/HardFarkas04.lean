module

public import Proof.HardForms
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace E827Upper.Hard34327199744
set_option maxHeartbeats 0
set_option maxRecDepth 20000

/-- Falsifying clause 400 would falsify these necessary sign disjuncts. -/
theorem conflict400 (x : Fin 35 → ℝ)
    (h0 : form1733 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form515 x)
    (h4 : 0 < form129 x)
    (h5 : form1076 x ≤ 0)
    (h6 : 0 ≤ form1378 x)
    (h7 : 0 ≤ form1401 x)
    (h8 : form1486 x ≤ 0)
    (h9 : form1578 x ≤ 0)
    : False := by
  unfold form1733 form719 form524 form515 form129 form1076 form1378 form1401 form1486 form1578 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 401 would falsify these necessary sign disjuncts. -/
theorem conflict401 (x : Fin 35 → ℝ)
    (h0 : form1733 x < 0)
    (h1 : 0 < form524 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form515 x)
    (h4 : 0 < form246 x)
    (h5 : 0 < form179 x)
    (h6 : 0 ≤ form1346 x)
    (h7 : 0 ≤ form1401 x)
    (h8 : form1596 x ≤ 0)
    (h9 : 0 ≤ form1732 x)
    : False := by
  unfold form1733 form524 form522 form515 form246 form179 form1346 form1401 form1596 form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 402 would falsify these necessary sign disjuncts. -/
theorem conflict402 (x : Fin 35 → ℝ)
    (h0 : 0 < form1732 x)
    (h1 : form1077 x < 0)
    (h2 : 0 < form1068 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form510 x)
    (h7 : 0 < form504 x)
    (h8 : 0 < form463 x)
    (h9 : form1733 x ≤ 0)
    : False := by
  unfold form1732 form1077 form1068 form524 form522 form515 form510 form504 form463 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 403 would falsify these necessary sign disjuncts. -/
theorem conflict403 (x : Fin 35 → ℝ)
    (h0 : 0 < form1732 x)
    (h1 : form1037 x < 0)
    (h2 : 0 < form1028 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form510 x)
    (h7 : 0 < form504 x)
    (h8 : 0 < form463 x)
    (h9 : form1733 x ≤ 0)
    : False := by
  unfold form1732 form1037 form1028 form524 form522 form515 form510 form504 form463 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 404 would falsify these necessary sign disjuncts. -/
theorem conflict404 (x : Fin 35 → ℝ)
    (h0 : 0 < form1732 x)
    (h1 : 0 < form902 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form515 x)
    (h5 : 0 < form510 x)
    (h6 : 0 < form463 x)
    (h7 : 0 ≤ form1306 x)
    (h8 : form1370 x ≤ 0)
    (h9 : form1733 x ≤ 0)
    : False := by
  unfold form1732 form902 form524 form522 form515 form510 form463 form1306 form1370 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 405 would falsify these necessary sign disjuncts. -/
theorem conflict405 (x : Fin 35 → ℝ)
    (h0 : 0 < form1732 x)
    (h1 : 0 < form902 x)
    (h2 : 0 < form515 x)
    (h3 : 0 < form510 x)
    (h4 : 0 < form246 x)
    (h5 : form132 x < 0)
    (h6 : 0 < form17 x)
    (h7 : form1332 x ≤ 0)
    (h8 : 0 ≤ form1504 x)
    (h9 : form1733 x ≤ 0)
    : False := by
  unfold form1732 form902 form515 form510 form246 form132 form17 form1332 form1504 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 406 would falsify these necessary sign disjuncts. -/
theorem conflict406 (x : Fin 35 → ℝ)
    (h0 : 0 < form1732 x)
    (h1 : 0 < form524 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form515 x)
    (h4 : 0 < form246 x)
    (h5 : 0 < form179 x)
    (h6 : 0 < form175 x)
    (h7 : 0 ≤ form1504 x)
    (h8 : form1580 x ≤ 0)
    (h9 : form1733 x ≤ 0)
    : False := by
  unfold form1732 form524 form522 form515 form246 form179 form175 form1504 form1580 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 3 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 2 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 407 would falsify these necessary sign disjuncts. -/
theorem conflict407 (x : Fin 35 → ℝ)
    (h0 : form1685 x < 0)
    (h1 : form1044 x < 0)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form519 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form246 x)
    (h7 : 0 < form179 x)
    (h8 : form1401 x ≤ 0)
    (h9 : 0 ≤ form1504 x)
    : False := by
  unfold form1685 form1044 form524 form522 form519 form515 form246 form179 form1401 form1504 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 408 would falsify these necessary sign disjuncts. -/
theorem conflict408 (x : Fin 35 → ℝ)
    (h0 : form1645 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form689 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form519 x)
    (h6 : 0 < form246 x)
    (h7 : form115 x < 0)
    (h8 : form78 x < 0)
    (h9 : form62 x < 0)
    : False := by
  unfold form1645 form719 form689 form524 form522 form519 form246 form115 form78 form62 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 409 would falsify these necessary sign disjuncts. -/
theorem conflict409 (x : Fin 35 → ℝ)
    (h0 : 0 < form1577 x)
    (h1 : form1401 x < 0)
    (h2 : form956 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form519 x)
    (h6 : 0 < form246 x)
    (h7 : form115 x < 0)
    (h8 : 0 ≤ form1527 x)
    (h9 : form1578 x ≤ 0)
    : False := by
  unfold form1577 form1401 form956 form731 form719 form519 form246 form115 form1527 form1578 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 410 would falsify these necessary sign disjuncts. -/
theorem conflict410 (x : Fin 35 → ℝ)
    (h0 : 0 < form1577 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form515 x)
    (h5 : 0 < form246 x)
    (h6 : 0 ≤ form1551 x)
    (h7 : form1578 x ≤ 0)
    (h8 : form1612 x ≤ 0)
    (h9 : form1733 x ≤ 0)
    : False := by
  unfold form1577 form731 form719 form524 form515 form246 form1551 form1578 form1612 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 411 would falsify these necessary sign disjuncts. -/
theorem conflict411 (x : Fin 35 → ℝ)
    (h0 : 0 < form1577 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form246 x)
    (h5 : 0 < form179 x)
    (h6 : form62 x < 0)
    (h7 : 0 ≤ form1060 x)
    (h8 : form1356 x ≤ 0)
    (h9 : form1578 x ≤ 0)
    : False := by
  unfold form1577 form731 form719 form524 form246 form179 form62 form1060 form1356 form1578 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 412 would falsify these necessary sign disjuncts. -/
theorem conflict412 (x : Fin 35 → ℝ)
    (h0 : 0 < form1577 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form524 x)
    (h4 : form132 x < 0)
    (h5 : form62 x < 0)
    (h6 : 0 < form41 x)
    (h7 : form1425 x ≤ 0)
    (h8 : form1578 x ≤ 0)
    (h9 : 0 ≤ form1618 x)
    : False := by
  unfold form1577 form731 form719 form524 form132 form62 form41 form1425 form1578 form1618 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 413 would falsify these necessary sign disjuncts. -/
theorem conflict413 (x : Fin 35 → ℝ)
    (h0 : 0 < form1577 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form524 x)
    (h4 : form62 x < 0)
    (h5 : 0 < form41 x)
    (h6 : 0 ≤ form1044 x)
    (h7 : 0 ≤ form1462 x)
    (h8 : form1578 x ≤ 0)
    (h9 : form1596 x ≤ 0)
    : False := by
  unfold form1577 form731 form719 form524 form62 form41 form1044 form1462 form1578 form1596 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 414 would falsify these necessary sign disjuncts. -/
theorem conflict414 (x : Fin 35 → ℝ)
    (h0 : 0 < form1577 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form524 x)
    (h4 : form62 x < 0)
    (h5 : 0 < form41 x)
    (h6 : 0 ≤ form1044 x)
    (h7 : form1578 x ≤ 0)
    (h8 : form1596 x ≤ 0)
    (h9 : 0 ≤ form1788 x)
    : False := by
  unfold form1577 form731 form719 form524 form62 form41 form1044 form1578 form1596 form1788 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 415 would falsify these necessary sign disjuncts. -/
theorem conflict415 (x : Fin 35 → ℝ)
    (h0 : 0 < form1577 x)
    (h1 : 0 < form524 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form463 x)
    (h4 : 0 < form429 x)
    (h5 : 0 < form179 x)
    (h6 : 0 < form110 x)
    (h7 : form62 x < 0)
    (h8 : 0 < form41 x)
    (h9 : form1348 x ≤ 0)
    : False := by
  unfold form1577 form524 form522 form463 form429 form179 form110 form62 form41 form1348 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 416 would falsify these necessary sign disjuncts. -/
theorem conflict416 (x : Fin 35 → ℝ)
    (h0 : form1525 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form689 x)
    (h3 : 0 < form624 x)
    (h4 : 0 < form620 x)
    (h5 : 0 < form615 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form429 x)
    (h8 : 0 < form246 x)
    (h9 : form62 x < 0)
    : False := by
  unfold form1525 form719 form689 form624 form620 form615 form524 form429 form246 form62 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 417 would falsify these necessary sign disjuncts. -/
theorem conflict417 (x : Fin 35 → ℝ)
    (h0 : 0 < form1486 x)
    (h1 : form1225 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form524 x)
    (h5 : form62 x < 0)
    (h6 : 0 < form41 x)
    (h7 : 0 ≤ form1425 x)
    (h8 : form1578 x ≤ 0)
    (h9 : form1684 x ≤ 0)
    : False := by
  unfold form1486 form1225 form731 form719 form524 form62 form41 form1425 form1578 form1684 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 418 would falsify these necessary sign disjuncts. -/
theorem conflict418 (x : Fin 35 → ℝ)
    (h0 : 0 < form1486 x)
    (h1 : form1201 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form524 x)
    (h5 : form62 x < 0)
    (h6 : 0 < form41 x)
    (h7 : 0 ≤ form1401 x)
    (h8 : form1578 x ≤ 0)
    (h9 : form1580 x ≤ 0)
    : False := by
  unfold form1486 form1201 form731 form719 form524 form62 form41 form1401 form1578 form1580 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 419 would falsify these necessary sign disjuncts. -/
theorem conflict419 (x : Fin 35 → ℝ)
    (h0 : form1406 x < 0)
    (h1 : 0 < form524 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form519 x)
    (h4 : 0 < form515 x)
    (h5 : 0 < form463 x)
    (h6 : 0 < form429 x)
    (h7 : 0 < form246 x)
    (h8 : 0 < form179 x)
    (h9 : 0 < form175 x)
    : False := by
  unfold form1406 form524 form522 form519 form515 form463 form429 form246 form179 form175 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 420 would falsify these necessary sign disjuncts. -/
theorem conflict420 (x : Fin 35 → ℝ)
    (h0 : form1401 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : form1356 x ≤ 0)
    (h8 : 0 ≤ form1378 x)
    (h9 : 0 ≤ form1480 x)
    : False := by
  unfold form1401 form731 form729 form719 form717 form524 form522 form1356 form1378 form1480 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 421 would falsify these necessary sign disjuncts. -/
theorem conflict421 (x : Fin 35 → ℝ)
    (h0 : 0 < form1356 x)
    (h1 : 0 < form1066 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form429 x)
    (h4 : form404 x < 0)
    (h5 : 0 < form246 x)
    (h6 : form115 x < 0)
    (h7 : form1340 x ≤ 0)
    (h8 : 0 ≤ form1704 x)
    (h9 : form1733 x ≤ 0)
    : False := by
  unfold form1356 form1066 form524 form429 form404 form246 form115 form1340 form1704 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 422 would falsify these necessary sign disjuncts. -/
theorem conflict422 (x : Fin 35 → ℝ)
    (h0 : 0 < form1356 x)
    (h1 : 0 < form524 x)
    (h2 : 0 < form429 x)
    (h3 : form404 x < 0)
    (h4 : 0 < form246 x)
    (h5 : form115 x < 0)
    (h6 : 0 ≤ form1066 x)
    (h7 : form1340 x ≤ 0)
    (h8 : 0 ≤ form1704 x)
    (h9 : form1733 x ≤ 0)
    : False := by
  unfold form1356 form524 form429 form404 form246 form115 form1066 form1340 form1704 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 423 would falsify these necessary sign disjuncts. -/
theorem conflict423 (x : Fin 35 → ℝ)
    (h0 : form1330 x < 0)
    (h1 : form464 x < 0)
    (h2 : 0 < form463 x)
    (h3 : 0 < form429 x)
    (h4 : 0 < form246 x)
    (h5 : form132 x < 0)
    (h6 : form62 x < 0)
    (h7 : 0 ≤ form1044 x)
    (h8 : 0 ≤ form1207 x)
    (h9 : form1340 x ≤ 0)
    : False := by
  unfold form1330 form464 form463 form429 form246 form132 form62 form1044 form1207 form1340 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 424 would falsify these necessary sign disjuncts. -/
theorem conflict424 (x : Fin 35 → ℝ)
    (h0 : form1225 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form524 x)
    (h4 : form62 x < 0)
    (h5 : 0 < form41 x)
    (h6 : 0 ≤ form1425 x)
    (h7 : 0 ≤ form1486 x)
    (h8 : form1578 x ≤ 0)
    (h9 : form1580 x ≤ 0)
    : False := by
  unfold form1225 form731 form719 form524 form62 form41 form1425 form1486 form1578 form1580 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 425 would falsify these necessary sign disjuncts. -/
theorem conflict425 (x : Fin 35 → ℝ)
    (h0 : form1225 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form524 x)
    (h4 : form62 x < 0)
    (h5 : 0 < form41 x)
    (h6 : 0 ≤ form1425 x)
    (h7 : 0 ≤ form1534 x)
    (h8 : form1578 x ≤ 0)
    (h9 : form1596 x ≤ 0)
    : False := by
  unfold form1225 form731 form719 form524 form62 form41 form1425 form1534 form1578 form1596 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 426 would falsify these necessary sign disjuncts. -/
theorem conflict426 (x : Fin 35 → ℝ)
    (h0 : form1225 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form524 x)
    (h4 : form62 x < 0)
    (h5 : 0 < form41 x)
    (h6 : 0 ≤ form1425 x)
    (h7 : form1578 x ≤ 0)
    (h8 : form1596 x ≤ 0)
    (h9 : 0 ≤ form1668 x)
    : False := by
  unfold form1225 form731 form719 form524 form62 form41 form1425 form1578 form1596 form1668 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 2 * h6 + 2 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 427 would falsify these necessary sign disjuncts. -/
theorem conflict427 (x : Fin 35 → ℝ)
    (h0 : form1225 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form524 x)
    (h4 : form62 x < 0)
    (h5 : 0 < form41 x)
    (h6 : 0 ≤ form1425 x)
    (h7 : form1578 x ≤ 0)
    (h8 : form1604 x ≤ 0)
    (h9 : 0 ≤ form1676 x)
    : False := by
  unfold form1225 form731 form719 form524 form62 form41 form1425 form1578 form1604 form1676 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 428 would falsify these necessary sign disjuncts. -/
theorem conflict428 (x : Fin 35 → ℝ)
    (h0 : form1201 x < 0)
    (h1 : form955 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form519 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form246 x)
    (h8 : 0 ≤ form1480 x)
    (h9 : form1578 x ≤ 0)
    : False := by
  unfold form1201 form955 form731 form719 form522 form519 form515 form246 form1480 form1578 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 429 would falsify these necessary sign disjuncts. -/
theorem conflict429 (x : Fin 35 → ℝ)
    (h0 : form1201 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form524 x)
    (h4 : form62 x < 0)
    (h5 : 0 < form41 x)
    (h6 : 0 ≤ form1401 x)
    (h7 : 0 ≤ form1534 x)
    (h8 : form1578 x ≤ 0)
    (h9 : form1596 x ≤ 0)
    : False := by
  unfold form1201 form731 form719 form524 form62 form41 form1401 form1534 form1578 form1596 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 430 would falsify these necessary sign disjuncts. -/
theorem conflict430 (x : Fin 35 → ℝ)
    (h0 : form1201 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form524 x)
    (h4 : form62 x < 0)
    (h5 : 0 < form41 x)
    (h6 : 0 ≤ form1401 x)
    (h7 : form1578 x ≤ 0)
    (h8 : form1580 x ≤ 0)
    (h9 : 0 ≤ form1652 x)
    : False := by
  unfold form1201 form731 form719 form524 form62 form41 form1401 form1578 form1580 form1652 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 2 * h6 + 2 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 431 would falsify these necessary sign disjuncts. -/
theorem conflict431 (x : Fin 35 → ℝ)
    (h0 : form1201 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form524 x)
    (h4 : form62 x < 0)
    (h5 : 0 < form41 x)
    (h6 : 0 ≤ form1401 x)
    (h7 : form1578 x ≤ 0)
    (h8 : form1596 x ≤ 0)
    (h9 : 0 ≤ form1668 x)
    : False := by
  unfold form1201 form731 form719 form524 form62 form41 form1401 form1578 form1596 form1668 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 2 * h6 + 2 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 432 would falsify these necessary sign disjuncts. -/
theorem conflict432 (x : Fin 35 → ℝ)
    (h0 : form1201 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form524 x)
    (h4 : form62 x < 0)
    (h5 : 0 < form41 x)
    (h6 : 0 ≤ form1401 x)
    (h7 : form1578 x ≤ 0)
    (h8 : form1604 x ≤ 0)
    (h9 : 0 ≤ form1676 x)
    : False := by
  unfold form1201 form731 form719 form524 form62 form41 form1401 form1578 form1604 form1676 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 433 would falsify these necessary sign disjuncts. -/
theorem conflict433 (x : Fin 35 → ℝ)
    (h0 : form1201 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form519 x)
    (h4 : 0 < form515 x)
    (h5 : 0 < form246 x)
    (h6 : 0 ≤ form1401 x)
    (h7 : form1578 x ≤ 0)
    (h8 : form1692 x ≤ 0)
    (h9 : form1732 x ≤ 0)
    : False := by
  unfold form1201 form731 form719 form519 form515 form246 form1401 form1578 form1692 form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 434 would falsify these necessary sign disjuncts. -/
theorem conflict434 (x : Fin 35 → ℝ)
    (h0 : form1201 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : form62 x < 0)
    (h5 : 0 < form41 x)
    (h6 : form1378 x ≤ 0)
    (h7 : 0 ≤ form1486 x)
    (h8 : form1684 x ≤ 0)
    (h9 : 0 ≤ form1732 x)
    : False := by
  unfold form1201 form731 form524 form522 form62 form41 form1378 form1486 form1684 form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 435 would falsify these necessary sign disjuncts. -/
theorem conflict435 (x : Fin 35 → ℝ)
    (h0 : form1120 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form689 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form519 x)
    (h6 : 0 < form463 x)
    (h7 : form115 x < 0)
    (h8 : form78 x < 0)
    (h9 : form62 x < 0)
    : False := by
  unfold form1120 form719 form689 form524 form522 form519 form463 form115 form78 form62 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 436 would falsify these necessary sign disjuncts. -/
theorem conflict436 (x : Fin 35 → ℝ)
    (h0 : 0 < form1066 x)
    (h1 : 0 < form978 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form246 x)
    (h5 : 0 ≤ form955 x)
    (h6 : form1356 x ≤ 0)
    (h7 : 0 ≤ form1504 x)
    (h8 : form1612 x ≤ 0)
    (h9 : form1733 x ≤ 0)
    : False := by
  unfold form1066 form978 form729 form524 form246 form955 form1356 form1504 form1612 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 437 would falsify these necessary sign disjuncts. -/
theorem conflict437 (x : Fin 35 → ℝ)
    (h0 : 0 < form1066 x)
    (h1 : 0 < form719 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form515 x)
    (h4 : 0 < form429 x)
    (h5 : 0 < form246 x)
    (h6 : form1065 x ≤ 0)
    (h7 : form1612 x ≤ 0)
    (h8 : 0 ≤ form1704 x)
    (h9 : form1733 x ≤ 0)
    : False := by
  unfold form1066 form719 form524 form515 form429 form246 form1065 form1612 form1704 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 438 would falsify these necessary sign disjuncts. -/
theorem conflict438 (x : Fin 35 → ℝ)
    (h0 : form1041 x < 0)
    (h1 : 0 < form624 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form519 x)
    (h5 : 0 < form463 x)
    (h6 : 0 < form429 x)
    (h7 : form115 x < 0)
    (h8 : form62 x < 0)
    (h9 : 0 < form41 x)
    : False := by
  unfold form1041 form624 form524 form522 form519 form463 form429 form115 form62 form41 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 439 would falsify these necessary sign disjuncts. -/
theorem conflict439 (x : Fin 35 → ℝ)
    (h0 : form955 x < 0)
    (h1 : form808 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form246 x)
    (h7 : 0 ≤ form1551 x)
    (h8 : form1578 x ≤ 0)
    (h9 : form1733 x ≤ 0)
    : False := by
  unfold form955 form808 form731 form719 form524 form515 form246 form1551 form1578 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 440 would falsify these necessary sign disjuncts. -/
theorem conflict440 (x : Fin 35 → ℝ)
    (h0 : form808 x < 0)
    (h1 : 0 < form524 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form463 x)
    (h4 : 0 < form429 x)
    (h5 : 0 < form179 x)
    (h6 : form62 x < 0)
    (h7 : 0 < form41 x)
    (h8 : form1028 x ≤ 0)
    (h9 : 0 ≤ form1068 x)
    : False := by
  unfold form808 form524 form522 form463 form429 form179 form62 form41 form1028 form1068 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 441 would falsify these necessary sign disjuncts. -/
theorem conflict441 (x : Fin 35 → ℝ)
    (h0 : form808 x < 0)
    (h1 : 0 < form524 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form463 x)
    (h4 : 0 < form429 x)
    (h5 : 0 < form179 x)
    (h6 : form62 x < 0)
    (h7 : 0 < form41 x)
    (h8 : form1028 x ≤ 0)
    (h9 : 0 ≤ form1100 x)
    : False := by
  unfold form808 form524 form522 form463 form429 form179 form62 form41 form1028 form1100 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 2 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 442 would falsify these necessary sign disjuncts. -/
theorem conflict442 (x : Fin 35 → ℝ)
    (h0 : form793 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form246 x)
    (h6 : 0 ≤ form1066 x)
    (h7 : form1356 x ≤ 0)
    (h8 : form1401 x ≤ 0)
    (h9 : 0 ≤ form1504 x)
    : False := by
  unfold form793 form731 form729 form719 form717 form246 form1066 form1356 form1401 form1504 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 443 would falsify these necessary sign disjuncts. -/
theorem conflict443 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : form231 x < 0)
    (h7 : form1340 x ≤ 0)
    (h8 : form1401 x ≤ 0)
    (h9 : 0 ≤ form1551 x)
    : False := by
  unfold form731 form729 form719 form717 form524 form522 form231 form1340 form1401 form1551 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 444 would falsify these necessary sign disjuncts. -/
theorem conflict444 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : form1356 x ≤ 0)
    (h7 : form1401 x ≤ 0)
    (h8 : 0 ≤ form1612 x)
    (h9 : form1692 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form524 form522 form1356 form1401 form1612 form1692 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 445 would falsify these necessary sign disjuncts. -/
theorem conflict445 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form246 x)
    (h5 : form793 x ≤ 0)
    (h6 : 0 ≤ form1066 x)
    (h7 : form1356 x ≤ 0)
    (h8 : form1401 x ≤ 0)
    (h9 : 0 ≤ form1504 x)
    : False := by
  unfold form731 form729 form719 form717 form246 form793 form1066 form1356 form1401 form1504 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 446 would falsify these necessary sign disjuncts. -/
theorem conflict446 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form689 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form519 x)
    (h5 : 0 < form463 x)
    (h6 : form115 x < 0)
    (h7 : form78 x < 0)
    (h8 : form62 x < 0)
    (h9 : form1120 x ≤ 0)
    : False := by
  unfold form719 form689 form524 form522 form519 form463 form115 form78 form62 form1120 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 447 would falsify these necessary sign disjuncts. -/
theorem conflict447 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form689 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form519 x)
    (h5 : 0 < form246 x)
    (h6 : form115 x < 0)
    (h7 : form78 x < 0)
    (h8 : form62 x < 0)
    (h9 : form1645 x ≤ 0)
    : False := by
  unfold form719 form689 form524 form522 form519 form246 form115 form78 form62 form1645 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 448 would falsify these necessary sign disjuncts. -/
theorem conflict448 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form689 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form515 x)
    (h4 : 0 < form246 x)
    (h5 : form78 x < 0)
    (h6 : form62 x < 0)
    (h7 : 0 ≤ form1060 x)
    (h8 : form1148 x ≤ 0)
    (h9 : form1733 x ≤ 0)
    : False := by
  unfold form719 form689 form524 form515 form246 form78 form62 form1060 form1148 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 449 would falsify these necessary sign disjuncts. -/
theorem conflict449 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form689 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form515 x)
    (h4 : 0 < form246 x)
    (h5 : form78 x < 0)
    (h6 : form62 x < 0)
    (h7 : 0 ≤ form1060 x)
    (h8 : form1172 x ≤ 0)
    (h9 : form1733 x ≤ 0)
    : False := by
  unfold form719 form689 form524 form515 form246 form78 form62 form1060 form1172 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 450 would falsify these necessary sign disjuncts. -/
theorem conflict450 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form689 x)
    (h2 : 0 < form519 x)
    (h3 : 0 < form515 x)
    (h4 : form464 x < 0)
    (h5 : 0 < form246 x)
    (h6 : form132 x < 0)
    (h7 : form115 x < 0)
    (h8 : form62 x < 0)
    (h9 : 0 ≤ form1681 x)
    : False := by
  unfold form719 form689 form519 form515 form464 form246 form132 form115 form62 form1681 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 451 would falsify these necessary sign disjuncts. -/
theorem conflict451 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form624 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form519 x)
    (h4 : 0 < form515 x)
    (h5 : 0 < form429 x)
    (h6 : 0 < form246 x)
    (h7 : form132 x < 0)
    (h8 : form115 x < 0)
    (h9 : form1074 x ≤ 0)
    : False := by
  unfold form719 form624 form522 form519 form515 form429 form246 form132 form115 form1074 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 452 would falsify these necessary sign disjuncts. -/
theorem conflict452 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form524 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form515 x)
    (h4 : 0 < form246 x)
    (h5 : 0 < form179 x)
    (h6 : form80 x < 0)
    (h7 : form1044 x ≤ 0)
    (h8 : 0 ≤ form1092 x)
    (h9 : form1733 x ≤ 0)
    : False := by
  unfold form719 form524 form522 form515 form246 form179 form80 form1044 form1092 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 453 would falsify these necessary sign disjuncts. -/
theorem conflict453 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form524 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form463 x)
    (h4 : 0 < form129 x)
    (h5 : 0 < form41 x)
    (h6 : 0 ≤ form1306 x)
    (h7 : form1364 x ≤ 0)
    (h8 : form1372 x ≤ 0)
    (h9 : 0 ≤ form1732 x)
    : False := by
  unfold form719 form524 form522 form463 form129 form41 form1306 form1364 form1372 form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 3 * h1 + 2 * h2 + 3 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 2 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 454 would falsify these necessary sign disjuncts. -/
theorem conflict454 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form522 x)
    (h2 : 0 < form519 x)
    (h3 : 0 < form515 x)
    (h4 : form464 x < 0)
    (h5 : 0 < form463 x)
    (h6 : 0 < form246 x)
    (h7 : form132 x < 0)
    (h8 : form115 x < 0)
    (h9 : 0 ≤ form1770 x)
    : False := by
  unfold form719 form522 form519 form515 form464 form463 form246 form132 form115 form1770 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 455 would falsify these necessary sign disjuncts. -/
theorem conflict455 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form515 x)
    (h2 : 0 < form510 x)
    (h3 : 0 ≤ form867 x)
    (h4 : 0 ≤ form902 x)
    (h5 : 0 ≤ form1340 x)
    (h6 : form1370 x ≤ 0)
    (h7 : 0 ≤ form1578 x)
    (h8 : form1604 x ≤ 0)
    (h9 : 0 ≤ form1626 x)
    : False := by
  unfold form719 form515 form510 form867 form902 form1340 form1370 form1578 form1604 form1626 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 456 would falsify these necessary sign disjuncts. -/
theorem conflict456 (x : Fin 35 → ℝ)
    (h0 : 0 < form689 x)
    (h1 : 0 < form624 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form519 x)
    (h5 : 0 < form463 x)
    (h6 : 0 < form429 x)
    (h7 : form62 x < 0)
    (h8 : 0 < form41 x)
    (h9 : form1223 x ≤ 0)
    : False := by
  unfold form689 form624 form524 form522 form519 form463 form429 form62 form41 form1223 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 457 would falsify these necessary sign disjuncts. -/
theorem conflict457 (x : Fin 35 → ℝ)
    (h0 : 0 < form689 x)
    (h1 : 0 < form524 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form463 x)
    (h4 : form404 x < 0)
    (h5 : form78 x < 0)
    (h6 : form62 x < 0)
    (h7 : 0 ≤ form1704 x)
    (h8 : form1733 x ≤ 0)
    (h9 : 0 ≤ form1812 x)
    : False := by
  unfold form689 form524 form522 form463 form404 form78 form62 form1704 form1733 form1812 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 458 would falsify these necessary sign disjuncts. -/
theorem conflict458 (x : Fin 35 → ℝ)
    (h0 : 0 < form624 x)
    (h1 : 0 < form620 x)
    (h2 : 0 < form615 x)
    (h3 : 0 < form519 x)
    (h4 : 0 < form515 x)
    (h5 : 0 < form510 x)
    (h6 : 0 < form429 x)
    (h7 : 0 < form246 x)
    (h8 : 0 < form41 x)
    (h9 : form1516 x ≤ 0)
    : False := by
  unfold form624 form620 form615 form519 form515 form510 form429 form246 form41 form1516 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 459 would falsify these necessary sign disjuncts. -/
theorem conflict459 (x : Fin 35 → ℝ)
    (h0 : 0 < form624 x)
    (h1 : 0 < form524 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form519 x)
    (h4 : 0 < form463 x)
    (h5 : 0 < form429 x)
    (h6 : form115 x < 0)
    (h7 : form62 x < 0)
    (h8 : 0 < form41 x)
    (h9 : form1041 x ≤ 0)
    : False := by
  unfold form624 form524 form522 form519 form463 form429 form115 form62 form41 form1041 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 460 would falsify these necessary sign disjuncts. -/
theorem conflict460 (x : Fin 35 → ℝ)
    (h0 : 0 < form524 x)
    (h1 : 0 < form522 x)
    (h2 : 0 < form519 x)
    (h3 : 0 < form515 x)
    (h4 : 0 < form463 x)
    (h5 : 0 < form429 x)
    (h6 : 0 < form246 x)
    (h7 : 0 < form179 x)
    (h8 : 0 < form175 x)
    (h9 : form1406 x ≤ 0)
    : False := by
  unfold form524 form522 form519 form515 form463 form429 form246 form179 form175 form1406 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 461 would falsify these necessary sign disjuncts. -/
theorem conflict461 (x : Fin 35 → ℝ)
    (h0 : 0 < form524 x)
    (h1 : 0 < form522 x)
    (h2 : 0 < form515 x)
    (h3 : 0 < form429 x)
    (h4 : form404 x < 0)
    (h5 : 0 < form246 x)
    (h6 : form132 x < 0)
    (h7 : 0 ≤ form1362 x)
    (h8 : 0 ≤ form1704 x)
    (h9 : form1733 x ≤ 0)
    : False := by
  unfold form524 form522 form515 form429 form404 form246 form132 form1362 form1704 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 462 would falsify these necessary sign disjuncts. -/
theorem conflict462 (x : Fin 35 → ℝ)
    (h0 : 0 < form524 x)
    (h1 : 0 < form522 x)
    (h2 : form464 x < 0)
    (h3 : 0 < form463 x)
    (h4 : 0 < form429 x)
    (h5 : 0 < form179 x)
    (h6 : form62 x < 0)
    (h7 : 0 < form41 x)
    (h8 : form1028 x ≤ 0)
    (h9 : 0 ≤ form1100 x)
    : False := by
  unfold form524 form522 form464 form463 form429 form179 form62 form41 form1028 form1100 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 463 would falsify these necessary sign disjuncts. -/
theorem conflict463 (x : Fin 35 → ℝ)
    (h0 : 0 < form524 x)
    (h1 : 0 < form522 x)
    (h2 : 0 < form463 x)
    (h3 : 0 < form429 x)
    (h4 : 0 < form179 x)
    (h5 : 0 < form129 x)
    (h6 : form62 x < 0)
    (h7 : 0 < form41 x)
    (h8 : form1444 x ≤ 0)
    (h9 : 0 ≤ form1578 x)
    : False := by
  unfold form524 form522 form463 form429 form179 form129 form62 form41 form1444 form1578 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 464 would falsify these necessary sign disjuncts. -/
theorem conflict464 (x : Fin 35 → ℝ)
    (h0 : 0 < form519 x)
    (h1 : 0 < form515 x)
    (h2 : 0 < form429 x)
    (h3 : 0 < form246 x)
    (h4 : 0 < form41 x)
    (h5 : 0 ≤ form1356 x)
    (h6 : 0 ≤ form1504 x)
    (h7 : form1612 x ≤ 0)
    (h8 : form1660 x ≤ 0)
    (h9 : form1734 x ≤ 0)
    : False := by
  unfold form519 form515 form429 form246 form41 form1356 form1504 form1612 form1660 form1734 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 465 would falsify these necessary sign disjuncts. -/
theorem conflict465 (x : Fin 35 → ℝ)
    (h0 : form132 x < 0)
    (h1 : 0 < form131 x)
    (h2 : form78 x < 0)
    (h3 : 0 < form41 x)
    (h4 : 0 < form18 x)
    (h5 : form1068 x ≤ 0)
    (h6 : 0 ≤ form1108 x)
    (h7 : 0 ≤ form1183 x)
    (h8 : form1486 x ≤ 0)
    (h9 : form1578 x ≤ 0)
    : False := by
  unfold form132 form131 form78 form41 form18 form1068 form1108 form1183 form1486 form1578 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 466 would falsify these necessary sign disjuncts. -/
theorem conflict466 (x : Fin 35 → ℝ)
    (h0 : form1734 x < 0)
    (h1 : 0 < form524 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form429 x)
    (h4 : form62 x < 0)
    (h5 : 0 < form41 x)
    (h6 : 0 ≤ form996 x)
    (h7 : form1401 x ≤ 0)
    (h8 : form1486 x ≤ 0)
    (h9 : 0 ≤ form1612 x)
    (h10 : 0 ≤ form1732 x)
    : False := by
  unfold form1734 form524 form522 form429 form62 form41 form996 form1401 form1486 form1612 form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 467 would falsify these necessary sign disjuncts. -/
theorem conflict467 (x : Fin 35 → ℝ)
    (h0 : 0 < form1732 x)
    (h1 : form1596 x < 0)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form515 x)
    (h5 : 0 < form463 x)
    (h6 : 0 < form429 x)
    (h7 : 0 < form246 x)
    (h8 : 0 < form179 x)
    (h9 : 0 ≤ form1704 x)
    (h10 : form1733 x ≤ 0)
    : False := by
  unfold form1732 form1596 form524 form522 form515 form463 form429 form246 form179 form1704 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 468 would falsify these necessary sign disjuncts. -/
theorem conflict468 (x : Fin 35 → ℝ)
    (h0 : 0 < form1732 x)
    (h1 : form955 x < 0)
    (h2 : form793 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form689 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form246 x)
    (h8 : form1401 x ≤ 0)
    (h9 : 0 ≤ form1504 x)
    (h10 : form1733 x ≤ 0)
    : False := by
  unfold form1732 form955 form793 form731 form719 form689 form515 form246 form1401 form1504 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 469 would falsify these necessary sign disjuncts. -/
theorem conflict469 (x : Fin 35 → ℝ)
    (h0 : 0 < form1732 x)
    (h1 : form955 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form689 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form246 x)
    (h7 : form793 x ≤ 0)
    (h8 : form1401 x ≤ 0)
    (h9 : 0 ≤ form1504 x)
    (h10 : form1733 x ≤ 0)
    : False := by
  unfold form1732 form955 form731 form719 form689 form515 form246 form793 form1401 form1504 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 470 would falsify these necessary sign disjuncts. -/
theorem conflict470 (x : Fin 35 → ℝ)
    (h0 : 0 < form1732 x)
    (h1 : 0 < form524 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form515 x)
    (h4 : 0 < form463 x)
    (h5 : 0 < form429 x)
    (h6 : 0 < form246 x)
    (h7 : 0 < form179 x)
    (h8 : form1596 x ≤ 0)
    (h9 : 0 ≤ form1704 x)
    (h10 : form1733 x ≤ 0)
    : False := by
  unfold form1732 form524 form522 form515 form463 form429 form246 form179 form1596 form1704 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 471 would falsify these necessary sign disjuncts. -/
theorem conflict471 (x : Fin 35 → ℝ)
    (h0 : form1685 x < 0)
    (h1 : form808 x < 0)
    (h2 : 0 < form524 x)
    (h3 : 0 < form515 x)
    (h4 : 0 < form246 x)
    (h5 : 0 < form179 x)
    (h6 : form1044 x ≤ 0)
    (h7 : 0 ≤ form1065 x)
    (h8 : 0 ≤ form1504 x)
    (h9 : form1578 x ≤ 0)
    (h10 : form1733 x ≤ 0)
    : False := by
  unfold form1685 form808 form524 form515 form246 form179 form1044 form1065 form1504 form1578 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 472 would falsify these necessary sign disjuncts. -/
theorem conflict472 (x : Fin 35 → ℝ)
    (h0 : 0 < form1577 x)
    (h1 : form1330 x < 0)
    (h2 : 0 < form429 x)
    (h3 : form132 x < 0)
    (h4 : form62 x < 0)
    (h5 : 0 < form20 x)
    (h6 : 0 ≤ form956 x)
    (h7 : 0 ≤ form1044 x)
    (h8 : 0 ≤ form1207 x)
    (h9 : form1340 x ≤ 0)
    (h10 : form1480 x ≤ 0)
    : False := by
  unfold form1577 form1330 form429 form132 form62 form20 form956 form1044 form1207 form1340 form1480 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 3 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 473 would falsify these necessary sign disjuncts. -/
theorem conflict473 (x : Fin 35 → ℝ)
    (h0 : 0 < form1577 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form515 x)
    (h5 : 0 < form429 x)
    (h6 : 0 < form246 x)
    (h7 : 0 ≤ form1378 x)
    (h8 : form1542 x ≤ 0)
    (h9 : form1578 x ≤ 0)
    (h10 : form1733 x ≤ 0)
    : False := by
  unfold form1577 form731 form719 form524 form515 form429 form246 form1378 form1542 form1578 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 474 would falsify these necessary sign disjuncts. -/
theorem conflict474 (x : Fin 35 → ℝ)
    (h0 : 0 < form1577 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form246 x)
    (h5 : 0 < form179 x)
    (h6 : 0 < form175 x)
    (h7 : form62 x < 0)
    (h8 : 0 ≤ form1052 x)
    (h9 : form1356 x ≤ 0)
    (h10 : form1578 x ≤ 0)
    : False := by
  unfold form1577 form731 form719 form524 form246 form179 form175 form62 form1052 form1356 form1578 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 475 would falsify these necessary sign disjuncts. -/
theorem conflict475 (x : Fin 35 → ℝ)
    (h0 : 0 < form1576 x)
    (h1 : form1201 x < 0)
    (h2 : form833 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form524 x)
    (h6 : form62 x < 0)
    (h7 : 0 < form41 x)
    (h8 : 0 ≤ form1401 x)
    (h9 : form1578 x ≤ 0)
    (h10 : 0 ≤ form1676 x)
    : False := by
  unfold form1576 form1201 form833 form731 form719 form524 form62 form41 form1401 form1578 form1676 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 476 would falsify these necessary sign disjuncts. -/
theorem conflict476 (x : Fin 35 → ℝ)
    (h0 : 0 < form1401 x)
    (h1 : 0 < form719 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form515 x)
    (h4 : 0 < form246 x)
    (h5 : 0 < form129 x)
    (h6 : 0 ≤ form1066 x)
    (h7 : form1076 x ≤ 0)
    (h8 : form1486 x ≤ 0)
    (h9 : form1578 x ≤ 0)
    (h10 : form1733 x ≤ 0)
    : False := by
  unfold form1401 form719 form524 form515 form246 form129 form1066 form1076 form1486 form1578 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 2 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 477 would falsify these necessary sign disjuncts. -/
theorem conflict477 (x : Fin 35 → ℝ)
    (h0 : form1378 x < 0)
    (h1 : 0 < form463 x)
    (h2 : form404 x < 0)
    (h3 : 0 < form246 x)
    (h4 : form132 x < 0)
    (h5 : 0 < form41 x)
    (h6 : 0 < form18 x)
    (h7 : 0 ≤ form1124 x)
    (h8 : 0 ≤ form1207 x)
    (h9 : form1356 x ≤ 0)
    (h10 : 0 ≤ form1733 x)
    : False := by
  unfold form1378 form463 form404 form246 form132 form41 form18 form1124 form1207 form1356 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 478 would falsify these necessary sign disjuncts. -/
theorem conflict478 (x : Fin 35 → ℝ)
    (h0 : 0 < form1353 x)
    (h1 : form1201 x < 0)
    (h2 : 0 < form719 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form179 x)
    (h6 : form62 x < 0)
    (h7 : form1028 x ≤ 0)
    (h8 : form1207 x ≤ 0)
    (h9 : form1356 x ≤ 0)
    (h10 : 0 ≤ form1676 x)
    : False := by
  unfold form1353 form1201 form719 form524 form522 form179 form62 form1028 form1207 form1356 form1676 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 479 would falsify these necessary sign disjuncts. -/
theorem conflict479 (x : Fin 35 → ℝ)
    (h0 : form1340 x < 0)
    (h1 : form808 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form246 x)
    (h7 : 0 ≤ form1065 x)
    (h8 : 0 ≤ form1504 x)
    (h9 : form1578 x ≤ 0)
    (h10 : form1733 x ≤ 0)
    : False := by
  unfold form1340 form808 form731 form729 form717 form524 form246 form1065 form1504 form1578 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 480 would falsify these necessary sign disjuncts. -/
theorem conflict480 (x : Fin 35 → ℝ)
    (h0 : 0 < form1240 x)
    (h1 : form1201 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form519 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form429 x)
    (h7 : 0 < form246 x)
    (h8 : 0 ≤ form1401 x)
    (h9 : form1542 x ≤ 0)
    (h10 : form1578 x ≤ 0)
    : False := by
  unfold form1240 form1201 form731 form719 form519 form515 form429 form246 form1401 form1542 form1578 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 481 would falsify these necessary sign disjuncts. -/
theorem conflict481 (x : Fin 35 → ℝ)
    (h0 : form1201 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form246 x)
    (h5 : 0 < form179 x)
    (h6 : form62 x < 0)
    (h7 : 0 ≤ form1060 x)
    (h8 : form1356 x ≤ 0)
    (h9 : 0 ≤ form1401 x)
    (h10 : form1578 x ≤ 0)
    : False := by
  unfold form1201 form731 form719 form524 form246 form179 form62 form1060 form1356 form1401 form1578 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 482 would falsify these necessary sign disjuncts. -/
theorem conflict482 (x : Fin 35 → ℝ)
    (h0 : form1201 x < 0)
    (h1 : 0 < form624 x)
    (h2 : 0 < form519 x)
    (h3 : 0 < form429 x)
    (h4 : 0 < form223 x)
    (h5 : 0 < form175 x)
    (h6 : form62 x < 0)
    (h7 : 0 < form61 x)
    (h8 : 0 < form41 x)
    (h9 : form1332 x ≤ 0)
    (h10 : 0 ≤ form1401 x)
    : False := by
  unfold form1201 form624 form519 form429 form223 form175 form62 form61 form41 form1332 form1401 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 483 would falsify these necessary sign disjuncts. -/
theorem conflict483 (x : Fin 35 → ℝ)
    (h0 : form1159 x < 0)
    (h1 : 0 < form689 x)
    (h2 : 0 < form624 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : form464 x < 0)
    (h6 : 0 < form463 x)
    (h7 : 0 < form429 x)
    (h8 : form78 x < 0)
    (h9 : form62 x < 0)
    (h10 : 0 < form41 x)
    : False := by
  unfold form1159 form689 form624 form524 form522 form464 form463 form429 form78 form62 form41 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 2 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 484 would falsify these necessary sign disjuncts. -/
theorem conflict484 (x : Fin 35 → ℝ)
    (h0 : form1143 x < 0)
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
    : False := by
  unfold form1143 form624 form524 form522 form519 form464 form463 form429 form78 form62 form41 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 485 would falsify these necessary sign disjuncts. -/
theorem conflict485 (x : Fin 35 → ℝ)
    (h0 : form1072 x < 0)
    (h1 : 0 < form624 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form519 x)
    (h4 : form464 x < 0)
    (h5 : 0 < form463 x)
    (h6 : 0 < form429 x)
    (h7 : form115 x < 0)
    (h8 : form78 x < 0)
    (h9 : form62 x < 0)
    (h10 : 0 < form41 x)
    : False := by
  unfold form1072 form624 form522 form519 form464 form463 form429 form115 form78 form62 form41 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 486 would falsify these necessary sign disjuncts. -/
theorem conflict486 (x : Fin 35 → ℝ)
    (h0 : 0 < form1069 x)
    (h1 : 0 < form719 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form515 x)
    (h4 : 0 < form510 x)
    (h5 : 0 < form429 x)
    (h6 : form62 x < 0)
    (h7 : form1108 x ≤ 0)
    (h8 : 0 ≤ form1340 x)
    (h9 : 0 ≤ form1378 x)
    (h10 : form1604 x ≤ 0)
    : False := by
  unfold form1069 form719 form524 form515 form510 form429 form62 form1108 form1340 form1378 form1604 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 487 would falsify these necessary sign disjuncts. -/
theorem conflict487 (x : Fin 35 → ℝ)
    (h0 : 0 < form1066 x)
    (h1 : form883 x < 0)
    (h2 : 0 < form719 x)
    (h3 : form464 x < 0)
    (h4 : 0 < form429 x)
    (h5 : 0 < form246 x)
    (h6 : 0 < form179 x)
    (h7 : form115 x < 0)
    (h8 : 0 ≤ form1065 x)
    (h9 : form1356 x ≤ 0)
    (h10 : 0 ≤ form1704 x)
    : False := by
  unfold form1066 form883 form719 form464 form429 form246 form179 form115 form1065 form1356 form1704 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 488 would falsify these necessary sign disjuncts. -/
theorem conflict488 (x : Fin 35 → ℝ)
    (h0 : 0 < form1066 x)
    (h1 : 0 < form719 x)
    (h2 : form464 x < 0)
    (h3 : 0 < form429 x)
    (h4 : 0 < form246 x)
    (h5 : 0 < form179 x)
    (h6 : form115 x < 0)
    (h7 : form883 x ≤ 0)
    (h8 : 0 ≤ form1065 x)
    (h9 : form1356 x ≤ 0)
    (h10 : 0 ≤ form1704 x)
    : False := by
  unfold form1066 form719 form464 form429 form246 form179 form115 form883 form1065 form1356 form1704 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 489 would falsify these necessary sign disjuncts. -/
theorem conflict489 (x : Fin 35 → ℝ)
    (h0 : form1065 x < 0)
    (h1 : 0 < form902 x)
    (h2 : form793 x < 0)
    (h3 : 0 < form719 x)
    (h4 : 0 < form515 x)
    (h5 : 0 < form510 x)
    (h6 : 0 < form246 x)
    (h7 : 0 ≤ form808 x)
    (h8 : 0 ≤ form1066 x)
    (h9 : form1252 x ≤ 0)
    (h10 : form1733 x ≤ 0)
    : False := by
  unfold form1065 form902 form793 form719 form515 form510 form246 form808 form1066 form1252 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 2 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 490 would falsify these necessary sign disjuncts. -/
theorem conflict490 (x : Fin 35 → ℝ)
    (h0 : form808 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form246 x)
    (h6 : 0 ≤ form1065 x)
    (h7 : form1340 x ≤ 0)
    (h8 : 0 ≤ form1504 x)
    (h9 : form1578 x ≤ 0)
    (h10 : form1733 x ≤ 0)
    : False := by
  unfold form808 form731 form729 form717 form524 form246 form1065 form1340 form1504 form1578 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 491 would falsify these necessary sign disjuncts. -/
theorem conflict491 (x : Fin 35 → ℝ)
    (h0 : form808 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form246 x)
    (h5 : 0 ≤ form978 x)
    (h6 : 0 ≤ form1065 x)
    (h7 : form1356 x ≤ 0)
    (h8 : 0 ≤ form1504 x)
    (h9 : form1578 x ≤ 0)
    (h10 : form1733 x ≤ 0)
    : False := by
  unfold form808 form731 form729 form524 form246 form978 form1065 form1356 form1504 form1578 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 492 would falsify these necessary sign disjuncts. -/
theorem conflict492 (x : Fin 35 → ℝ)
    (h0 : form808 x < 0)
    (h1 : 0 < form524 x)
    (h2 : 0 < form515 x)
    (h3 : 0 < form246 x)
    (h4 : 0 < form179 x)
    (h5 : form1044 x ≤ 0)
    (h6 : 0 ≤ form1065 x)
    (h7 : 0 ≤ form1504 x)
    (h8 : form1578 x ≤ 0)
    (h9 : form1685 x ≤ 0)
    (h10 : form1733 x ≤ 0)
    : False := by
  unfold form808 form524 form515 form246 form179 form1044 form1065 form1504 form1578 form1685 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 493 would falsify these necessary sign disjuncts. -/
theorem conflict493 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form689 x)
    (h2 : 0 < form624 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form519 x)
    (h5 : 0 < form429 x)
    (h6 : 0 < form246 x)
    (h7 : form115 x < 0)
    (h8 : form62 x < 0)
    (h9 : 0 < form41 x)
    (h10 : form1478 x ≤ 0)
    : False := by
  unfold form719 form689 form624 form524 form519 form429 form246 form115 form62 form41 form1478 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 494 would falsify these necessary sign disjuncts. -/
theorem conflict494 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form689 x)
    (h2 : 0 < form624 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form515 x)
    (h5 : 0 < form429 x)
    (h6 : 0 < form246 x)
    (h7 : form62 x < 0)
    (h8 : 0 ≤ form1378 x)
    (h9 : form1494 x ≤ 0)
    (h10 : form1733 x ≤ 0)
    : False := by
  unfold form719 form689 form624 form524 form515 form429 form246 form62 form1378 form1494 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 2 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 495 would falsify these necessary sign disjuncts. -/
theorem conflict495 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form689 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form519 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form463 x)
    (h7 : 0 < form246 x)
    (h8 : form132 x < 0)
    (h9 : form62 x < 0)
    (h10 : form1177 x ≤ 0)
    : False := by
  unfold form719 form689 form524 form522 form519 form515 form463 form246 form132 form62 form1177 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 496 would falsify these necessary sign disjuncts. -/
theorem conflict496 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form624 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form519 x)
    (h4 : 0 < form515 x)
    (h5 : 0 < form463 x)
    (h6 : 0 < form429 x)
    (h7 : 0 < form246 x)
    (h8 : form132 x < 0)
    (h9 : form115 x < 0)
    (h10 : form1082 x ≤ 0)
    : False := by
  unfold form719 form624 form522 form519 form515 form463 form429 form246 form132 form115 form1082 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 497 would falsify these necessary sign disjuncts. -/
theorem conflict497 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form524 x)
    (h2 : form464 x < 0)
    (h3 : 0 < form429 x)
    (h4 : 0 < form246 x)
    (h5 : 0 < form179 x)
    (h6 : form115 x < 0)
    (h7 : form62 x < 0)
    (h8 : form1036 x ≤ 0)
    (h9 : 0 ≤ form1066 x)
    (h10 : 0 ≤ form1076 x)
    : False := by
  unfold form719 form524 form464 form429 form246 form179 form115 form62 form1036 form1066 form1076 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 498 would falsify these necessary sign disjuncts. -/
theorem conflict498 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form524 x)
    (h2 : 0 < form429 x)
    (h3 : 0 < form246 x)
    (h4 : 0 < form179 x)
    (h5 : form115 x < 0)
    (h6 : 0 < form111 x)
    (h7 : form62 x < 0)
    (h8 : form1028 x ≤ 0)
    (h9 : 0 ≤ form1066 x)
    (h10 : form1486 x ≤ 0)
    : False := by
  unfold form719 form524 form429 form246 form179 form115 form111 form62 form1028 form1066 form1486 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 499 would falsify these necessary sign disjuncts. -/
theorem conflict499 (x : Fin 35 → ℝ)
    (h0 : 0 < form689 x)
    (h1 : 0 < form624 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : form464 x < 0)
    (h5 : 0 < form463 x)
    (h6 : 0 < form429 x)
    (h7 : form78 x < 0)
    (h8 : form62 x < 0)
    (h9 : 0 < form41 x)
    (h10 : form1159 x ≤ 0)
    : False := by
  unfold form689 form624 form524 form522 form464 form463 form429 form78 form62 form41 form1159 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

#print axioms conflict499
end E827Upper.Hard34327199744
