module

public import Proof.HardForms
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace E827Upper.Hard34327199744
set_option maxHeartbeats 0
set_option maxRecDepth 20000

/-- Falsifying clause 600 would falsify these necessary sign disjuncts. -/
theorem conflict600 (x : Fin 35 → ℝ)
    (h0 : 0 < form1732 x)
    (h1 : 0 < form1066 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form246 x)
    (h7 : 0 < form179 x)
    (h8 : form62 x < 0)
    (h9 : form1044 x ≤ 0)
    (h10 : form1065 x ≤ 0)
    (h11 : 0 ≤ form1504 x)
    (h12 : form1580 x ≤ 0)
    (h13 : form1733 x ≤ 0)
    : False := by
  unfold form1732 form1066 form719 form524 form522 form515 form246 form179 form62 form1044 form1065 form1504 form1580 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 6 * h3 + 2 * h4 + 2 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 3 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 601 would falsify these necessary sign disjuncts. -/
theorem conflict601 (x : Fin 35 → ℝ)
    (h0 : 0 < form1732 x)
    (h1 : form924 x < 0)
    (h2 : form793 x < 0)
    (h3 : 0 < form615 x)
    (h4 : 0 < form515 x)
    (h5 : 0 < form510 x)
    (h6 : 0 < form463 x)
    (h7 : 0 < form246 x)
    (h8 : form1068 x ≤ 0)
    (h9 : 0 ≤ form1191 x)
    (h10 : form1486 x ≤ 0)
    (h11 : 0 ≤ form1504 x)
    (h12 : form1578 x ≤ 0)
    (h13 : form1733 x ≤ 0)
    : False := by
  unfold form1732 form924 form793 form615 form515 form510 form463 form246 form1068 form1191 form1486 form1504 form1578 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 4 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 2 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 602 would falsify these necessary sign disjuncts. -/
theorem conflict602 (x : Fin 35 → ℝ)
    (h0 : 0 < form1732 x)
    (h1 : form883 x < 0)
    (h2 : form808 x < 0)
    (h3 : 0 < form524 x)
    (h4 : 0 < form515 x)
    (h5 : 0 < form429 x)
    (h6 : 0 < form246 x)
    (h7 : 0 < form179 x)
    (h8 : 0 < form41 x)
    (h9 : 0 ≤ form1065 x)
    (h10 : form1356 x ≤ 0)
    (h11 : 0 ≤ form1504 x)
    (h12 : form1612 x ≤ 0)
    (h13 : form1733 x ≤ 0)
    : False := by
  unfold form1732 form883 form808 form524 form515 form429 form246 form179 form41 form1065 form1356 form1504 form1612 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 603 would falsify these necessary sign disjuncts. -/
theorem conflict603 (x : Fin 35 → ℝ)
    (h0 : 0 < form1732 x)
    (h1 : form793 x < 0)
    (h2 : 0 < form615 x)
    (h3 : 0 < form515 x)
    (h4 : 0 < form510 x)
    (h5 : 0 < form463 x)
    (h6 : 0 < form246 x)
    (h7 : form924 x ≤ 0)
    (h8 : form1068 x ≤ 0)
    (h9 : 0 ≤ form1191 x)
    (h10 : form1486 x ≤ 0)
    (h11 : 0 ≤ form1504 x)
    (h12 : form1578 x ≤ 0)
    (h13 : form1733 x ≤ 0)
    : False := by
  unfold form1732 form793 form615 form515 form510 form463 form246 form924 form1068 form1191 form1486 form1504 form1578 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 4 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 2 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 604 would falsify these necessary sign disjuncts. -/
theorem conflict604 (x : Fin 35 → ℝ)
    (h0 : 0 < form1577 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form429 x)
    (h5 : 0 < form179 x)
    (h6 : 0 < form110 x)
    (h7 : form62 x < 0)
    (h8 : 0 < form41 x)
    (h9 : 0 < form36 x)
    (h10 : form1332 x ≤ 0)
    (h11 : 0 ≤ form1378 x)
    (h12 : form1578 x ≤ 0)
    (h13 : form1732 x ≤ 0)
    : False := by
  unfold form1577 form731 form719 form524 form429 form179 form110 form62 form41 form36 form1332 form1378 form1578 form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 3 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 605 would falsify these necessary sign disjuncts. -/
theorem conflict605 (x : Fin 35 → ℝ)
    (h0 : form1502 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form689 x)
    (h3 : 0 < form624 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form519 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form463 x)
    (h9 : 0 < form429 x)
    (h10 : 0 < form246 x)
    (h11 : form115 x < 0)
    (h12 : form62 x < 0)
    (h13 : 0 < form41 x)
    : False := by
  unfold form1502 form719 form689 form624 form524 form522 form519 form515 form463 form429 form246 form115 form62 form41 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 606 would falsify these necessary sign disjuncts. -/
theorem conflict606 (x : Fin 35 → ℝ)
    (h0 : 0 < form1436 x)
    (h1 : form1201 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form175 x)
    (h6 : form62 x < 0)
    (h7 : 0 < form41 x)
    (h8 : form1356 x ≤ 0)
    (h9 : 0 ≤ form1401 x)
    (h10 : form1578 x ≤ 0)
    (h11 : form1580 x ≤ 0)
    (h12 : 0 ≤ form1668 x)
    (h13 : 0 ≤ form1732 x)
    : False := by
  unfold form1436 form1201 form731 form719 form524 form175 form62 form41 form1356 form1401 form1578 form1580 form1668 form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 607 would falsify these necessary sign disjuncts. -/
theorem conflict607 (x : Fin 35 → ℝ)
    (h0 : form1397 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form689 x)
    (h3 : 0 < form624 x)
    (h4 : 0 < form620 x)
    (h5 : 0 < form615 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form519 x)
    (h9 : 0 < form429 x)
    (h10 : 0 < form246 x)
    (h11 : form115 x < 0)
    (h12 : form78 x < 0)
    (h13 : form62 x < 0)
    : False := by
  unfold form1397 form719 form689 form624 form620 form615 form524 form522 form519 form429 form246 form115 form78 form62 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 608 would falsify these necessary sign disjuncts. -/
theorem conflict608 (x : Fin 35 → ℝ)
    (h0 : form1389 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form624 x)
    (h3 : 0 < form620 x)
    (h4 : 0 < form615 x)
    (h5 : 0 < form519 x)
    (h6 : form464 x < 0)
    (h7 : 0 < form463 x)
    (h8 : 0 < form429 x)
    (h9 : 0 < form246 x)
    (h10 : 0 < form179 x)
    (h11 : form115 x < 0)
    (h12 : form62 x < 0)
    (h13 : 0 < form41 x)
    : False := by
  unfold form1389 form719 form624 form620 form615 form519 form464 form463 form429 form246 form179 form115 form62 form41 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 609 would falsify these necessary sign disjuncts. -/
theorem conflict609 (x : Fin 35 → ℝ)
    (h0 : form1310 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form689 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form519 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form463 x)
    (h8 : 0 < form429 x)
    (h9 : 0 < form246 x)
    (h10 : 0 < form179 x)
    (h11 : 0 < form175 x)
    (h12 : form62 x < 0)
    (h13 : 0 < form41 x)
    : False := by
  unfold form1310 form719 form689 form524 form522 form519 form515 form463 form429 form246 form179 form175 form62 form41 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 610 would falsify these necessary sign disjuncts. -/
theorem conflict610 (x : Fin 35 → ℝ)
    (h0 : form1301 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form689 x)
    (h3 : 0 < form624 x)
    (h4 : 0 < form620 x)
    (h5 : 0 < form615 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form519 x)
    (h8 : 0 < form429 x)
    (h9 : 0 < form246 x)
    (h10 : form115 x < 0)
    (h11 : form78 x < 0)
    (h12 : form62 x < 0)
    (h13 : 0 < form41 x)
    : False := by
  unfold form1301 form719 form689 form624 form620 form615 form522 form519 form429 form246 form115 form78 form62 form41 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 611 would falsify these necessary sign disjuncts. -/
theorem conflict611 (x : Fin 35 → ℝ)
    (h0 : 0 < form1240 x)
    (h1 : form1201 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form624 x)
    (h5 : 0 < form519 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form429 x)
    (h8 : 0 < form246 x)
    (h9 : form62 x < 0)
    (h10 : 0 ≤ form1401 x)
    (h11 : form1494 x ≤ 0)
    (h12 : form1578 x ≤ 0)
    (h13 : form1732 x ≤ 0)
    : False := by
  unfold form1240 form1201 form731 form719 form624 form519 form515 form429 form246 form62 form1401 form1494 form1578 form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 2 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 2 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 612 would falsify these necessary sign disjuncts. -/
theorem conflict612 (x : Fin 35 → ℝ)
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
    (h10 : form1028 x ≤ 0)
    (h11 : 0 ≤ form1401 x)
    (h12 : form1486 x ≤ 0)
    (h13 : form1578 x ≤ 0)
    : False := by
  unfold form1240 form1201 form731 form719 form524 form429 form179 form129 form62 form41 form1028 form1401 form1486 form1578 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 613 would falsify these necessary sign disjuncts. -/
theorem conflict613 (x : Fin 35 → ℝ)
    (h0 : form1225 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : form62 x < 0)
    (h8 : 0 ≤ form1092 x)
    (h9 : form1340 x ≤ 0)
    (h10 : 0 ≤ form1425 x)
    (h11 : form1578 x ≤ 0)
    (h12 : 0 ≤ form1685 x)
    (h13 : form1733 x ≤ 0)
    : False := by
  unfold form1225 form731 form729 form719 form717 form524 form522 form62 form1092 form1340 form1425 form1578 form1685 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 3 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 2 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 614 would falsify these necessary sign disjuncts. -/
theorem conflict614 (x : Fin 35 → ℝ)
    (h0 : form1225 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : form62 x < 0)
    (h8 : 0 ≤ form1124 x)
    (h9 : form1340 x ≤ 0)
    (h10 : 0 ≤ form1425 x)
    (h11 : form1578 x ≤ 0)
    (h12 : 0 ≤ form1685 x)
    (h13 : form1733 x ≤ 0)
    : False := by
  unfold form1225 form731 form729 form719 form717 form524 form522 form62 form1124 form1340 form1425 form1578 form1685 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 615 would falsify these necessary sign disjuncts. -/
theorem conflict615 (x : Fin 35 → ℝ)
    (h0 : form1201 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form429 x)
    (h6 : 0 < form179 x)
    (h7 : 0 < form129 x)
    (h8 : form62 x < 0)
    (h9 : 0 < form41 x)
    (h10 : form1028 x ≤ 0)
    (h11 : 0 ≤ form1401 x)
    (h12 : form1578 x ≤ 0)
    (h13 : form1684 x ≤ 0)
    : False := by
  unfold form1201 form731 form719 form524 form522 form429 form179 form129 form62 form41 form1028 form1401 form1578 form1684 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 3 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 616 would falsify these necessary sign disjuncts. -/
theorem conflict616 (x : Fin 35 → ℝ)
    (h0 : form1201 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form515 x)
    (h5 : 0 < form246 x)
    (h6 : 0 < form179 x)
    (h7 : form62 x < 0)
    (h8 : 0 ≤ form824 x)
    (h9 : 0 ≤ form1207 x)
    (h10 : 0 ≤ form1401 x)
    (h11 : form1462 x ≤ 0)
    (h12 : form1578 x ≤ 0)
    (h13 : form1596 x ≤ 0)
    : False := by
  unfold form1201 form731 form719 form524 form515 form246 form179 form62 form824 form1207 form1401 form1462 form1578 form1596 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 2 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 2 * h12 + 2 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 617 would falsify these necessary sign disjuncts. -/
theorem conflict617 (x : Fin 35 → ℝ)
    (h0 : form1112 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form689 x)
    (h3 : 0 < form624 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form519 x)
    (h7 : form464 x < 0)
    (h8 : 0 < form463 x)
    (h9 : 0 < form429 x)
    (h10 : form115 x < 0)
    (h11 : form78 x < 0)
    (h12 : form62 x < 0)
    (h13 : 0 < form41 x)
    : False := by
  unfold form1112 form719 form689 form624 form524 form522 form519 form464 form463 form429 form115 form78 form62 form41 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 618 would falsify these necessary sign disjuncts. -/
theorem conflict618 (x : Fin 35 → ℝ)
    (h0 : form1109 x < 0)
    (h1 : 0 < form522 x)
    (h2 : 0 < form505 x)
    (h3 : form464 x < 0)
    (h4 : 0 < form463 x)
    (h5 : 0 < form429 x)
    (h6 : form404 x < 0)
    (h7 : form132 x < 0)
    (h8 : form62 x < 0)
    (h9 : 0 ≤ form1044 x)
    (h10 : 0 ≤ form1068 x)
    (h11 : 0 ≤ form1207 x)
    (h12 : form1356 x ≤ 0)
    (h13 : 0 ≤ form1733 x)
    : False := by
  unfold form1109 form522 form505 form464 form463 form429 form404 form132 form62 form1044 form1068 form1207 form1356 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 619 would falsify these necessary sign disjuncts. -/
theorem conflict619 (x : Fin 35 → ℝ)
    (h0 : form1108 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form515 x)
    (h4 : 0 < form429 x)
    (h5 : form404 x < 0)
    (h6 : 0 < form246 x)
    (h7 : form115 x < 0)
    (h8 : 0 < form6 x)
    (h9 : 0 ≤ form1044 x)
    (h10 : 0 ≤ form1066 x)
    (h11 : form1348 x ≤ 0)
    (h12 : 0 ≤ form1704 x)
    (h13 : form1733 x ≤ 0)
    : False := by
  unfold form1108 form719 form524 form515 form429 form404 form246 form115 form6 form1044 form1066 form1348 form1704 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 3 * h4 + 1 * h5 + 3 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 2 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 620 would falsify these necessary sign disjuncts. -/
theorem conflict620 (x : Fin 35 → ℝ)
    (h0 : form1104 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form689 x)
    (h3 : 0 < form624 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form519 x)
    (h7 : form464 x < 0)
    (h8 : 0 < form463 x)
    (h9 : 0 < form429 x)
    (h10 : form115 x < 0)
    (h11 : form78 x < 0)
    (h12 : form62 x < 0)
    (h13 : 0 < form41 x)
    : False := by
  unfold form1104 form719 form689 form624 form524 form522 form519 form464 form463 form429 form115 form78 form62 form41 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 621 would falsify these necessary sign disjuncts. -/
theorem conflict621 (x : Fin 35 → ℝ)
    (h0 : 0 < form1066 x)
    (h1 : 0 < form1007 x)
    (h2 : 0 < form719 x)
    (h3 : form464 x < 0)
    (h4 : 0 < form429 x)
    (h5 : 0 < form246 x)
    (h6 : form132 x < 0)
    (h7 : form115 x < 0)
    (h8 : 0 ≤ form1065 x)
    (h9 : 0 ≤ form1116 x)
    (h10 : form1330 x ≤ 0)
    (h11 : form1356 x ≤ 0)
    (h12 : 0 ≤ form1704 x)
    (h13 : 0 ≤ form1796 x)
    : False := by
  unfold form1066 form1007 form719 form464 form429 form246 form132 form115 form1065 form1116 form1330 form1356 form1704 form1796 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 3 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 622 would falsify these necessary sign disjuncts. -/
theorem conflict622 (x : Fin 35 → ℝ)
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
    (h10 : form1044 x ≤ 0)
    (h11 : form1580 x ≤ 0)
    (h12 : 0 ≤ form1704 x)
    (h13 : form1733 x ≤ 0)
    : False := by
  unfold form1066 form719 form524 form522 form515 form429 form404 form246 form179 form115 form1044 form1580 form1704 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 5 * h0 + 2 * h1 + 5 * h2 + 2 * h3 + 2 * h4 + 4 * h5 + 3 * h6 + 6 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 4 * h12 + 3 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 623 would falsify these necessary sign disjuncts. -/
theorem conflict623 (x : Fin 35 → ℝ)
    (h0 : form955 x < 0)
    (h1 : form808 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form429 x)
    (h7 : 0 < form179 x)
    (h8 : 0 < form129 x)
    (h9 : form62 x < 0)
    (h10 : 0 < form41 x)
    (h11 : form1401 x ≤ 0)
    (h12 : form1444 x ≤ 0)
    (h13 : 0 ≤ form1612 x)
    : False := by
  unfold form955 form808 form731 form719 form524 form522 form429 form179 form129 form62 form41 form1401 form1444 form1612 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 2 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 624 would falsify these necessary sign disjuncts. -/
theorem conflict624 (x : Fin 35 → ℝ)
    (h0 : form940 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form689 x)
    (h3 : 0 < form615 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form510 x)
    (h7 : 0 < form463 x)
    (h8 : 0 < form429 x)
    (h9 : 0 < form246 x)
    (h10 : form62 x < 0)
    (h11 : 0 < form41 x)
    (h12 : form1068 x ≤ 0)
    (h13 : form1356 x ≤ 0)
    : False := by
  unfold form940 form719 form689 form615 form524 form522 form510 form463 form429 form246 form62 form41 form1068 form1356 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 625 would falsify these necessary sign disjuncts. -/
theorem conflict625 (x : Fin 35 → ℝ)
    (h0 : form883 x < 0)
    (h1 : form867 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form179 x)
    (h8 : form62 x < 0)
    (h9 : 0 ≤ form1551 x)
    (h10 : form1578 x ≤ 0)
    (h11 : form1604 x ≤ 0)
    (h12 : form1733 x ≤ 0)
    (h13 : 0 ≤ form1780 x)
    : False := by
  unfold form883 form867 form731 form729 form717 form524 form522 form179 form62 form1551 form1578 form1604 form1733 form1780 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 4 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 4 * h5 + 2 * h6 + 1 * h7 + 2 * h8 + 2 * h9 + 1 * h10 + 2 * h11 + 3 * h12 + 3 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 626 would falsify these necessary sign disjuncts. -/
theorem conflict626 (x : Fin 35 → ℝ)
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
    (h10 : form115 x < 0)
    (h11 : form62 x < 0)
    (h12 : 0 < form41 x)
    (h13 : form1502 x ≤ 0)
    : False := by
  unfold form719 form689 form624 form524 form522 form519 form515 form463 form429 form246 form115 form62 form41 form1502 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 627 would falsify these necessary sign disjuncts. -/
theorem conflict627 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form689 x)
    (h2 : 0 < form624 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form519 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form429 x)
    (h8 : 0 < form246 x)
    (h9 : form132 x < 0)
    (h10 : form115 x < 0)
    (h11 : form62 x < 0)
    (h12 : 0 < form41 x)
    (h13 : form1105 x ≤ 0)
    : False := by
  unfold form719 form689 form624 form524 form522 form519 form515 form429 form246 form132 form115 form62 form41 form1105 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 628 would falsify these necessary sign disjuncts. -/
theorem conflict628 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form689 x)
    (h2 : 0 < form624 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form519 x)
    (h6 : form464 x < 0)
    (h7 : 0 < form463 x)
    (h8 : 0 < form429 x)
    (h9 : form115 x < 0)
    (h10 : form78 x < 0)
    (h11 : form62 x < 0)
    (h12 : 0 < form41 x)
    (h13 : form1104 x ≤ 0)
    : False := by
  unfold form719 form689 form624 form524 form522 form519 form464 form463 form429 form115 form78 form62 form41 form1104 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 629 would falsify these necessary sign disjuncts. -/
theorem conflict629 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form689 x)
    (h2 : 0 < form624 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form519 x)
    (h6 : form464 x < 0)
    (h7 : 0 < form463 x)
    (h8 : 0 < form429 x)
    (h9 : form115 x < 0)
    (h10 : form78 x < 0)
    (h11 : form62 x < 0)
    (h12 : 0 < form41 x)
    (h13 : form1112 x ≤ 0)
    : False := by
  unfold form719 form689 form624 form524 form522 form519 form464 form463 form429 form115 form78 form62 form41 form1112 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 630 would falsify these necessary sign disjuncts. -/
theorem conflict630 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form689 x)
    (h2 : 0 < form615 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form510 x)
    (h6 : 0 < form463 x)
    (h7 : 0 < form429 x)
    (h8 : 0 < form246 x)
    (h9 : form62 x < 0)
    (h10 : 0 < form41 x)
    (h11 : form940 x ≤ 0)
    (h12 : form1068 x ≤ 0)
    (h13 : form1356 x ≤ 0)
    : False := by
  unfold form719 form689 form615 form524 form522 form510 form463 form429 form246 form62 form41 form940 form1068 form1356 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 631 would falsify these necessary sign disjuncts. -/
theorem conflict631 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form689 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form519 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form463 x)
    (h7 : 0 < form429 x)
    (h8 : 0 < form246 x)
    (h9 : 0 < form179 x)
    (h10 : 0 < form175 x)
    (h11 : form62 x < 0)
    (h12 : 0 < form41 x)
    (h13 : form1310 x ≤ 0)
    : False := by
  unfold form719 form689 form524 form522 form519 form515 form463 form429 form246 form179 form175 form62 form41 form1310 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 2 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 632 would falsify these necessary sign disjuncts. -/
theorem conflict632 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form624 x)
    (h2 : 0 < form620 x)
    (h3 : 0 < form615 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form519 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form510 x)
    (h8 : 0 < form463 x)
    (h9 : 0 < form429 x)
    (h10 : 0 < form246 x)
    (h11 : form115 x < 0)
    (h12 : 0 < form41 x)
    (h13 : form1492 x ≤ 0)
    : False := by
  unfold form719 form624 form620 form615 form522 form519 form515 form510 form463 form429 form246 form115 form41 form1492 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 633 would falsify these necessary sign disjuncts. -/
theorem conflict633 (x : Fin 35 → ℝ)
    (h0 : 0 < form1772 x)
    (h1 : 0 < form1066 x)
    (h2 : form793 x < 0)
    (h3 : 0 < form620 x)
    (h4 : 0 < form615 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form510 x)
    (h7 : 0 < form463 x)
    (h8 : 0 < form246 x)
    (h9 : form62 x < 0)
    (h10 : form1068 x ≤ 0)
    (h11 : 0 ≤ form1191 x)
    (h12 : form1486 x ≤ 0)
    (h13 : form1578 x ≤ 0)
    (h14 : form1733 x ≤ 0)
    : False := by
  unfold form1772 form1066 form793 form620 form615 form515 form510 form463 form246 form62 form1068 form1191 form1486 form1578 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 4 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 634 would falsify these necessary sign disjuncts. -/
theorem conflict634 (x : Fin 35 → ℝ)
    (h0 : form1734 x < 0)
    (h1 : form1733 x < 0)
    (h2 : form1201 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : form62 x < 0)
    (h8 : 0 < form41 x)
    (h9 : form1191 x ≤ 0)
    (h10 : form1340 x ≤ 0)
    (h11 : 0 ≤ form1378 x)
    (h12 : 0 ≤ form1401 x)
    (h13 : form1578 x ≤ 0)
    (h14 : 0 ≤ form1812 x)
    : False := by
  unfold form1734 form1733 form1201 form731 form719 form524 form522 form62 form41 form1191 form1340 form1378 form1401 form1578 form1812 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 2 * h3 + 2 * h4 + 3 * h5 + 1 * h6 + 3 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 2 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 635 would falsify these necessary sign disjuncts. -/
theorem conflict635 (x : Fin 35 → ℝ)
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
    (h12 : form1401 x ≤ 0)
    (h13 : form1484 x ≤ 0)
    (h14 : form1578 x ≤ 0)
    : False := by
  unfold form1734 form1577 form731 form719 form524 form429 form179 form175 form129 form62 form41 form1378 form1401 form1484 form1578 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 3 * h1 + 3 * h2 + 2 * h3 + 3 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 5 * h9 + 3 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 2 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 636 would falsify these necessary sign disjuncts. -/
theorem conflict636 (x : Fin 35 → ℝ)
    (h0 : form1734 x < 0)
    (h1 : form1356 x < 0)
    (h2 : 0 < form1066 x)
    (h3 : 0 < form1044 x)
    (h4 : 0 < form1007 x)
    (h5 : form934 x < 0)
    (h6 : 0 < form522 x)
    (h7 : 0 < form429 x)
    (h8 : form404 x < 0)
    (h9 : 0 < form246 x)
    (h10 : 0 ≤ form1028 x)
    (h11 : 0 ≤ form1065 x)
    (h12 : form1108 x ≤ 0)
    (h13 : form1604 x ≤ 0)
    (h14 : 0 ≤ form1704 x)
    : False := by
  unfold form1734 form1356 form1066 form1044 form1007 form934 form522 form429 form404 form246 form1028 form1065 form1108 form1604 form1704 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 4 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 3 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 3 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 637 would falsify these necessary sign disjuncts. -/
theorem conflict637 (x : Fin 35 → ℝ)
    (h0 : form1734 x < 0)
    (h1 : 0 < form1240 x)
    (h2 : form1201 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form429 x)
    (h7 : 0 < form179 x)
    (h8 : 0 < form175 x)
    (h9 : 0 < form129 x)
    (h10 : form62 x < 0)
    (h11 : 0 < form41 x)
    (h12 : 0 ≤ form1401 x)
    (h13 : form1428 x ≤ 0)
    (h14 : 0 ≤ form1732 x)
    : False := by
  unfold form1734 form1240 form1201 form731 form719 form524 form429 form179 form175 form129 form62 form41 form1401 form1428 form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 3 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 638 would falsify these necessary sign disjuncts. -/
theorem conflict638 (x : Fin 35 → ℝ)
    (h0 : form1734 x < 0)
    (h1 : form1225 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : form62 x < 0)
    (h7 : 0 < form41 x)
    (h8 : form1191 x ≤ 0)
    (h9 : form1340 x ≤ 0)
    (h10 : 0 ≤ form1378 x)
    (h11 : 0 ≤ form1425 x)
    (h12 : form1578 x ≤ 0)
    (h13 : form1733 x ≤ 0)
    (h14 : 0 ≤ form1812 x)
    : False := by
  unfold form1734 form1225 form731 form719 form524 form522 form62 form41 form1191 form1340 form1378 form1425 form1578 form1733 form1812 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 2 * h3 + 3 * h4 + 1 * h5 + 3 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 2 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 639 would falsify these necessary sign disjuncts. -/
theorem conflict639 (x : Fin 35 → ℝ)
    (h0 : 0 < form1733 x)
    (h1 : form1109 x < 0)
    (h2 : 0 < form1047 x)
    (h3 : form920 x < 0)
    (h4 : form879 x < 0)
    (h5 : 0 < form615 x)
    (h6 : 0 < form429 x)
    (h7 : 0 < form131 x)
    (h8 : form79 x < 0)
    (h9 : form62 x < 0)
    (h10 : 0 < form21 x)
    (h11 : 0 ≤ form1068 x)
    (h12 : form1108 x ≤ 0)
    (h13 : 0 ≤ form1504 x)
    (h14 : form1734 x ≤ 0)
    : False := by
  unfold form1733 form1109 form1047 form920 form879 form615 form429 form131 form79 form62 form21 form1068 form1108 form1504 form1734 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 2 * h11 + 2 * h12 + 1 * h13 + 2 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 640 would falsify these necessary sign disjuncts. -/
theorem conflict640 (x : Fin 35 → ℝ)
    (h0 : form1733 x < 0)
    (h1 : 0 < form1372 x)
    (h2 : form940 x < 0)
    (h3 : 0 < form719 x)
    (h4 : 0 < form689 x)
    (h5 : 0 < form615 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form510 x)
    (h10 : 0 < form429 x)
    (h11 : 0 < form246 x)
    (h12 : form78 x < 0)
    (h13 : form62 x < 0)
    (h14 : form1108 x ≤ 0)
    : False := by
  unfold form1733 form1372 form940 form719 form689 form615 form524 form522 form515 form510 form429 form246 form78 form62 form1108 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 3 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 3 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 641 would falsify these necessary sign disjuncts. -/
theorem conflict641 (x : Fin 35 → ℝ)
    (h0 : 0 < form1576 x)
    (h1 : 0 < form1436 x)
    (h2 : form980 x < 0)
    (h3 : 0 < form714 x)
    (h4 : 0 < form515 x)
    (h5 : 0 < form246 x)
    (h6 : form78 x < 0)
    (h7 : form1044 x ≤ 0)
    (h8 : form1191 x ≤ 0)
    (h9 : form1378 x ≤ 0)
    (h10 : 0 ≤ form1401 x)
    (h11 : form1578 x ≤ 0)
    (h12 : form1580 x ≤ 0)
    (h13 : 0 ≤ form1676 x)
    (h14 : 0 ≤ form1732 x)
    : False := by
  unfold form1576 form1436 form980 form714 form515 form246 form78 form1044 form1191 form1378 form1401 form1578 form1580 form1676 form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 642 would falsify these necessary sign disjuncts. -/
theorem conflict642 (x : Fin 35 → ℝ)
    (h0 : form1549 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form689 x)
    (h3 : 0 < form624 x)
    (h4 : 0 < form620 x)
    (h5 : 0 < form615 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form519 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form510 x)
    (h10 : 0 < form504 x)
    (h11 : 0 < form463 x)
    (h12 : 0 < form429 x)
    (h13 : 0 < form246 x)
    (h14 : form62 x < 0)
    : False := by
  unfold form1549 form719 form689 form624 form620 form615 form522 form519 form515 form510 form504 form463 form429 form246 form62 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 2 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 643 would falsify these necessary sign disjuncts. -/
theorem conflict643 (x : Fin 35 → ℝ)
    (h0 : form1378 x < 0)
    (h1 : 0 < form1128 x)
    (h2 : form955 x < 0)
    (h3 : form808 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form463 x)
    (h6 : 0 < form429 x)
    (h7 : 0 < form246 x)
    (h8 : 0 < form179 x)
    (h9 : 0 < form111 x)
    (h10 : form62 x < 0)
    (h11 : 0 < form41 x)
    (h12 : form1028 x ≤ 0)
    (h13 : 0 ≤ form1124 x)
    (h14 : 0 ≤ form1733 x)
    : False := by
  unfold form1378 form1128 form955 form808 form731 form463 form429 form246 form179 form111 form62 form41 form1028 form1124 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 644 would falsify these necessary sign disjuncts. -/
theorem conflict644 (x : Fin 35 → ℝ)
    (h0 : 0 < form1356 x)
    (h1 : 0 < form689 x)
    (h2 : 0 < form620 x)
    (h3 : 0 < form615 x)
    (h4 : 0 < form515 x)
    (h5 : 0 < form510 x)
    (h6 : 0 < form429 x)
    (h7 : 0 < form246 x)
    (h8 : form78 x < 0)
    (h9 : form62 x < 0)
    (h10 : 0 < form41 x)
    (h11 : 0 < form39 x)
    (h12 : form1348 x ≤ 0)
    (h13 : 0 ≤ form1480 x)
    (h14 : form1734 x ≤ 0)
    : False := by
  unfold form1356 form689 form620 form615 form515 form510 form429 form246 form78 form62 form41 form39 form1348 form1480 form1734 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 645 would falsify these necessary sign disjuncts. -/
theorem conflict645 (x : Fin 35 → ℝ)
    (h0 : form1318 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form689 x)
    (h3 : 0 < form624 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form519 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form463 x)
    (h9 : 0 < form429 x)
    (h10 : 0 < form246 x)
    (h11 : 0 < form179 x)
    (h12 : form115 x < 0)
    (h13 : form62 x < 0)
    (h14 : 0 < form41 x)
    : False := by
  unfold form1318 form719 form689 form624 form524 form522 form519 form515 form463 form429 form246 form179 form115 form62 form41 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 2 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 2 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 646 would falsify these necessary sign disjuncts. -/
theorem conflict646 (x : Fin 35 → ℝ)
    (h0 : form1285 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form689 x)
    (h3 : 0 < form624 x)
    (h4 : 0 < form620 x)
    (h5 : 0 < form615 x)
    (h6 : 0 < form524 x)
    (h7 : form464 x < 0)
    (h8 : 0 < form463 x)
    (h9 : 0 < form429 x)
    (h10 : 0 < form246 x)
    (h11 : 0 < form179 x)
    (h12 : 0 < form175 x)
    (h13 : form62 x < 0)
    (h14 : 0 < form41 x)
    : False := by
  unfold form1285 form719 form689 form624 form620 form615 form524 form464 form463 form429 form246 form179 form175 form62 form41 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 2 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 647 would falsify these necessary sign disjuncts. -/
theorem conflict647 (x : Fin 35 → ℝ)
    (h0 : 0 < form1240 x)
    (h1 : form1201 x < 0)
    (h2 : form1037 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form429 x)
    (h8 : 0 < form179 x)
    (h9 : 0 < form105 x)
    (h10 : form62 x < 0)
    (h11 : 0 < form41 x)
    (h12 : 0 ≤ form1401 x)
    (h13 : form1578 x ≤ 0)
    (h14 : form1580 x ≤ 0)
    : False := by
  unfold form1240 form1201 form1037 form731 form719 form524 form522 form429 form179 form105 form62 form41 form1401 form1578 form1580 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 3 * h10 + 1 * h11 + 2 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 648 would falsify these necessary sign disjuncts. -/
theorem conflict648 (x : Fin 35 → ℝ)
    (h0 : form1225 x < 0)
    (h1 : 0 < form1030 x)
    (h2 : form955 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form429 x)
    (h8 : 0 ≤ form924 x)
    (h9 : 0 ≤ form1207 x)
    (h10 : 0 ≤ form1340 x)
    (h11 : 0 ≤ form1378 x)
    (h12 : 0 ≤ form1425 x)
    (h13 : form1578 x ≤ 0)
    (h14 : form1660 x ≤ 0)
    : False := by
  unfold form1225 form1030 form955 form731 form719 form522 form515 form429 form924 form1207 form1340 form1378 form1425 form1578 form1660 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 2 * h2 + 4 * h3 + 3 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 2 * h13 + 2 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 649 would falsify these necessary sign disjuncts. -/
theorem conflict649 (x : Fin 35 → ℝ)
    (h0 : form1225 x < 0)
    (h1 : 0 < form1024 x)
    (h2 : form955 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form463 x)
    (h7 : 0 < form429 x)
    (h8 : form62 x < 0)
    (h9 : form1028 x ≤ 0)
    (h10 : form1207 x ≤ 0)
    (h11 : 0 ≤ form1425 x)
    (h12 : 0 ≤ form1449 x)
    (h13 : form1578 x ≤ 0)
    (h14 : 0 ≤ form1596 x)
    : False := by
  unfold form1225 form1024 form955 form731 form719 form524 form463 form429 form62 form1028 form1207 form1425 form1449 form1578 form1596 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 3 * h0 + 2 * h1 + 1 * h2 + 4 * h3 + 2 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 3 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 2 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 650 would falsify these necessary sign disjuncts. -/
theorem conflict650 (x : Fin 35 → ℝ)
    (h0 : form1225 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form524 x)
    (h6 : form62 x < 0)
    (h7 : 0 < form18 x)
    (h8 : 0 ≤ form1207 x)
    (h9 : form1340 x ≤ 0)
    (h10 : 0 ≤ form1378 x)
    (h11 : 0 ≤ form1425 x)
    (h12 : form1578 x ≤ 0)
    (h13 : form1652 x ≤ 0)
    (h14 : form1733 x ≤ 0)
    : False := by
  unfold form1225 form731 form729 form719 form717 form524 form62 form18 form1207 form1340 form1378 form1425 form1578 form1652 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 3 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 4 * h5 + 2 * h6 + 2 * h7 + 1 * h8 + 2 * h9 + 2 * h10 + 2 * h11 + 2 * h12 + 1 * h13 + 2 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 651 would falsify these necessary sign disjuncts. -/
theorem conflict651 (x : Fin 35 → ℝ)
    (h0 : form1201 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form624 x)
    (h4 : 0 < form620 x)
    (h5 : 0 < form615 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form510 x)
    (h8 : 0 < form429 x)
    (h9 : form62 x < 0)
    (h10 : 0 < form41 x)
    (h11 : 0 ≤ form1207 x)
    (h12 : form1231 x ≤ 0)
    (h13 : 0 ≤ form1401 x)
    (h14 : form1578 x ≤ 0)
    : False := by
  unfold form1201 form731 form719 form624 form620 form615 form524 form510 form429 form62 form41 form1207 form1231 form1401 form1578 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 3 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 652 would falsify these necessary sign disjuncts. -/
theorem conflict652 (x : Fin 35 → ℝ)
    (h0 : form1201 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form179 x)
    (h6 : form62 x < 0)
    (h7 : 0 < form41 x)
    (h8 : form1028 x ≤ 0)
    (h9 : form1207 x ≤ 0)
    (h10 : form1356 x ≤ 0)
    (h11 : 0 ≤ form1401 x)
    (h12 : 0 ≤ form1449 x)
    (h13 : form1578 x ≤ 0)
    (h14 : 0 ≤ form1676 x)
    : False := by
  unfold form1201 form731 form719 form524 form522 form179 form62 form41 form1028 form1207 form1356 form1401 form1449 form1578 form1676 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 3 * h0 + 3 * h1 + 2 * h2 + 3 * h3 + 1 * h4 + 1 * h5 + 4 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 2 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 653 would falsify these necessary sign disjuncts. -/
theorem conflict653 (x : Fin 35 → ℝ)
    (h0 : form1201 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form515 x)
    (h5 : 0 < form246 x)
    (h6 : 0 < form179 x)
    (h7 : form62 x < 0)
    (h8 : 0 < form41 x)
    (h9 : 0 ≤ form824 x)
    (h10 : 0 ≤ form1044 x)
    (h11 : 0 ≤ form1207 x)
    (h12 : 0 ≤ form1401 x)
    (h13 : form1578 x ≤ 0)
    (h14 : form1596 x ≤ 0)
    : False := by
  unfold form1201 form731 form719 form524 form515 form246 form179 form62 form41 form824 form1044 form1207 form1401 form1578 form1596 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 3 * h0 + 3 * h1 + 2 * h2 + 2 * h3 + 1 * h4 + 2 * h5 + 2 * h6 + 3 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 4 * h12 + 3 * h13 + 3 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 654 would falsify these necessary sign disjuncts. -/
theorem conflict654 (x : Fin 35 → ℝ)
    (h0 : form1201 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form429 x)
    (h5 : 0 < form179 x)
    (h6 : 0 < form129 x)
    (h7 : form62 x < 0)
    (h8 : 0 < form41 x)
    (h9 : form1028 x ≤ 0)
    (h10 : 0 ≤ form1378 x)
    (h11 : 0 ≤ form1401 x)
    (h12 : form1486 x ≤ 0)
    (h13 : form1578 x ≤ 0)
    (h14 : form1732 x ≤ 0)
    : False := by
  unfold form1201 form731 form719 form524 form429 form179 form129 form62 form41 form1028 form1378 form1401 form1486 form1578 form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 655 would falsify these necessary sign disjuncts. -/
theorem conflict655 (x : Fin 35 → ℝ)
    (h0 : form1201 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form429 x)
    (h5 : 0 < form179 x)
    (h6 : 0 < form129 x)
    (h7 : form62 x < 0)
    (h8 : 0 < form41 x)
    (h9 : form1028 x ≤ 0)
    (h10 : 0 ≤ form1378 x)
    (h11 : 0 ≤ form1401 x)
    (h12 : form1578 x ≤ 0)
    (h13 : form1580 x ≤ 0)
    (h14 : form1732 x ≤ 0)
    : False := by
  unfold form1201 form731 form719 form524 form429 form179 form129 form62 form41 form1028 form1378 form1401 form1578 form1580 form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 3 * h0 + 3 * h1 + 2 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 4 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 3 * h11 + 2 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 656 would falsify these necessary sign disjuncts. -/
theorem conflict656 (x : Fin 35 → ℝ)
    (h0 : 0 < form1078 x)
    (h1 : 0 < form719 x)
    (h2 : 0 < form615 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form510 x)
    (h6 : 0 < form429 x)
    (h7 : 0 < form179 x)
    (h8 : form62 x < 0)
    (h9 : 0 < form41 x)
    (h10 : form1036 x ≤ 0)
    (h11 : 0 ≤ form1076 x)
    (h12 : form1191 x ≤ 0)
    (h13 : form1401 x ≤ 0)
    (h14 : 0 ≤ form1578 x)
    : False := by
  unfold form1078 form719 form615 form524 form522 form510 form429 form179 form62 form41 form1036 form1076 form1191 form1401 form1578 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 2 * h2 + 2 * h3 + 3 * h4 + 2 * h5 + 3 * h6 + 3 * h7 + 3 * h8 + 1 * h9 + 3 * h10 + 1 * h11 + 2 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 657 would falsify these necessary sign disjuncts. -/
theorem conflict657 (x : Fin 35 → ℝ)
    (h0 : form1065 x < 0)
    (h1 : 0 < form1029 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form510 x)
    (h7 : 0 < form246 x)
    (h8 : form62 x < 0)
    (h9 : form1028 x ≤ 0)
    (h10 : 0 ≤ form1066 x)
    (h11 : form1076 x ≤ 0)
    (h12 : form1207 x ≤ 0)
    (h13 : 0 ≤ form1449 x)
    (h14 : form1733 x ≤ 0)
    : False := by
  unfold form1065 form1029 form719 form524 form522 form515 form510 form246 form62 form1028 form1066 form1076 form1207 form1449 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 3 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 658 would falsify these necessary sign disjuncts. -/
theorem conflict658 (x : Fin 35 → ℝ)
    (h0 : form955 x < 0)
    (h1 : form808 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form429 x)
    (h7 : 0 < form179 x)
    (h8 : 0 < form129 x)
    (h9 : form62 x < 0)
    (h10 : 0 < form41 x)
    (h11 : form1401 x ≤ 0)
    (h12 : form1532 x ≤ 0)
    (h13 : form1578 x ≤ 0)
    (h14 : 0 ≤ form1612 x)
    : False := by
  unfold form955 form808 form731 form719 form524 form522 form429 form179 form129 form62 form41 form1401 form1532 form1578 form1612 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 6 * h1 + 4 * h2 + 2 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 4 * h9 + 2 * h10 + 2 * h11 + 1 * h12 + 2 * h13 + 4 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 659 would falsify these necessary sign disjuncts. -/
theorem conflict659 (x : Fin 35 → ℝ)
    (h0 : 0 < form909 x)
    (h1 : 0 < form734 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form689 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : form464 x < 0)
    (h8 : 0 < form429 x)
    (h9 : 0 < form179 x)
    (h10 : form62 x < 0)
    (h11 : 0 < form41 x)
    (h12 : 0 ≤ form1330 x)
    (h13 : form1348 x ≤ 0)
    (h14 : form1401 x ≤ 0)
    : False := by
  unfold form909 form734 form731 form719 form689 form524 form522 form464 form429 form179 form62 form41 form1330 form1348 form1401 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 3 * h3 + 5 * h4 + 3 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 6 * h10 + 3 * h11 + 2 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 660 would falsify these necessary sign disjuncts. -/
theorem conflict660 (x : Fin 35 → ℝ)
    (h0 : form824 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form519 x)
    (h5 : 0 < form515 x)
    (h6 : form464 x < 0)
    (h7 : 0 < form429 x)
    (h8 : 0 < form246 x)
    (h9 : 0 < form179 x)
    (h10 : 0 ≤ form1066 x)
    (h11 : 0 ≤ form1096 x)
    (h12 : form1356 x ≤ 0)
    (h13 : 0 ≤ form1504 x)
    (h14 : form1612 x ≤ 0)
    : False := by
  unfold form824 form719 form524 form522 form519 form515 form464 form429 form246 form179 form1066 form1096 form1356 form1504 form1612 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 3 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 2 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 661 would falsify these necessary sign disjuncts. -/
theorem conflict661 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form689 x)
    (h2 : 0 < form624 x)
    (h3 : 0 < form620 x)
    (h4 : 0 < form615 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form510 x)
    (h8 : 0 < form429 x)
    (h9 : 0 < form246 x)
    (h10 : form78 x < 0)
    (h11 : form62 x < 0)
    (h12 : 0 ≤ form1060 x)
    (h13 : form1164 x ≤ 0)
    (h14 : form1733 x ≤ 0)
    : False := by
  unfold form719 form689 form624 form620 form615 form524 form515 form510 form429 form246 form78 form62 form1060 form1164 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 662 would falsify these necessary sign disjuncts. -/
theorem conflict662 (x : Fin 35 → ℝ)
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
    (h10 : 0 < form179 x)
    (h11 : form115 x < 0)
    (h12 : form62 x < 0)
    (h13 : 0 < form41 x)
    (h14 : form1318 x ≤ 0)
    : False := by
  unfold form719 form689 form624 form524 form522 form519 form515 form463 form429 form246 form179 form115 form62 form41 form1318 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 663 would falsify these necessary sign disjuncts. -/
theorem conflict663 (x : Fin 35 → ℝ)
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
    (h10 : form132 x < 0)
    (h11 : form115 x < 0)
    (h12 : form62 x < 0)
    (h13 : 0 < form41 x)
    (h14 : form1113 x ≤ 0)
    : False := by
  unfold form719 form689 form624 form524 form522 form519 form515 form463 form429 form246 form132 form115 form62 form41 form1113 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 664 would falsify these necessary sign disjuncts. -/
theorem conflict664 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form689 x)
    (h2 : 0 < form624 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form519 x)
    (h6 : form464 x < 0)
    (h7 : 0 < form463 x)
    (h8 : 0 < form429 x)
    (h9 : 0 < form246 x)
    (h10 : form115 x < 0)
    (h11 : form78 x < 0)
    (h12 : form62 x < 0)
    (h13 : 0 < form41 x)
    (h14 : form1398 x ≤ 0)
    : False := by
  unfold form719 form689 form624 form524 form522 form519 form464 form463 form429 form246 form115 form78 form62 form41 form1398 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 665 would falsify these necessary sign disjuncts. -/
theorem conflict665 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form689 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form519 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form246 x)
    (h7 : form115 x < 0)
    (h8 : 0 ≤ form1068 x)
    (h9 : form1108 x ≤ 0)
    (h10 : 0 ≤ form1330 x)
    (h11 : 0 ≤ form1346 x)
    (h12 : 0 ≤ form1378 x)
    (h13 : 0 ≤ form1527 x)
    (h14 : form1612 x ≤ 0)
    : False := by
  unfold form719 form689 form524 form522 form519 form515 form246 form115 form1068 form1108 form1330 form1346 form1378 form1527 form1612 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 3 * h0 + 2 * h1 + 2 * h2 + 2 * h3 + 5 * h4 + 3 * h5 + 2 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 2 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 666 would falsify these necessary sign disjuncts. -/
theorem conflict666 (x : Fin 35 → ℝ)
    (h0 : 0 < form689 x)
    (h1 : 0 < form524 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form519 x)
    (h4 : 0 < form515 x)
    (h5 : form464 x < 0)
    (h6 : 0 < form463 x)
    (h7 : 0 < form429 x)
    (h8 : form404 x < 0)
    (h9 : 0 < form179 x)
    (h10 : form132 x < 0)
    (h11 : form78 x < 0)
    (h12 : form62 x < 0)
    (h13 : 0 < form41 x)
    (h14 : 0 ≤ form1762 x)
    : False := by
  unfold form689 form524 form522 form519 form515 form464 form463 form429 form404 form179 form132 form78 form62 form41 form1762 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 3 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 667 would falsify these necessary sign disjuncts. -/
theorem conflict667 (x : Fin 35 → ℝ)
    (h0 : 0 < form689 x)
    (h1 : 0 < form524 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form519 x)
    (h4 : 0 < form515 x)
    (h5 : form464 x < 0)
    (h6 : 0 < form463 x)
    (h7 : 0 < form429 x)
    (h8 : form404 x < 0)
    (h9 : 0 < form179 x)
    (h10 : form132 x < 0)
    (h11 : form78 x < 0)
    (h12 : form62 x < 0)
    (h13 : 0 < form41 x)
    (h14 : 0 ≤ form1809 x)
    : False := by
  unfold form689 form524 form522 form519 form515 form464 form463 form429 form404 form179 form132 form78 form62 form41 form1809 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 3 * h1 + 3 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 3 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 668 would falsify these necessary sign disjuncts. -/
theorem conflict668 (x : Fin 35 → ℝ)
    (h0 : form1735 x < 0)
    (h1 : 0 < form977 x)
    (h2 : form824 x < 0)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form519 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form429 x)
    (h8 : 0 < form246 x)
    (h9 : 0 < form179 x)
    (h10 : 0 ≤ form1066 x)
    (h11 : form1356 x ≤ 0)
    (h12 : form1401 x ≤ 0)
    (h13 : form1486 x ≤ 0)
    (h14 : 0 ≤ form1504 x)
    (h15 : 0 ≤ form1734 x)
    : False := by
  unfold form1735 form977 form824 form524 form522 form519 form515 form429 form246 form179 form1066 form1356 form1401 form1486 form1504 form1734 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 3 * h3 + 3 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 2 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 669 would falsify these necessary sign disjuncts. -/
theorem conflict669 (x : Fin 35 → ℝ)
    (h0 : form1735 x < 0)
    (h1 : 0 < form977 x)
    (h2 : form824 x < 0)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : form464 x < 0)
    (h6 : 0 < form429 x)
    (h7 : 0 < form246 x)
    (h8 : form132 x < 0)
    (h9 : 0 ≤ form1044 x)
    (h10 : 0 ≤ form1066 x)
    (h11 : form1128 x ≤ 0)
    (h12 : form1356 x ≤ 0)
    (h13 : form1401 x ≤ 0)
    (h14 : 0 ≤ form1504 x)
    (h15 : 0 ≤ form1734 x)
    : False := by
  unfold form1735 form977 form824 form524 form522 form464 form429 form246 form132 form1044 form1066 form1128 form1356 form1401 form1504 form1734 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 2 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 670 would falsify these necessary sign disjuncts. -/
theorem conflict670 (x : Fin 35 → ℝ)
    (h0 : form1734 x < 0)
    (h1 : 0 < form1732 x)
    (h2 : form955 x < 0)
    (h3 : form808 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form429 x)
    (h9 : 0 < form246 x)
    (h10 : 0 < form41 x)
    (h11 : 0 ≤ form1378 x)
    (h12 : form1494 x ≤ 0)
    (h13 : 0 ≤ form1504 x)
    (h14 : form1578 x ≤ 0)
    (h15 : form1733 x ≤ 0)
    : False := by
  unfold form1734 form1732 form955 form808 form731 form719 form524 form515 form429 form246 form41 form1378 form1494 form1504 form1578 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 4 * h3 + 2 * h4 + 2 * h5 + 4 * h6 + 3 * h7 + 1 * h8 + 3 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 2 * h13 + 2 * h14 + 3 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 671 would falsify these necessary sign disjuncts. -/
theorem conflict671 (x : Fin 35 → ℝ)
    (h0 : form1734 x < 0)
    (h1 : 0 < form1577 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form620 x)
    (h5 : 0 < form615 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form510 x)
    (h9 : 0 < form429 x)
    (h10 : 0 < form246 x)
    (h11 : form62 x < 0)
    (h12 : 0 < form41 x)
    (h13 : form1364 x ≤ 0)
    (h14 : 0 ≤ form1551 x)
    (h15 : form1578 x ≤ 0)
    : False := by
  unfold form1734 form1577 form731 form719 form620 form615 form524 form515 form510 form429 form246 form62 form41 form1364 form1551 form1578 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 2 * h12 + 1 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 672 would falsify these necessary sign disjuncts. -/
theorem conflict672 (x : Fin 35 → ℝ)
    (h0 : form1734 x < 0)
    (h1 : 0 < form1577 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form429 x)
    (h7 : 0 < form179 x)
    (h8 : 0 < form175 x)
    (h9 : 0 < form129 x)
    (h10 : form62 x < 0)
    (h11 : 0 < form41 x)
    (h12 : form1401 x ≤ 0)
    (h13 : form1460 x ≤ 0)
    (h14 : form1578 x ≤ 0)
    (h15 : 0 ≤ form1732 x)
    : False := by
  unfold form1734 form1577 form731 form719 form524 form522 form429 form179 form175 form129 form62 form41 form1401 form1460 form1578 form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 3 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 4 * h10 + 3 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 673 would falsify these necessary sign disjuncts. -/
theorem conflict673 (x : Fin 35 → ℝ)
    (h0 : form1734 x < 0)
    (h1 : 0 < form1436 x)
    (h2 : form1201 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form429 x)
    (h8 : 0 < form246 x)
    (h9 : form62 x < 0)
    (h10 : 0 < form41 x)
    (h11 : 0 ≤ form947 x)
    (h12 : 0 ≤ form1401 x)
    (h13 : form1578 x ≤ 0)
    (h14 : form1580 x ≤ 0)
    (h15 : 0 ≤ form1732 x)
    : False := by
  unfold form1734 form1436 form1201 form731 form719 form524 form515 form429 form246 form62 form41 form947 form1401 form1578 form1580 form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 2 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 3 * h9 + 2 * h10 + 2 * h11 + 2 * h12 + 2 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 674 would falsify these necessary sign disjuncts. -/
theorem conflict674 (x : Fin 35 → ℝ)
    (h0 : form1734 x < 0)
    (h1 : form1201 x < 0)
    (h2 : form852 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form429 x)
    (h8 : 0 < form179 x)
    (h9 : form62 x < 0)
    (h10 : 0 < form41 x)
    (h11 : 0 ≤ form1207 x)
    (h12 : 0 ≤ form1378 x)
    (h13 : 0 ≤ form1401 x)
    (h14 : form1578 x ≤ 0)
    (h15 : form1596 x ≤ 0)
    : False := by
  unfold form1734 form1201 form852 form731 form719 form524 form522 form429 form179 form62 form41 form1207 form1378 form1401 form1578 form1596 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 2 * h3 + 2 * h4 + 3 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 4 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 2 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 675 would falsify these necessary sign disjuncts. -/
theorem conflict675 (x : Fin 35 → ℝ)
    (h0 : form1734 x < 0)
    (h1 : form1201 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form429 x)
    (h7 : 0 < form179 x)
    (h8 : form62 x < 0)
    (h9 : 0 < form41 x)
    (h10 : form852 x ≤ 0)
    (h11 : 0 ≤ form1207 x)
    (h12 : 0 ≤ form1378 x)
    (h13 : 0 ≤ form1401 x)
    (h14 : form1578 x ≤ 0)
    (h15 : form1596 x ≤ 0)
    : False := by
  unfold form1734 form1201 form731 form719 form524 form522 form429 form179 form62 form41 form852 form1207 form1378 form1401 form1578 form1596 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 2 * h3 + 3 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 4 * h8 + 2 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 2 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 676 would falsify these necessary sign disjuncts. -/
theorem conflict676 (x : Fin 35 → ℝ)
    (h0 : 0 < form1733 x)
    (h1 : 0 < form719 x)
    (h2 : 0 < form689 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : form464 x < 0)
    (h6 : 0 < form463 x)
    (h7 : 0 < form429 x)
    (h8 : 0 < form179 x)
    (h9 : 0 < form111 x)
    (h10 : form62 x < 0)
    (h11 : 0 < form57 x)
    (h12 : 0 < form41 x)
    (h13 : 0 ≤ form1306 x)
    (h14 : form1332 x ≤ 0)
    (h15 : form1734 x ≤ 0)
    : False := by
  unfold form1733 form719 form689 form524 form522 form464 form463 form429 form179 form111 form62 form57 form41 form1306 form1332 form1734 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 4 * h10 + 1 * h11 + 2 * h12 + 1 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 677 would falsify these necessary sign disjuncts. -/
theorem conflict677 (x : Fin 35 → ℝ)
    (h0 : form1733 x < 0)
    (h1 : 0 < form1596 x)
    (h2 : form1201 x < 0)
    (h3 : 0 < form1191 x)
    (h4 : 0 < form731 x)
    (h5 : 0 < form620 x)
    (h6 : 0 < form615 x)
    (h7 : 0 < form524 x)
    (h8 : 0 < form510 x)
    (h9 : form62 x < 0)
    (h10 : form1028 x ≤ 0)
    (h11 : form1340 x ≤ 0)
    (h12 : 0 ≤ form1401 x)
    (h13 : form1486 x ≤ 0)
    (h14 : form1578 x ≤ 0)
    (h15 : 0 ≤ form1604 x)
    : False := by
  unfold form1733 form1596 form1201 form1191 form731 form620 form615 form524 form510 form62 form1028 form1340 form1401 form1486 form1578 form1604 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 2 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 678 would falsify these necessary sign disjuncts. -/
theorem conflict678 (x : Fin 35 → ℝ)
    (h0 : 0 < form1732 x)
    (h1 : form1509 x < 0)
    (h2 : 0 < form902 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form510 x)
    (h7 : form464 x < 0)
    (h8 : 0 < form463 x)
    (h9 : 0 < form429 x)
    (h10 : form132 x < 0)
    (h11 : form62 x < 0)
    (h12 : 0 ≤ form1044 x)
    (h13 : 0 ≤ form1068 x)
    (h14 : form1108 x ≤ 0)
    (h15 : form1733 x ≤ 0)
    : False := by
  unfold form1732 form1509 form902 form524 form522 form515 form510 form464 form463 form429 form132 form62 form1044 form1068 form1108 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 3 * h0 + 1 * h1 + 2 * h2 + 3 * h3 + 2 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 2 * h14 + 3 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 679 would falsify these necessary sign disjuncts. -/
theorem conflict679 (x : Fin 35 → ℝ)
    (h0 : 0 < form1732 x)
    (h1 : 0 < form1066 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form429 x)
    (h7 : 0 < form246 x)
    (h8 : 0 < form179 x)
    (h9 : form1044 x ≤ 0)
    (h10 : 0 ≤ form1065 x)
    (h11 : form1486 x ≤ 0)
    (h12 : 0 ≤ form1504 x)
    (h13 : form1578 x ≤ 0)
    (h14 : form1620 x ≤ 0)
    (h15 : form1733 x ≤ 0)
    : False := by
  unfold form1732 form1066 form719 form524 form522 form515 form429 form246 form179 form1044 form1065 form1486 form1504 form1578 form1620 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 4 * h3 + 2 * h4 + 2 * h5 + 1 * h6 + 3 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 3 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 680 would falsify these necessary sign disjuncts. -/
theorem conflict680 (x : Fin 35 → ℝ)
    (h0 : 0 < form1732 x)
    (h1 : form1065 x < 0)
    (h2 : form1044 x < 0)
    (h3 : form955 x < 0)
    (h4 : form808 x < 0)
    (h5 : 0 < form731 x)
    (h6 : 0 < form719 x)
    (h7 : 0 < form524 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form246 x)
    (h10 : 0 < form179 x)
    (h11 : 0 < form58 x)
    (h12 : 0 ≤ form1092 x)
    (h13 : 0 ≤ form1504 x)
    (h14 : form1578 x ≤ 0)
    (h15 : form1733 x ≤ 0)
    : False := by
  unfold form1732 form1065 form1044 form955 form808 form731 form719 form524 form515 form246 form179 form58 form1092 form1504 form1578 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 4 * h4 + 2 * h5 + 1 * h6 + 3 * h7 + 3 * h8 + 3 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 2 * h13 + 2 * h14 + 2 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 681 would falsify these necessary sign disjuncts. -/
theorem conflict681 (x : Fin 35 → ℝ)
    (h0 : 0 < form1732 x)
    (h1 : form940 x < 0)
    (h2 : 0 < form719 x)
    (h3 : 0 < form689 x)
    (h4 : 0 < form615 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form510 x)
    (h9 : 0 < form463 x)
    (h10 : 0 < form429 x)
    (h11 : 0 < form246 x)
    (h12 : form62 x < 0)
    (h13 : form1108 x ≤ 0)
    (h14 : form1356 x ≤ 0)
    (h15 : form1733 x ≤ 0)
    : False := by
  unfold form1732 form940 form719 form689 form615 form524 form522 form515 form510 form463 form429 form246 form62 form1108 form1356 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 4 * h5 + 3 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 2 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 682 would falsify these necessary sign disjuncts. -/
theorem conflict682 (x : Fin 35 → ℝ)
    (h0 : 0 < form1732 x)
    (h1 : 0 < form902 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form515 x)
    (h5 : 0 < form510 x)
    (h6 : form464 x < 0)
    (h7 : 0 < form463 x)
    (h8 : 0 < form429 x)
    (h9 : form132 x < 0)
    (h10 : form62 x < 0)
    (h11 : 0 ≤ form1044 x)
    (h12 : 0 ≤ form1068 x)
    (h13 : form1108 x ≤ 0)
    (h14 : form1508 x ≤ 0)
    (h15 : form1733 x ≤ 0)
    : False := by
  unfold form1732 form902 form524 form522 form515 form510 form464 form463 form429 form132 form62 form1044 form1068 form1108 form1508 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 2 * h1 + 5 * h2 + 4 * h3 + 3 * h4 + 2 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 2 * h13 + 1 * h14 + 4 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 683 would falsify these necessary sign disjuncts. -/
theorem conflict683 (x : Fin 35 → ℝ)
    (h0 : 0 < form1732 x)
    (h1 : 0 < form902 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form515 x)
    (h5 : 0 < form510 x)
    (h6 : form464 x < 0)
    (h7 : 0 < form463 x)
    (h8 : 0 < form429 x)
    (h9 : form132 x < 0)
    (h10 : form62 x < 0)
    (h11 : 0 ≤ form1044 x)
    (h12 : 0 ≤ form1068 x)
    (h13 : form1108 x ≤ 0)
    (h14 : form1532 x ≤ 0)
    (h15 : form1733 x ≤ 0)
    : False := by
  unfold form1732 form902 form524 form522 form515 form510 form464 form463 form429 form132 form62 form1044 form1068 form1108 form1532 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 2 * h1 + 5 * h2 + 4 * h3 + 3 * h4 + 2 * h5 + 1 * h6 + 3 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 2 * h13 + 1 * h14 + 4 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 684 would falsify these necessary sign disjuncts. -/
theorem conflict684 (x : Fin 35 → ℝ)
    (h0 : 0 < form1732 x)
    (h1 : 0 < form524 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form515 x)
    (h4 : form464 x < 0)
    (h5 : 0 < form463 x)
    (h6 : 0 < form429 x)
    (h7 : form404 x < 0)
    (h8 : form132 x < 0)
    (h9 : form62 x < 0)
    (h10 : 0 ≤ form1044 x)
    (h11 : 0 ≤ form1068 x)
    (h12 : form1108 x ≤ 0)
    (h13 : 0 ≤ form1354 x)
    (h14 : form1356 x ≤ 0)
    (h15 : form1733 x ≤ 0)
    : False := by
  unfold form1732 form524 form522 form515 form464 form463 form429 form404 form132 form62 form1044 form1068 form1108 form1354 form1356 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 3 * h0 + 5 * h1 + 4 * h2 + 1 * h3 + 1 * h4 + 3 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 1 * h13 + 1 * h14 + 2 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 685 would falsify these necessary sign disjuncts. -/
theorem conflict685 (x : Fin 35 → ℝ)
    (h0 : form1704 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form519 x)
    (h5 : 0 < form515 x)
    (h6 : form464 x < 0)
    (h7 : 0 < form463 x)
    (h8 : 0 < form246 x)
    (h9 : 0 < form179 x)
    (h10 : form115 x < 0)
    (h11 : form62 x < 0)
    (h12 : 0 < form41 x)
    (h13 : 0 < form6 x)
    (h14 : form1348 x ≤ 0)
    (h15 : 0 ≤ form1527 x)
    : False := by
  unfold form1704 form719 form524 form522 form519 form515 form464 form463 form246 form179 form115 form62 form41 form6 form1348 form1527 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 4 * h1 + 2 * h2 + 4 * h3 + 6 * h4 + 2 * h5 + 1 * h6 + 3 * h7 + 2 * h8 + 2 * h9 + 4 * h10 + 1 * h11 + 1 * h12 + 2 * h13 + 2 * h14 + 4 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 686 would falsify these necessary sign disjuncts. -/
theorem conflict686 (x : Fin 35 → ℝ)
    (h0 : 0 < form1577 x)
    (h1 : form1401 x < 0)
    (h2 : form1037 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form510 x)
    (h8 : 0 < form504 x)
    (h9 : 0 < form429 x)
    (h10 : 0 < form179 x)
    (h11 : form115 x < 0)
    (h12 : form62 x < 0)
    (h13 : 0 < form41 x)
    (h14 : 0 ≤ form1076 x)
    (h15 : 0 ≤ form1733 x)
    : False := by
  unfold form1577 form1401 form1037 form731 form719 form524 form522 form510 form504 form429 form179 form115 form62 form41 form1076 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 1 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 687 would falsify these necessary sign disjuncts. -/
theorem conflict687 (x : Fin 35 → ℝ)
    (h0 : 0 < form1577 x)
    (h1 : form1401 x < 0)
    (h2 : form1037 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form510 x)
    (h8 : 0 < form504 x)
    (h9 : 0 < form429 x)
    (h10 : 0 < form179 x)
    (h11 : form115 x < 0)
    (h12 : form62 x < 0)
    (h13 : 0 < form41 x)
    (h14 : 0 ≤ form1108 x)
    (h15 : 0 ≤ form1733 x)
    : False := by
  unfold form1577 form1401 form1037 form731 form719 form524 form522 form510 form504 form429 form179 form115 form62 form41 form1108 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 2 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 688 would falsify these necessary sign disjuncts. -/
theorem conflict688 (x : Fin 35 → ℝ)
    (h0 : 0 < form1577 x)
    (h1 : form955 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form463 x)
    (h6 : 0 < form429 x)
    (h7 : 0 < form246 x)
    (h8 : form62 x < 0)
    (h9 : 0 < form41 x)
    (h10 : 0 ≤ form1044 x)
    (h11 : 0 ≤ form1207 x)
    (h12 : form1356 x ≤ 0)
    (h13 : form1425 x ≤ 0)
    (h14 : form1578 x ≤ 0)
    (h15 : 0 ≤ form1733 x)
    : False := by
  unfold form1577 form955 form731 form719 form524 form463 form429 form246 form62 form41 form1044 form1207 form1356 form1425 form1578 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 5 * h0 + 2 * h1 + 7 * h2 + 4 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 4 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 2 * h13 + 4 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 689 would falsify these necessary sign disjuncts. -/
theorem conflict689 (x : Fin 35 → ℝ)
    (h0 : 0 < form1577 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form624 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form519 x)
    (h7 : 0 < form463 x)
    (h8 : 0 < form429 x)
    (h9 : 0 < form179 x)
    (h10 : 0 < form175 x)
    (h11 : 0 < form129 x)
    (h12 : form62 x < 0)
    (h13 : 0 < form41 x)
    (h14 : form1332 x ≤ 0)
    (h15 : form1578 x ≤ 0)
    : False := by
  unfold form1577 form731 form719 form624 form524 form522 form519 form463 form429 form179 form175 form129 form62 form41 form1332 form1578 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 3 * h12 + 2 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 690 would falsify these necessary sign disjuncts. -/
theorem conflict690 (x : Fin 35 → ℝ)
    (h0 : form1501 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form689 x)
    (h3 : 0 < form624 x)
    (h4 : 0 < form620 x)
    (h5 : 0 < form615 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form519 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form510 x)
    (h10 : 0 < form504 x)
    (h11 : 0 < form463 x)
    (h12 : 0 < form429 x)
    (h13 : 0 < form246 x)
    (h14 : form115 x < 0)
    (h15 : form62 x < 0)
    : False := by
  unfold form1501 form719 form689 form624 form620 form615 form522 form519 form515 form510 form504 form463 form429 form246 form115 form62 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 2 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 691 would falsify these necessary sign disjuncts. -/
theorem conflict691 (x : Fin 35 → ℝ)
    (h0 : form1486 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form429 x)
    (h5 : 0 < form179 x)
    (h6 : form62 x < 0)
    (h7 : 0 < form19 x)
    (h8 : 0 < form18 x)
    (h9 : 0 < form11 x)
    (h10 : 0 ≤ form1207 x)
    (h11 : form1356 x ≤ 0)
    (h12 : 0 ≤ form1378 x)
    (h13 : 0 ≤ form1401 x)
    (h14 : form1578 x ≤ 0)
    (h15 : form1596 x ≤ 0)
    : False := by
  unfold form1486 form719 form524 form522 form429 form179 form62 form19 form18 form11 form1207 form1356 form1378 form1401 form1578 form1596 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 6 * h0 + 5 * h1 + 9 * h2 + 2 * h3 + 1 * h4 + 5 * h5 + 3 * h6 + 2 * h7 + 4 * h8 + 4 * h9 + 6 * h10 + 4 * h11 + 8 * h12 + 3 * h13 + 3 * h14 + 4 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 692 would falsify these necessary sign disjuncts. -/
theorem conflict692 (x : Fin 35 → ℝ)
    (h0 : form1449 x < 0)
    (h1 : 0 < form1337 x)
    (h2 : form1225 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form515 x)
    (h8 : form62 x < 0)
    (h9 : form1044 x ≤ 0)
    (h10 : 0 ≤ form1378 x)
    (h11 : 0 ≤ form1425 x)
    (h12 : form1578 x ≤ 0)
    (h13 : form1604 x ≤ 0)
    (h14 : form1733 x ≤ 0)
    (h15 : 0 ≤ form1796 x)
    : False := by
  unfold form1449 form1337 form1225 form731 form719 form524 form522 form515 form62 form1044 form1378 form1425 form1578 form1604 form1733 form1796 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 5 * h5 + 2 * h6 + 1 * h7 + 3 * h8 + 1 * h9 + 2 * h10 + 2 * h11 + 2 * h12 + 1 * h13 + 3 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 693 would falsify these necessary sign disjuncts. -/
theorem conflict693 (x : Fin 35 → ℝ)
    (h0 : form1422 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form689 x)
    (h3 : 0 < form624 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form519 x)
    (h7 : 0 < form515 x)
    (h8 : form464 x < 0)
    (h9 : 0 < form463 x)
    (h10 : 0 < form429 x)
    (h11 : 0 < form246 x)
    (h12 : form115 x < 0)
    (h13 : form78 x < 0)
    (h14 : form62 x < 0)
    (h15 : 0 < form41 x)
    : False := by
  unfold form1422 form719 form689 form624 form524 form522 form519 form515 form464 form463 form429 form246 form115 form78 form62 form41 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 2 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 694 would falsify these necessary sign disjuncts. -/
theorem conflict694 (x : Fin 35 → ℝ)
    (h0 : 0 < form1353 x)
    (h1 : form1225 x < 0)
    (h2 : form955 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form463 x)
    (h7 : form62 x < 0)
    (h8 : form1028 x ≤ 0)
    (h9 : form1207 x ≤ 0)
    (h10 : form1340 x ≤ 0)
    (h11 : 0 ≤ form1425 x)
    (h12 : form1578 x ≤ 0)
    (h13 : 0 ≤ form1596 x)
    (h14 : 0 ≤ form1676 x)
    (h15 : form1733 x ≤ 0)
    : False := by
  unfold form1353 form1225 form955 form731 form719 form524 form463 form62 form1028 form1207 form1340 form1425 form1578 form1596 form1676 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 3 * h1 + 1 * h2 + 3 * h3 + 2 * h4 + 2 * h5 + 1 * h6 + 3 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 1 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 695 would falsify these necessary sign disjuncts. -/
theorem conflict695 (x : Fin 35 → ℝ)
    (h0 : form1330 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form522 x)
    (h3 : form464 x < 0)
    (h4 : 0 < form463 x)
    (h5 : 0 < form429 x)
    (h6 : 0 < form246 x)
    (h7 : 0 < form179 x)
    (h8 : form132 x < 0)
    (h9 : form62 x < 0)
    (h10 : 0 < form41 x)
    (h11 : 0 ≤ form1044 x)
    (h12 : 0 ≤ form1207 x)
    (h13 : form1356 x ≤ 0)
    (h14 : form1596 x ≤ 0)
    (h15 : 0 ≤ form1733 x)
    : False := by
  unfold form1330 form719 form522 form464 form463 form429 form246 form179 form132 form62 form41 form1044 form1207 form1356 form1596 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 2 * h6 + 1 * h7 + 3 * h8 + 2 * h9 + 1 * h10 + 2 * h11 + 2 * h12 + 2 * h13 + 1 * h14 + 2 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 696 would falsify these necessary sign disjuncts. -/
theorem conflict696 (x : Fin 35 → ℝ)
    (h0 : form1326 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form689 x)
    (h3 : 0 < form624 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form519 x)
    (h7 : 0 < form515 x)
    (h8 : form464 x < 0)
    (h9 : 0 < form463 x)
    (h10 : 0 < form429 x)
    (h11 : 0 < form246 x)
    (h12 : form115 x < 0)
    (h13 : form78 x < 0)
    (h14 : form62 x < 0)
    (h15 : 0 < form41 x)
    : False := by
  unfold form1326 form719 form689 form624 form524 form522 form519 form515 form464 form463 form429 form246 form115 form78 form62 form41 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 697 would falsify these necessary sign disjuncts. -/
theorem conflict697 (x : Fin 35 → ℝ)
    (h0 : form1293 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form689 x)
    (h3 : 0 < form624 x)
    (h4 : 0 < form620 x)
    (h5 : 0 < form615 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form519 x)
    (h8 : form464 x < 0)
    (h9 : 0 < form463 x)
    (h10 : 0 < form429 x)
    (h11 : 0 < form246 x)
    (h12 : 0 < form179 x)
    (h13 : form115 x < 0)
    (h14 : form62 x < 0)
    (h15 : 0 < form41 x)
    : False := by
  unfold form1293 form719 form689 form624 form620 form615 form524 form519 form464 form463 form429 form246 form179 form115 form62 form41 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 2 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 698 would falsify these necessary sign disjuncts. -/
theorem conflict698 (x : Fin 35 → ℝ)
    (h0 : form1225 x < 0)
    (h1 : 0 < form1029 x)
    (h2 : form955 x < 0)
    (h3 : form911 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form246 x)
    (h7 : form115 x < 0)
    (h8 : form62 x < 0)
    (h9 : 0 < form41 x)
    (h10 : 0 ≤ form1207 x)
    (h11 : form1356 x ≤ 0)
    (h12 : 0 ≤ form1378 x)
    (h13 : 0 ≤ form1425 x)
    (h14 : form1578 x ≤ 0)
    (h15 : 0 ≤ form1733 x)
    : False := by
  unfold form1225 form1029 form955 form911 form731 form719 form246 form115 form62 form41 form1207 form1356 form1378 form1425 form1578 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 3 * h4 + 3 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 2 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 699 would falsify these necessary sign disjuncts. -/
theorem conflict699 (x : Fin 35 → ℝ)
    (h0 : form1225 x < 0)
    (h1 : 0 < form1029 x)
    (h2 : form955 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form246 x)
    (h6 : form115 x < 0)
    (h7 : form62 x < 0)
    (h8 : 0 < form41 x)
    (h9 : form911 x ≤ 0)
    (h10 : 0 ≤ form1207 x)
    (h11 : form1356 x ≤ 0)
    (h12 : 0 ≤ form1378 x)
    (h13 : 0 ≤ form1425 x)
    (h14 : form1578 x ≤ 0)
    (h15 : 0 ≤ form1733 x)
    : False := by
  unfold form1225 form1029 form955 form731 form719 form246 form115 form62 form41 form911 form1207 form1356 form1378 form1425 form1578 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 3 * h3 + 3 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 2 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

#print axioms conflict699
end E827Upper.Hard34327199744
