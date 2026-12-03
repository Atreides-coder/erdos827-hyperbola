module

public import Proof.HardForms
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace E827Upper.Hard34327199744
set_option maxHeartbeats 0
set_option maxRecDepth 20000

/-- Falsifying clause 800 would falsify these necessary sign disjuncts. -/
theorem conflict800 (x : Fin 35 → ℝ)
    (h0 : form1734 x < 0)
    (h1 : 0 < form1066 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form620 x)
    (h4 : 0 < form615 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form510 x)
    (h7 : form464 x < 0)
    (h8 : 0 < form429 x)
    (h9 : form404 x < 0)
    (h10 : 0 < form246 x)
    (h11 : 0 < form179 x)
    (h12 : form132 x < 0)
    (h13 : form115 x < 0)
    (h14 : 0 ≤ form1065 x)
    (h15 : form1330 x ≤ 0)
    (h16 : form1348 x ≤ 0)
    (h17 : 0 ≤ form1704 x)
    (h18 : form1733 x ≤ 0)
    : False := by
  unfold form1734 form1066 form719 form620 form615 form515 form510 form464 form429 form404 form246 form179 form132 form115 form1065 form1330 form1348 form1704 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 3 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 3 * h5 + 1 * h6 + 1 * h7 + 6 * h8 + 1 * h9 + 8 * h10 + 1 * h11 + 2 * h12 + 2 * h13 + 2 * h14 + 2 * h15 + 1 * h16 + 4 * h17 + 2 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 801 would falsify these necessary sign disjuncts. -/
theorem conflict801 (x : Fin 35 → ℝ)
    (h0 : form1734 x < 0)
    (h1 : form955 x < 0)
    (h2 : form922 x < 0)
    (h3 : form808 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form615 x)
    (h7 : 0 < form524 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form510 x)
    (h10 : 0 < form429 x)
    (h11 : 0 < form246 x)
    (h12 : 0 < form179 x)
    (h13 : form62 x < 0)
    (h14 : 0 < form41 x)
    (h15 : form1401 x ≤ 0)
    (h16 : form1444 x ≤ 0)
    (h17 : form1578 x ≤ 0)
    (h18 : 0 ≤ form1612 x)
    : False := by
  unfold form1734 form955 form922 form808 form731 form719 form615 form524 form522 form510 form429 form246 form179 form62 form41 form1401 form1444 form1578 form1612 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 4 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 4 * h13 + 2 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 3 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 802 would falsify these necessary sign disjuncts. -/
theorem conflict802 (x : Fin 35 → ℝ)
    (h0 : 0 < form1733 x)
    (h1 : form1356 x < 0)
    (h2 : form1109 x < 0)
    (h3 : form920 x < 0)
    (h4 : 0 < form719 x)
    (h5 : 0 < form689 x)
    (h6 : 0 < form615 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form519 x)
    (h9 : 0 < form515 x)
    (h10 : 0 < form510 x)
    (h11 : 0 < form504 x)
    (h12 : 0 < form463 x)
    (h13 : 0 < form429 x)
    (h14 : 0 < form246 x)
    (h15 : form62 x < 0)
    (h16 : 0 ≤ form1044 x)
    (h17 : 0 ≤ form1068 x)
    (h18 : form1734 x ≤ 0)
    : False := by
  unfold form1733 form1356 form1109 form920 form719 form689 form615 form522 form519 form515 form510 form504 form463 form429 form246 form62 form1044 form1068 form1734 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 3 * h10 + 2 * h11 + 2 * h12 + 1 * h13 + 1 * h14 + 2 * h15 + 1 * h16 + 1 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 803 would falsify these necessary sign disjuncts. -/
theorem conflict803 (x : Fin 35 → ℝ)
    (h0 : form1733 x < 0)
    (h1 : form1201 x < 0)
    (h2 : form1037 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form510 x)
    (h9 : 0 < form504 x)
    (h10 : 0 < form429 x)
    (h11 : 0 < form179 x)
    (h12 : 0 < form129 x)
    (h13 : form62 x < 0)
    (h14 : 0 < form41 x)
    (h15 : 0 ≤ form1378 x)
    (h16 : 0 ≤ form1401 x)
    (h17 : form1578 x ≤ 0)
    (h18 : form1684 x ≤ 0)
    : False := by
  unfold form1733 form1201 form1037 form731 form719 form524 form522 form515 form510 form504 form429 form179 form129 form62 form41 form1378 form1401 form1578 form1684 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 3 * h1 + 1 * h2 + 3 * h3 + 2 * h4 + 4 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 4 * h13 + 2 * h14 + 1 * h15 + 2 * h16 + 2 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 804 would falsify these necessary sign disjuncts. -/
theorem conflict804 (x : Fin 35 → ℝ)
    (h0 : form1733 x < 0)
    (h1 : form1201 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form429 x)
    (h8 : 0 < form246 x)
    (h9 : 0 < form179 x)
    (h10 : form62 x < 0)
    (h11 : 0 < form41 x)
    (h12 : 0 ≤ form1207 x)
    (h13 : form1356 x ≤ 0)
    (h14 : 0 ≤ form1378 x)
    (h15 : 0 ≤ form1401 x)
    (h16 : form1578 x ≤ 0)
    (h17 : form1596 x ≤ 0)
    (h18 : form1652 x ≤ 0)
    : False := by
  unfold form1733 form1201 form731 form719 form524 form522 form515 form429 form246 form179 form62 form41 form1207 form1356 form1378 form1401 form1578 form1596 form1652 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 3 * h1 + 3 * h2 + 3 * h3 + 5 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 4 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 2 * h14 + 3 * h15 + 2 * h16 + 1 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 805 would falsify these necessary sign disjuncts. -/
theorem conflict805 (x : Fin 35 → ℝ)
    (h0 : 0 < form1732 x)
    (h1 : 0 < form1577 x)
    (h2 : 0 < form1576 x)
    (h3 : 0 < form1575 x)
    (h4 : 0 < form731 x)
    (h5 : 0 < form714 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form246 x)
    (h10 : 0 < form129 x)
    (h11 : form62 x < 0)
    (h12 : 0 < form41 x)
    (h13 : form1044 x ≤ 0)
    (h14 : form1076 x ≤ 0)
    (h15 : 0 ≤ form1356 x)
    (h16 : form1578 x ≤ 0)
    (h17 : form1684 x ≤ 0)
    (h18 : form1733 x ≤ 0)
    : False := by
  unfold form1732 form1577 form1576 form1575 form731 form714 form524 form522 form515 form246 form129 form62 form41 form1044 form1076 form1356 form1578 form1684 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 7 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 10 * h6 + 4 * h7 + 6 * h8 + 2 * h9 + 3 * h10 + 1 * h11 + 3 * h12 + 1 * h13 + 3 * h14 + 4 * h15 + 3 * h16 + 5 * h17 + 10 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 806 would falsify these necessary sign disjuncts. -/
theorem conflict806 (x : Fin 35 → ℝ)
    (h0 : 0 < form1732 x)
    (h1 : 0 < form1353 x)
    (h2 : form955 x < 0)
    (h3 : form808 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form429 x)
    (h9 : 0 < form246 x)
    (h10 : form62 x < 0)
    (h11 : 0 < form41 x)
    (h12 : 0 ≤ form1044 x)
    (h13 : 0 ≤ form1066 x)
    (h14 : form1076 x ≤ 0)
    (h15 : form1356 x ≤ 0)
    (h16 : 0 ≤ form1504 x)
    (h17 : form1578 x ≤ 0)
    (h18 : form1733 x ≤ 0)
    : False := by
  unfold form1732 form1353 form955 form808 form731 form719 form524 form515 form429 form246 form62 form41 form1044 form1066 form1076 form1356 form1504 form1578 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 3 * h2 + 6 * h3 + 2 * h4 + 3 * h5 + 4 * h6 + 2 * h7 + 1 * h8 + 4 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 2 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 2 * h17 + 2 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 807 would falsify these necessary sign disjuncts. -/
theorem conflict807 (x : Fin 35 → ℝ)
    (h0 : 0 < form1732 x)
    (h1 : 0 < form1066 x)
    (h2 : form920 x < 0)
    (h3 : 0 < form719 x)
    (h4 : 0 < form624 x)
    (h5 : 0 < form615 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form510 x)
    (h10 : 0 < form429 x)
    (h11 : 0 < form246 x)
    (h12 : 0 < form179 x)
    (h13 : form1068 x ≤ 0)
    (h14 : form1356 x ≤ 0)
    (h15 : form1486 x ≤ 0)
    (h16 : 0 ≤ form1504 x)
    (h17 : form1578 x ≤ 0)
    (h18 : form1733 x ≤ 0)
    : False := by
  unfold form1732 form1066 form920 form719 form624 form615 form524 form522 form515 form510 form429 form246 form179 form1068 form1356 form1486 form1504 form1578 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 3 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 3 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 2 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 808 would falsify these necessary sign disjuncts. -/
theorem conflict808 (x : Fin 35 → ℝ)
    (h0 : 0 < form1732 x)
    (h1 : 0 < form1066 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form624 x)
    (h4 : 0 < form615 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form510 x)
    (h9 : 0 < form429 x)
    (h10 : 0 < form246 x)
    (h11 : 0 < form179 x)
    (h12 : form920 x ≤ 0)
    (h13 : form1068 x ≤ 0)
    (h14 : form1356 x ≤ 0)
    (h15 : form1486 x ≤ 0)
    (h16 : 0 ≤ form1504 x)
    (h17 : form1578 x ≤ 0)
    (h18 : form1733 x ≤ 0)
    : False := by
  unfold form1732 form1066 form719 form624 form615 form524 form522 form515 form510 form429 form246 form179 form920 form1068 form1356 form1486 form1504 form1578 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 3 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 3 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 2 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 809 would falsify these necessary sign disjuncts. -/
theorem conflict809 (x : Fin 35 → ℝ)
    (h0 : 0 < form1732 x)
    (h1 : form1046 x < 0)
    (h2 : 0 < form719 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form510 x)
    (h7 : form464 x < 0)
    (h8 : 0 < form463 x)
    (h9 : 0 < form429 x)
    (h10 : form404 x < 0)
    (h11 : form132 x < 0)
    (h12 : form78 x < 0)
    (h13 : form62 x < 0)
    (h14 : 0 ≤ form1044 x)
    (h15 : form1108 x ≤ 0)
    (h16 : form1215 x ≤ 0)
    (h17 : 0 ≤ form1433 x)
    (h18 : form1733 x ≤ 0)
    : False := by
  unfold form1732 form1046 form719 form524 form522 form515 form510 form464 form463 form429 form404 form132 form78 form62 form1044 form1108 form1215 form1433 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 4 * h1 + 1 * h2 + 8 * h3 + 6 * h4 + 1 * h5 + 4 * h6 + 1 * h7 + 5 * h8 + 4 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 4 * h14 + 1 * h15 + 3 * h16 + 1 * h17 + 6 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 810 would falsify these necessary sign disjuncts. -/
theorem conflict810 (x : Fin 35 → ℝ)
    (h0 : 0 < form1732 x)
    (h1 : form1046 x < 0)
    (h2 : 0 < form689 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form510 x)
    (h7 : form464 x < 0)
    (h8 : 0 < form463 x)
    (h9 : 0 < form429 x)
    (h10 : form404 x < 0)
    (h11 : form132 x < 0)
    (h12 : form62 x < 0)
    (h13 : 0 ≤ form1044 x)
    (h14 : form1108 x ≤ 0)
    (h15 : form1356 x ≤ 0)
    (h16 : 0 ≤ form1433 x)
    (h17 : 0 ≤ form1704 x)
    (h18 : form1733 x ≤ 0)
    : False := by
  unfold form1732 form1046 form689 form524 form522 form515 form510 form464 form463 form429 form404 form132 form62 form1044 form1108 form1356 form1433 form1704 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 6 * h3 + 5 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 4 * h8 + 2 * h9 + 2 * h10 + 1 * h11 + 2 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 3 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 811 would falsify these necessary sign disjuncts. -/
theorem conflict811 (x : Fin 35 → ℝ)
    (h0 : 0 < form1732 x)
    (h1 : form1046 x < 0)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form515 x)
    (h5 : 0 < form510 x)
    (h6 : form464 x < 0)
    (h7 : 0 < form463 x)
    (h8 : 0 < form429 x)
    (h9 : form404 x < 0)
    (h10 : form132 x < 0)
    (h11 : form78 x < 0)
    (h12 : form62 x < 0)
    (h13 : 0 ≤ form1044 x)
    (h14 : 0 ≤ form1068 x)
    (h15 : form1108 x ≤ 0)
    (h16 : form1215 x ≤ 0)
    (h17 : 0 ≤ form1354 x)
    (h18 : form1733 x ≤ 0)
    : False := by
  unfold form1732 form1046 form524 form522 form515 form510 form464 form463 form429 form404 form132 form78 form62 form1044 form1068 form1108 form1215 form1354 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 3 * h0 + 1 * h1 + 5 * h2 + 4 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 3 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 2 * h13 + 1 * h14 + 2 * h15 + 1 * h16 + 1 * h17 + 3 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 812 would falsify these necessary sign disjuncts. -/
theorem conflict812 (x : Fin 35 → ℝ)
    (h0 : 0 < form1732 x)
    (h1 : form955 x < 0)
    (h2 : form808 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form624 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form429 x)
    (h9 : 0 < form246 x)
    (h10 : 0 < form179 x)
    (h11 : 0 < form175 x)
    (h12 : 0 < form129 x)
    (h13 : form62 x < 0)
    (h14 : 0 < form41 x)
    (h15 : 0 ≤ form1378 x)
    (h16 : form1428 x ≤ 0)
    (h17 : 0 ≤ form1504 x)
    (h18 : form1733 x ≤ 0)
    : False := by
  unfold form1732 form955 form808 form731 form719 form624 form524 form515 form429 form246 form179 form175 form129 form62 form41 form1378 form1428 form1504 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 3 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 2 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 813 would falsify these necessary sign disjuncts. -/
theorem conflict813 (x : Fin 35 → ℝ)
    (h0 : 0 < form1732 x)
    (h1 : form955 x < 0)
    (h2 : form808 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form429 x)
    (h8 : 0 < form246 x)
    (h9 : form62 x < 0)
    (h10 : 0 < form41 x)
    (h11 : 0 ≤ form1044 x)
    (h12 : 0 ≤ form1066 x)
    (h13 : form1076 x ≤ 0)
    (h14 : form1356 x ≤ 0)
    (h15 : 0 ≤ form1449 x)
    (h16 : 0 ≤ form1504 x)
    (h17 : form1578 x ≤ 0)
    (h18 : form1733 x ≤ 0)
    : False := by
  unfold form1732 form955 form808 form731 form719 form524 form515 form429 form246 form62 form41 form1044 form1066 form1076 form1356 form1449 form1504 form1578 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 3 * h0 + 5 * h1 + 10 * h2 + 5 * h3 + 4 * h4 + 7 * h5 + 4 * h6 + 1 * h7 + 6 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 2 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 3 * h16 + 4 * h17 + 4 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 814 would falsify these necessary sign disjuncts. -/
theorem conflict814 (x : Fin 35 → ℝ)
    (h0 : 0 < form1732 x)
    (h1 : 0 < form734 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form689 x)
    (h4 : 0 < form620 x)
    (h5 : 0 < form615 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form510 x)
    (h8 : 0 < form246 x)
    (h9 : 0 ≤ form808 x)
    (h10 : 0 ≤ form843 x)
    (h11 : 0 ≤ form909 x)
    (h12 : 0 ≤ form1084 x)
    (h13 : form1108 x ≤ 0)
    (h14 : 0 ≤ form1191 x)
    (h15 : form1252 x ≤ 0)
    (h16 : 0 ≤ form1504 x)
    (h17 : form1578 x ≤ 0)
    (h18 : form1733 x ≤ 0)
    : False := by
  unfold form1732 form734 form731 form689 form620 form615 form515 form510 form246 form808 form843 form909 form1084 form1108 form1191 form1252 form1504 form1578 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 3 * h1 + 2 * h2 + 2 * h3 + 4 * h4 + 4 * h5 + 2 * h6 + 4 * h7 + 2 * h8 + 6 * h9 + 1 * h10 + 3 * h11 + 1 * h12 + 1 * h13 + 4 * h14 + 6 * h15 + 2 * h16 + 2 * h17 + 2 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 815 would falsify these necessary sign disjuncts. -/
theorem conflict815 (x : Fin 35 → ℝ)
    (h0 : 0 < form1596 x)
    (h1 : form1225 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form620 x)
    (h5 : 0 < form615 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form510 x)
    (h9 : 0 < form175 x)
    (h10 : form62 x < 0)
    (h11 : 0 < form41 x)
    (h12 : form1340 x ≤ 0)
    (h13 : 0 ≤ form1378 x)
    (h14 : 0 ≤ form1425 x)
    (h15 : form1460 x ≤ 0)
    (h16 : form1578 x ≤ 0)
    (h17 : form1733 x ≤ 0)
    (h18 : 0 ≤ form1796 x)
    : False := by
  unfold form1596 form1225 form731 form719 form620 form615 form524 form522 form510 form175 form62 form41 form1340 form1378 form1425 form1460 form1578 form1733 form1796 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 7 * h1 + 7 * h2 + 4 * h3 + 1 * h4 + 1 * h5 + 8 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 8 * h10 + 2 * h11 + 2 * h12 + 3 * h13 + 5 * h14 + 1 * h15 + 6 * h16 + 3 * h17 + 2 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 816 would falsify these necessary sign disjuncts. -/
theorem conflict816 (x : Fin 35 → ℝ)
    (h0 : form1592 x < 0)
    (h1 : 0 < form1066 x)
    (h2 : 0 < form978 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form429 x)
    (h7 : 0 < form246 x)
    (h8 : 0 < form179 x)
    (h9 : form115 x < 0)
    (h10 : form62 x < 0)
    (h11 : 0 ≤ form955 x)
    (h12 : form1044 x ≤ 0)
    (h13 : 0 ≤ form1065 x)
    (h14 : form1356 x ≤ 0)
    (h15 : form1486 x ≤ 0)
    (h16 : 0 ≤ form1504 x)
    (h17 : form1578 x ≤ 0)
    (h18 : form1733 x ≤ 0)
    : False := by
  unfold form1592 form1066 form978 form729 form524 form522 form429 form246 form179 form115 form62 form955 form1044 form1065 form1356 form1486 form1504 form1578 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 3 * h4 + 2 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 2 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 2 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 817 would falsify these necessary sign disjuncts. -/
theorem conflict817 (x : Fin 35 → ℝ)
    (h0 : 0 < form1578 x)
    (h1 : 0 < form1356 x)
    (h2 : form1336 x < 0)
    (h3 : 0 < form717 x)
    (h4 : 0 < form689 x)
    (h5 : 0 < form620 x)
    (h6 : 0 < form615 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form510 x)
    (h9 : 0 < form429 x)
    (h10 : form404 x < 0)
    (h11 : 0 < form129 x)
    (h12 : form78 x < 0)
    (h13 : form62 x < 0)
    (h14 : 0 ≤ form1044 x)
    (h15 : 0 ≤ form1068 x)
    (h16 : form1108 x ≤ 0)
    (h17 : 0 ≤ form1704 x)
    (h18 : form1733 x ≤ 0)
    : False := by
  unfold form1578 form1356 form1336 form717 form689 form620 form615 form515 form510 form429 form404 form129 form78 form62 form1044 form1068 form1108 form1704 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 3 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 3 * h9 + 1 * h10 + 1 * h11 + 3 * h12 + 3 * h13 + 2 * h14 + 2 * h15 + 3 * h16 + 1 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 818 would falsify these necessary sign disjuncts. -/
theorem conflict818 (x : Fin 35 → ℝ)
    (h0 : 0 < form1578 x)
    (h1 : 0 < form689 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form519 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form463 x)
    (h7 : 0 < form429 x)
    (h8 : form404 x < 0)
    (h9 : 0 < form129 x)
    (h10 : form62 x < 0)
    (h11 : 0 < form15 x)
    (h12 : 0 < form6 x)
    (h13 : 0 ≤ form1044 x)
    (h14 : 0 ≤ form1068 x)
    (h15 : form1108 x ≤ 0)
    (h16 : 0 ≤ form1330 x)
    (h17 : form1332 x ≤ 0)
    (h18 : 0 ≤ form1704 x)
    : False := by
  unfold form1578 form689 form524 form522 form519 form515 form463 form429 form404 form129 form62 form15 form6 form1044 form1068 form1108 form1330 form1332 form1704 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 5 * h2 + 8 * h3 + 4 * h4 + 3 * h5 + 6 * h6 + 4 * h7 + 2 * h8 + 2 * h9 + 3 * h10 + 4 * h11 + 2 * h12 + 2 * h13 + 3 * h14 + 5 * h15 + 1 * h16 + 2 * h17 + 2 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 819 would falsify these necessary sign disjuncts. -/
theorem conflict819 (x : Fin 35 → ℝ)
    (h0 : 0 < form1577 x)
    (h1 : form1109 x < 0)
    (h2 : 0 < form902 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form519 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form510 x)
    (h9 : 0 < form504 x)
    (h10 : 0 < form463 x)
    (h11 : 0 < form429 x)
    (h12 : 0 < form246 x)
    (h13 : 0 ≤ form1044 x)
    (h14 : 0 ≤ form1068 x)
    (h15 : 0 ≤ form1480 x)
    (h16 : form1508 x ≤ 0)
    (h17 : form1578 x ≤ 0)
    (h18 : form1612 x ≤ 0)
    : False := by
  unfold form1577 form1109 form902 form731 form719 form522 form519 form515 form510 form504 form463 form429 form246 form1044 form1068 form1480 form1508 form1578 form1612 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 3 * h1 + 2 * h2 + 2 * h3 + 1 * h4 + 5 * h5 + 5 * h6 + 6 * h7 + 5 * h8 + 3 * h9 + 5 * h10 + 1 * h11 + 2 * h12 + 1 * h13 + 2 * h14 + 2 * h15 + 1 * h16 + 1 * h17 + 3 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 820 would falsify these necessary sign disjuncts. -/
theorem conflict820 (x : Fin 35 → ℝ)
    (h0 : 0 < form1577 x)
    (h1 : form1109 x < 0)
    (h2 : 0 < form902 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form519 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form510 x)
    (h9 : 0 < form504 x)
    (h10 : 0 < form463 x)
    (h11 : 0 < form429 x)
    (h12 : 0 < form246 x)
    (h13 : 0 ≤ form1044 x)
    (h14 : 0 ≤ form1068 x)
    (h15 : 0 ≤ form1480 x)
    (h16 : form1532 x ≤ 0)
    (h17 : form1578 x ≤ 0)
    (h18 : form1612 x ≤ 0)
    : False := by
  unfold form1577 form1109 form902 form731 form719 form522 form519 form515 form510 form504 form463 form429 form246 form1044 form1068 form1480 form1532 form1578 form1612 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 3 * h1 + 2 * h2 + 2 * h3 + 1 * h4 + 5 * h5 + 5 * h6 + 6 * h7 + 5 * h8 + 3 * h9 + 6 * h10 + 1 * h11 + 2 * h12 + 1 * h13 + 2 * h14 + 2 * h15 + 1 * h16 + 1 * h17 + 3 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 821 would falsify these necessary sign disjuncts. -/
theorem conflict821 (x : Fin 35 → ℝ)
    (h0 : 0 < form1576 x)
    (h1 : 0 < form1575 x)
    (h2 : 0 < form1436 x)
    (h3 : form1201 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form714 x)
    (h7 : 0 < form524 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form246 x)
    (h10 : 0 < form175 x)
    (h11 : form62 x < 0)
    (h12 : 0 < form41 x)
    (h13 : form1356 x ≤ 0)
    (h14 : 0 ≤ form1401 x)
    (h15 : 0 ≤ form1462 x)
    (h16 : form1578 x ≤ 0)
    (h17 : form1580 x ≤ 0)
    (h18 : 0 ≤ form1732 x)
    : False := by
  unfold form1576 form1575 form1436 form1201 form731 form719 form714 form524 form515 form246 form175 form62 form41 form1356 form1401 form1462 form1578 form1580 form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 7 * h2 + 5 * h3 + 5 * h4 + 2 * h5 + 1 * h6 + 7 * h7 + 4 * h8 + 2 * h9 + 1 * h10 + 5 * h11 + 2 * h12 + 3 * h13 + 7 * h14 + 2 * h15 + 5 * h16 + 4 * h17 + 4 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 822 would falsify these necessary sign disjuncts. -/
theorem conflict822 (x : Fin 35 → ℝ)
    (h0 : 0 < form1353 x)
    (h1 : 0 < form1240 x)
    (h2 : form1201 x < 0)
    (h3 : form1037 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form510 x)
    (h10 : 0 < form504 x)
    (h11 : 0 < form179 x)
    (h12 : form62 x < 0)
    (h13 : 0 ≤ form1036 x)
    (h14 : form1207 x ≤ 0)
    (h15 : form1356 x ≤ 0)
    (h16 : 0 ≤ form1401 x)
    (h17 : form1578 x ≤ 0)
    (h18 : 0 ≤ form1676 x)
    : False := by
  unfold form1353 form1240 form1201 form1037 form731 form719 form524 form522 form515 form510 form504 form179 form62 form1036 form1207 form1356 form1401 form1578 form1676 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 2 * h3 + 1 * h4 + 2 * h5 + 3 * h6 + 2 * h7 + 1 * h8 + 2 * h9 + 2 * h10 + 1 * h11 + 3 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 823 would falsify these necessary sign disjuncts. -/
theorem conflict823 (x : Fin 35 → ℝ)
    (h0 : form1330 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form515 x)
    (h5 : form464 x < 0)
    (h6 : 0 < form463 x)
    (h7 : 0 < form429 x)
    (h8 : 0 < form246 x)
    (h9 : 0 < form179 x)
    (h10 : form132 x < 0)
    (h11 : form62 x < 0)
    (h12 : 0 < form41 x)
    (h13 : 0 ≤ form1044 x)
    (h14 : 0 ≤ form1207 x)
    (h15 : form1356 x ≤ 0)
    (h16 : 0 ≤ form1378 x)
    (h17 : form1580 x ≤ 0)
    (h18 : 0 ≤ form1733 x)
    : False := by
  unfold form1330 form719 form524 form522 form515 form464 form463 form429 form246 form179 form132 form62 form41 form1044 form1207 form1356 form1378 form1580 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 3 * h0 + 3 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 4 * h5 + 3 * h6 + 4 * h7 + 4 * h8 + 1 * h9 + 7 * h10 + 4 * h11 + 1 * h12 + 3 * h13 + 4 * h14 + 4 * h15 + 2 * h16 + 1 * h17 + 2 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 824 would falsify these necessary sign disjuncts. -/
theorem conflict824 (x : Fin 35 → ℝ)
    (h0 : form1330 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form515 x)
    (h4 : form464 x < 0)
    (h5 : 0 < form463 x)
    (h6 : 0 < form429 x)
    (h7 : 0 < form246 x)
    (h8 : 0 < form179 x)
    (h9 : form132 x < 0)
    (h10 : form115 x < 0)
    (h11 : form62 x < 0)
    (h12 : 0 < form41 x)
    (h13 : 0 ≤ form1044 x)
    (h14 : 0 ≤ form1066 x)
    (h15 : 0 ≤ form1207 x)
    (h16 : form1356 x ≤ 0)
    (h17 : form1580 x ≤ 0)
    (h18 : 0 ≤ form1733 x)
    : False := by
  unfold form1330 form719 form524 form515 form464 form463 form429 form246 form179 form132 form115 form62 form41 form1044 form1066 form1207 form1356 form1580 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 3 * h0 + 4 * h1 + 1 * h2 + 1 * h3 + 4 * h4 + 2 * h5 + 4 * h6 + 7 * h7 + 1 * h8 + 7 * h9 + 1 * h10 + 4 * h11 + 1 * h12 + 3 * h13 + 3 * h14 + 4 * h15 + 4 * h16 + 1 * h17 + 2 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 825 would falsify these necessary sign disjuncts. -/
theorem conflict825 (x : Fin 35 → ℝ)
    (h0 : form1325 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form689 x)
    (h3 : 0 < form624 x)
    (h4 : 0 < form620 x)
    (h5 : 0 < form615 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form519 x)
    (h9 : 0 < form515 x)
    (h10 : 0 < form510 x)
    (h11 : 0 < form504 x)
    (h12 : 0 < form463 x)
    (h13 : 0 < form429 x)
    (h14 : 0 < form246 x)
    (h15 : form115 x < 0)
    (h16 : form78 x < 0)
    (h17 : form62 x < 0)
    (h18 : 0 < form41 x)
    : False := by
  unfold form1325 form719 form689 form624 form620 form615 form524 form522 form519 form515 form510 form504 form463 form429 form246 form115 form78 form62 form41 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 2 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 826 would falsify these necessary sign disjuncts. -/
theorem conflict826 (x : Fin 35 → ℝ)
    (h0 : 0 < form1240 x)
    (h1 : form1201 x < 0)
    (h2 : form1037 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form510 x)
    (h9 : 0 < form504 x)
    (h10 : 0 < form429 x)
    (h11 : 0 < form179 x)
    (h12 : 0 < form129 x)
    (h13 : form62 x < 0)
    (h14 : 0 < form41 x)
    (h15 : 0 ≤ form1036 x)
    (h16 : 0 ≤ form1401 x)
    (h17 : form1486 x ≤ 0)
    (h18 : form1578 x ≤ 0)
    : False := by
  unfold form1240 form1201 form1037 form731 form719 form524 form522 form515 form510 form504 form429 form179 form129 form62 form41 form1036 form1401 form1486 form1578 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 2 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 3 * h13 + 1 * h14 + 1 * h15 + 2 * h16 + 1 * h17 + 2 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 827 would falsify these necessary sign disjuncts. -/
theorem conflict827 (x : Fin 35 → ℝ)
    (h0 : form1201 x < 0)
    (h1 : 0 < form1070 x)
    (h2 : 0 < form924 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form429 x)
    (h9 : 0 < form179 x)
    (h10 : form62 x < 0)
    (h11 : form1191 x ≤ 0)
    (h12 : 0 ≤ form1207 x)
    (h13 : form1340 x ≤ 0)
    (h14 : 0 ≤ form1378 x)
    (h15 : 0 ≤ form1401 x)
    (h16 : form1578 x ≤ 0)
    (h17 : form1596 x ≤ 0)
    (h18 : form1732 x ≤ 0)
    : False := by
  unfold form1201 form1070 form924 form731 form719 form524 form522 form515 form429 form179 form62 form1191 form1207 form1340 form1378 form1401 form1578 form1596 form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 3 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 3 * h9 + 2 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 2 * h14 + 2 * h15 + 1 * h16 + 2 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 828 would falsify these necessary sign disjuncts. -/
theorem conflict828 (x : Fin 35 → ℝ)
    (h0 : form1201 x < 0)
    (h1 : form1037 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form510 x)
    (h8 : 0 < form504 x)
    (h9 : 0 < form179 x)
    (h10 : form62 x < 0)
    (h11 : 0 ≤ form1036 x)
    (h12 : 0 ≤ form1068 x)
    (h13 : form1340 x ≤ 0)
    (h14 : 0 ≤ form1378 x)
    (h15 : 0 ≤ form1401 x)
    (h16 : form1578 x ≤ 0)
    (h17 : 0 ≤ form1604 x)
    (h18 : form1732 x ≤ 0)
    : False := by
  unfold form1201 form1037 form731 form719 form524 form522 form515 form510 form504 form179 form62 form1036 form1068 form1340 form1378 form1401 form1578 form1604 form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 3 * h1 + 4 * h2 + 2 * h3 + 3 * h4 + 2 * h5 + 1 * h6 + 3 * h7 + 3 * h8 + 1 * h9 + 4 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 3 * h15 + 3 * h16 + 1 * h17 + 2 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 829 would falsify these necessary sign disjuncts. -/
theorem conflict829 (x : Fin 35 → ℝ)
    (h0 : form1201 x < 0)
    (h1 : 0 < form1030 x)
    (h2 : 0 < form924 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form429 x)
    (h9 : 0 < form179 x)
    (h10 : form62 x < 0)
    (h11 : form1191 x ≤ 0)
    (h12 : 0 ≤ form1207 x)
    (h13 : form1340 x ≤ 0)
    (h14 : 0 ≤ form1378 x)
    (h15 : 0 ≤ form1401 x)
    (h16 : form1578 x ≤ 0)
    (h17 : form1596 x ≤ 0)
    (h18 : form1732 x ≤ 0)
    : False := by
  unfold form1201 form1030 form924 form731 form719 form524 form522 form515 form429 form179 form62 form1191 form1207 form1340 form1378 form1401 form1578 form1596 form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 2 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 2 * h14 + 2 * h15 + 1 * h16 + 2 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 830 would falsify these necessary sign disjuncts. -/
theorem conflict830 (x : Fin 35 → ℝ)
    (h0 : form1201 x < 0)
    (h1 : 0 < form1029 x)
    (h2 : form955 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form510 x)
    (h8 : form62 x < 0)
    (h9 : 0 < form41 x)
    (h10 : form1028 x ≤ 0)
    (h11 : form1207 x ≤ 0)
    (h12 : form1340 x ≤ 0)
    (h13 : form1378 x ≤ 0)
    (h14 : 0 ≤ form1401 x)
    (h15 : 0 ≤ form1449 x)
    (h16 : form1578 x ≤ 0)
    (h17 : 0 ≤ form1604 x)
    (h18 : 0 ≤ form1668 x)
    : False := by
  unfold form1201 form1029 form955 form731 form719 form524 form522 form510 form62 form41 form1028 form1207 form1340 form1378 form1401 form1449 form1578 form1604 form1668 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 5 * h0 + 1 * h1 + 1 * h2 + 6 * h3 + 2 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 4 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 3 * h14 + 1 * h15 + 4 * h16 + 1 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 831 would falsify these necessary sign disjuncts. -/
theorem conflict831 (x : Fin 35 → ℝ)
    (h0 : 0 < form1068 x)
    (h1 : 0 < form1066 x)
    (h2 : form867 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form524 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form429 x)
    (h10 : form404 x < 0)
    (h11 : 0 < form246 x)
    (h12 : form62 x < 0)
    (h13 : 0 ≤ form1044 x)
    (h14 : form1065 x ≤ 0)
    (h15 : form1108 x ≤ 0)
    (h16 : 0 ≤ form1207 x)
    (h17 : form1356 x ≤ 0)
    (h18 : form1733 x ≤ 0)
    : False := by
  unfold form1068 form1066 form867 form731 form729 form719 form717 form524 form522 form429 form404 form246 form62 form1044 form1065 form1108 form1207 form1356 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 5 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 3 * h5 + 1 * h6 + 7 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 4 * h12 + 1 * h13 + 2 * h14 + 2 * h15 + 1 * h16 + 2 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 832 would falsify these necessary sign disjuncts. -/
theorem conflict832 (x : Fin 35 → ℝ)
    (h0 : 0 < form1066 x)
    (h1 : form1046 x < 0)
    (h2 : form793 x < 0)
    (h3 : 0 < form620 x)
    (h4 : 0 < form615 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form510 x)
    (h7 : 0 < form463 x)
    (h8 : 0 < form246 x)
    (h9 : form78 x < 0)
    (h10 : 0 < form15 x)
    (h11 : 0 ≤ form1044 x)
    (h12 : form1068 x ≤ 0)
    (h13 : 0 ≤ form1191 x)
    (h14 : form1486 x ≤ 0)
    (h15 : 0 ≤ form1504 x)
    (h16 : form1578 x ≤ 0)
    (h17 : form1733 x ≤ 0)
    (h18 : 0 ≤ form1812 x)
    : False := by
  unfold form1066 form1046 form793 form620 form615 form515 form510 form463 form246 form78 form15 form1044 form1068 form1191 form1486 form1504 form1578 form1733 form1812 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 6 * h2 + 4 * h3 + 4 * h4 + 3 * h5 + 6 * h6 + 1 * h7 + 5 * h8 + 3 * h9 + 2 * h10 + 3 * h11 + 4 * h12 + 1 * h13 + 4 * h14 + 4 * h15 + 4 * h16 + 4 * h17 + 3 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 833 would falsify these necessary sign disjuncts. -/
theorem conflict833 (x : Fin 35 → ℝ)
    (h0 : form955 x < 0)
    (h1 : form808 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form519 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form463 x)
    (h9 : 0 < form429 x)
    (h10 : 0 < form246 x)
    (h11 : 0 ≤ form1044 x)
    (h12 : 0 ≤ form1068 x)
    (h13 : form1108 x ≤ 0)
    (h14 : 0 ≤ form1370 x)
    (h15 : 0 ≤ form1480 x)
    (h16 : form1508 x ≤ 0)
    (h17 : form1578 x ≤ 0)
    (h18 : form1612 x ≤ 0)
    : False := by
  unfold form955 form808 form731 form719 form524 form522 form519 form515 form463 form429 form246 form1044 form1068 form1108 form1370 form1480 form1508 form1578 form1612 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 8 * h1 + 2 * h2 + 1 * h3 + 7 * h4 + 12 * h5 + 12 * h6 + 8 * h7 + 9 * h8 + 1 * h9 + 4 * h10 + 1 * h11 + 4 * h12 + 5 * h13 + 2 * h14 + 4 * h15 + 1 * h16 + 3 * h17 + 3 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 834 would falsify these necessary sign disjuncts. -/
theorem conflict834 (x : Fin 35 → ℝ)
    (h0 : form955 x < 0)
    (h1 : form808 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form463 x)
    (h7 : 0 < form429 x)
    (h8 : 0 < form246 x)
    (h9 : 0 < form179 x)
    (h10 : 0 < form129 x)
    (h11 : form62 x < 0)
    (h12 : 0 < form41 x)
    (h13 : form1028 x ≤ 0)
    (h14 : 0 ≤ form1124 x)
    (h15 : form1486 x ≤ 0)
    (h16 : 0 ≤ form1504 x)
    (h17 : form1578 x ≤ 0)
    (h18 : form1733 x ≤ 0)
    : False := by
  unfold form955 form808 form731 form719 form524 form515 form463 form429 form246 form179 form129 form62 form41 form1028 form1124 form1486 form1504 form1578 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 3 * h0 + 6 * h1 + 3 * h2 + 2 * h3 + 3 * h4 + 2 * h5 + 1 * h6 + 2 * h7 + 3 * h8 + 2 * h9 + 2 * h10 + 2 * h11 + 3 * h12 + 2 * h13 + 1 * h14 + 1 * h15 + 2 * h16 + 2 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 835 would falsify these necessary sign disjuncts. -/
theorem conflict835 (x : Fin 35 → ℝ)
    (h0 : form955 x < 0)
    (h1 : form808 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form463 x)
    (h7 : 0 < form429 x)
    (h8 : 0 < form246 x)
    (h9 : 0 < form179 x)
    (h10 : 0 < form129 x)
    (h11 : form62 x < 0)
    (h12 : 0 < form41 x)
    (h13 : form1028 x ≤ 0)
    (h14 : 0 ≤ form1124 x)
    (h15 : 0 ≤ form1504 x)
    (h16 : form1578 x ≤ 0)
    (h17 : form1684 x ≤ 0)
    (h18 : form1733 x ≤ 0)
    : False := by
  unfold form955 form808 form731 form719 form524 form515 form463 form429 form246 form179 form129 form62 form41 form1028 form1124 form1504 form1578 form1684 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 3 * h0 + 8 * h1 + 3 * h2 + 2 * h3 + 4 * h4 + 2 * h5 + 1 * h6 + 2 * h7 + 3 * h8 + 2 * h9 + 2 * h10 + 3 * h11 + 4 * h12 + 2 * h13 + 1 * h14 + 2 * h15 + 2 * h16 + 1 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 836 would falsify these necessary sign disjuncts. -/
theorem conflict836 (x : Fin 35 → ℝ)
    (h0 : 0 < form909 x)
    (h1 : form824 x < 0)
    (h2 : 0 < form734 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form524 x)
    (h8 : 0 < form522 x)
    (h9 : form464 x < 0)
    (h10 : 0 < form429 x)
    (h11 : 0 < form246 x)
    (h12 : 0 < form41 x)
    (h13 : 0 ≤ form1066 x)
    (h14 : form1132 x ≤ 0)
    (h15 : form1356 x ≤ 0)
    (h16 : form1401 x ≤ 0)
    (h17 : 0 ≤ form1504 x)
    (h18 : form1612 x ≤ 0)
    : False := by
  unfold form909 form824 form734 form731 form729 form719 form717 form524 form522 form464 form429 form246 form41 form1066 form1132 form1356 form1401 form1504 form1612 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 3 * h3 + 2 * h4 + 3 * h5 + 2 * h6 + 3 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 3 * h11 + 1 * h12 + 3 * h13 + 1 * h14 + 3 * h15 + 1 * h16 + 3 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 837 would falsify these necessary sign disjuncts. -/
theorem conflict837 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form689 x)
    (h2 : 0 < form624 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form519 x)
    (h6 : 0 < form515 x)
    (h7 : form464 x < 0)
    (h8 : 0 < form463 x)
    (h9 : 0 < form429 x)
    (h10 : form404 x < 0)
    (h11 : 0 < form179 x)
    (h12 : 0 < form175 x)
    (h13 : form132 x < 0)
    (h14 : form115 x < 0)
    (h15 : form78 x < 0)
    (h16 : form62 x < 0)
    (h17 : 0 < form41 x)
    (h18 : 0 ≤ form1746 x)
    : False := by
  unfold form719 form689 form624 form524 form522 form519 form515 form464 form463 form429 form404 form179 form175 form132 form115 form78 form62 form41 form1746 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 3 * h4 + 3 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 2 * h14 + 1 * h15 + 2 * h16 + 1 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 838 would falsify these necessary sign disjuncts. -/
theorem conflict838 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form689 x)
    (h2 : 0 < form624 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form519 x)
    (h6 : 0 < form515 x)
    (h7 : form464 x < 0)
    (h8 : 0 < form463 x)
    (h9 : 0 < form429 x)
    (h10 : form404 x < 0)
    (h11 : 0 < form179 x)
    (h12 : 0 < form175 x)
    (h13 : form132 x < 0)
    (h14 : form115 x < 0)
    (h15 : form78 x < 0)
    (h16 : form62 x < 0)
    (h17 : 0 < form41 x)
    (h18 : 0 ≤ form1793 x)
    : False := by
  unfold form719 form689 form624 form524 form522 form519 form515 form464 form463 form429 form404 form179 form175 form132 form115 form78 form62 form41 form1793 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 3 * h3 + 3 * h4 + 3 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 2 * h14 + 1 * h15 + 3 * h16 + 1 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 839 would falsify these necessary sign disjuncts. -/
theorem conflict839 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form624 x)
    (h2 : 0 < form620 x)
    (h3 : 0 < form615 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form510 x)
    (h7 : form464 x < 0)
    (h8 : 0 < form429 x)
    (h9 : form404 x < 0)
    (h10 : 0 < form246 x)
    (h11 : 0 < form179 x)
    (h12 : form115 x < 0)
    (h13 : form62 x < 0)
    (h14 : 0 < form41 x)
    (h15 : 0 ≤ form1066 x)
    (h16 : form1348 x ≤ 0)
    (h17 : 0 ≤ form1704 x)
    (h18 : form1733 x ≤ 0)
    : False := by
  unfold form719 form624 form620 form615 form524 form515 form510 form464 form429 form404 form246 form179 form115 form62 form41 form1066 form1348 form1704 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 4 * h8 + 1 * h9 + 4 * h10 + 1 * h11 + 2 * h12 + 1 * h13 + 1 * h14 + 3 * h15 + 1 * h16 + 2 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 840 would falsify these necessary sign disjuncts. -/
theorem conflict840 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form624 x)
    (h2 : 0 < form620 x)
    (h3 : 0 < form615 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form510 x)
    (h7 : form464 x < 0)
    (h8 : 0 < form429 x)
    (h9 : form404 x < 0)
    (h10 : 0 < form246 x)
    (h11 : form115 x < 0)
    (h12 : form62 x < 0)
    (h13 : 0 < form41 x)
    (h14 : 0 ≤ form1066 x)
    (h15 : form1076 x ≤ 0)
    (h16 : form1332 x ≤ 0)
    (h17 : 0 ≤ form1704 x)
    (h18 : form1733 x ≤ 0)
    : False := by
  unfold form719 form624 form620 form615 form524 form515 form510 form464 form429 form404 form246 form115 form62 form41 form1066 form1076 form1332 form1704 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 3 * h0 + 3 * h1 + 2 * h2 + 2 * h3 + 4 * h4 + 2 * h5 + 2 * h6 + 1 * h7 + 7 * h8 + 3 * h9 + 7 * h10 + 3 * h11 + 1 * h12 + 2 * h13 + 6 * h14 + 1 * h15 + 1 * h16 + 4 * h17 + 3 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 841 would falsify these necessary sign disjuncts. -/
theorem conflict841 (x : Fin 35 → ℝ)
    (h0 : 0 < form624 x)
    (h1 : 0 < form620 x)
    (h2 : 0 < form615 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form519 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form510 x)
    (h8 : form464 x < 0)
    (h9 : 0 < form429 x)
    (h10 : 0 < form246 x)
    (h11 : 0 < form179 x)
    (h12 : 0 < form175 x)
    (h13 : form132 x < 0)
    (h14 : 0 < form41 x)
    (h15 : form1332 x ≤ 0)
    (h16 : form1401 x ≤ 0)
    (h17 : 0 ≤ form1504 x)
    (h18 : form1612 x ≤ 0)
    : False := by
  unfold form624 form620 form615 form524 form522 form519 form515 form510 form464 form429 form246 form179 form175 form132 form41 form1332 form1401 form1504 form1612 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 4 * h5 + 3 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 3 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 3 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 842 would falsify these necessary sign disjuncts. -/
theorem conflict842 (x : Fin 35 → ℝ)
    (h0 : form1734 x < 0)
    (h1 : form1733 x < 0)
    (h2 : 0 < form1337 x)
    (h3 : 0 < form1240 x)
    (h4 : form1201 x < 0)
    (h5 : 0 < form731 x)
    (h6 : 0 < form729 x)
    (h7 : 0 < form719 x)
    (h8 : 0 < form717 x)
    (h9 : 0 < form524 x)
    (h10 : 0 < form522 x)
    (h11 : 0 < form429 x)
    (h12 : 0 < form179 x)
    (h13 : 0 < form175 x)
    (h14 : form62 x < 0)
    (h15 : form1340 x ≤ 0)
    (h16 : form1370 x ≤ 0)
    (h17 : 0 ≤ form1401 x)
    (h18 : form1578 x ≤ 0)
    (h19 : 0 ≤ form1732 x)
    : False := by
  unfold form1734 form1733 form1337 form1240 form1201 form731 form729 form719 form717 form524 form522 form429 form179 form175 form62 form1340 form1370 form1401 form1578 form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 3 * h1 + 1 * h2 + 2 * h3 + 4 * h4 + 4 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 7 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 6 * h14 + 2 * h15 + 1 * h16 + 3 * h17 + 3 * h18 + 2 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 843 would falsify these necessary sign disjuncts. -/
theorem conflict843 (x : Fin 35 → ℝ)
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
    (h10 : 0 < form179 x)
    (h11 : 0 < form129 x)
    (h12 : form62 x < 0)
    (h13 : 0 < form41 x)
    (h14 : form1044 x ≤ 0)
    (h15 : 0 ≤ form1378 x)
    (h16 : form1484 x ≤ 0)
    (h17 : 0 ≤ form1504 x)
    (h18 : form1578 x ≤ 0)
    (h19 : form1733 x ≤ 0)
    : False := by
  unfold form1734 form1732 form955 form808 form731 form719 form524 form515 form429 form246 form179 form129 form62 form41 form1044 form1378 form1484 form1504 form1578 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 3 * h2 + 8 * h3 + 3 * h4 + 3 * h5 + 8 * h6 + 4 * h7 + 1 * h8 + 3 * h9 + 1 * h10 + 1 * h11 + 3 * h12 + 3 * h13 + 1 * h14 + 3 * h15 + 1 * h16 + 3 * h17 + 3 * h18 + 4 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 844 would falsify these necessary sign disjuncts. -/
theorem conflict844 (x : Fin 35 → ℝ)
    (h0 : form1734 x < 0)
    (h1 : 0 < form1732 x)
    (h2 : form920 x < 0)
    (h3 : 0 < form615 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form510 x)
    (h8 : 0 < form463 x)
    (h9 : 0 < form429 x)
    (h10 : 0 < form246 x)
    (h11 : 0 < form129 x)
    (h12 : form78 x < 0)
    (h13 : form62 x < 0)
    (h14 : 0 ≤ form1044 x)
    (h15 : form1108 x ≤ 0)
    (h16 : 0 ≤ form1425 x)
    (h17 : form1486 x ≤ 0)
    (h18 : form1578 x ≤ 0)
    (h19 : form1733 x ≤ 0)
    : False := by
  unfold form1734 form1732 form920 form615 form524 form522 form515 form510 form463 form429 form246 form129 form78 form62 form1044 form1108 form1425 form1486 form1578 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 3 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 2 * h15 + 1 * h16 + 1 * h17 + 1 * h18 + 2 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 845 would falsify these necessary sign disjuncts. -/
theorem conflict845 (x : Fin 35 → ℝ)
    (h0 : form1734 x < 0)
    (h1 : 0 < form1732 x)
    (h2 : 0 < form615 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form510 x)
    (h7 : 0 < form463 x)
    (h8 : 0 < form429 x)
    (h9 : 0 < form246 x)
    (h10 : 0 < form129 x)
    (h11 : form78 x < 0)
    (h12 : form62 x < 0)
    (h13 : form920 x ≤ 0)
    (h14 : 0 ≤ form1044 x)
    (h15 : form1108 x ≤ 0)
    (h16 : 0 ≤ form1425 x)
    (h17 : form1486 x ≤ 0)
    (h18 : form1578 x ≤ 0)
    (h19 : form1733 x ≤ 0)
    : False := by
  unfold form1734 form1732 form615 form524 form522 form515 form510 form463 form429 form246 form129 form78 form62 form920 form1044 form1108 form1425 form1486 form1578 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 3 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 2 * h15 + 1 * h16 + 1 * h17 + 1 * h18 + 2 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 846 would falsify these necessary sign disjuncts. -/
theorem conflict846 (x : Fin 35 → ℝ)
    (h0 : form1734 x < 0)
    (h1 : form955 x < 0)
    (h2 : form922 x < 0)
    (h3 : form808 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form615 x)
    (h7 : 0 < form524 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form510 x)
    (h10 : 0 < form429 x)
    (h11 : 0 < form246 x)
    (h12 : 0 < form179 x)
    (h13 : form62 x < 0)
    (h14 : 0 < form41 x)
    (h15 : form1028 x ≤ 0)
    (h16 : form1401 x ≤ 0)
    (h17 : form1486 x ≤ 0)
    (h18 : form1578 x ≤ 0)
    (h19 : 0 ≤ form1612 x)
    : False := by
  unfold form1734 form955 form922 form808 form731 form719 form615 form524 form522 form510 form429 form246 form179 form62 form41 form1028 form1401 form1486 form1578 form1612 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 4 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 4 * h13 + 2 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 2 * h18 + 3 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 847 would falsify these necessary sign disjuncts. -/
theorem conflict847 (x : Fin 35 → ℝ)
    (h0 : form1733 x < 0)
    (h1 : form1201 x < 0)
    (h2 : form1037 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form510 x)
    (h9 : 0 < form504 x)
    (h10 : 0 < form429 x)
    (h11 : 0 < form179 x)
    (h12 : 0 < form129 x)
    (h13 : form62 x < 0)
    (h14 : 0 < form41 x)
    (h15 : 0 ≤ form1378 x)
    (h16 : 0 ≤ form1401 x)
    (h17 : form1486 x ≤ 0)
    (h18 : form1578 x ≤ 0)
    (h19 : form1732 x ≤ 0)
    : False := by
  unfold form1733 form1201 form1037 form731 form719 form524 form522 form515 form510 form504 form429 form179 form129 form62 form41 form1378 form1401 form1486 form1578 form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 2 * h3 + 2 * h4 + 3 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 3 * h13 + 1 * h14 + 2 * h15 + 2 * h16 + 1 * h17 + 2 * h18 + 1 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 848 would falsify these necessary sign disjuncts. -/
theorem conflict848 (x : Fin 35 → ℝ)
    (h0 : 0 < form1732 x)
    (h1 : 0 < form1577 x)
    (h2 : 0 < form1576 x)
    (h3 : 0 < form1575 x)
    (h4 : form1109 x < 0)
    (h5 : 0 < form731 x)
    (h6 : 0 < form714 x)
    (h7 : 0 < form524 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form515 x)
    (h10 : 0 < form510 x)
    (h11 : 0 < form504 x)
    (h12 : 0 < form246 x)
    (h13 : 0 < form129 x)
    (h14 : form62 x < 0)
    (h15 : form1044 x ≤ 0)
    (h16 : 0 ≤ form1356 x)
    (h17 : form1578 x ≤ 0)
    (h18 : form1684 x ≤ 0)
    (h19 : form1733 x ≤ 0)
    : False := by
  unfold form1732 form1577 form1576 form1575 form1109 form731 form714 form524 form522 form515 form510 form504 form246 form129 form62 form1044 form1356 form1578 form1684 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 3 * h4 + 1 * h5 + 1 * h6 + 4 * h7 + 1 * h8 + 6 * h9 + 3 * h10 + 3 * h11 + 2 * h12 + 3 * h13 + 1 * h14 + 1 * h15 + 4 * h16 + 3 * h17 + 5 * h18 + 7 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 849 would falsify these necessary sign disjuncts. -/
theorem conflict849 (x : Fin 35 → ℝ)
    (h0 : 0 < form1732 x)
    (h1 : form1378 x < 0)
    (h2 : 0 < form1044 x)
    (h3 : form955 x < 0)
    (h4 : 0 < form909 x)
    (h5 : form808 x < 0)
    (h6 : 0 < form734 x)
    (h7 : 0 < form731 x)
    (h8 : 0 < form719 x)
    (h9 : 0 < form689 x)
    (h10 : 0 < form522 x)
    (h11 : 0 < form515 x)
    (h12 : form464 x < 0)
    (h13 : 0 < form429 x)
    (h14 : 0 < form246 x)
    (h15 : 0 < form41 x)
    (h16 : form1028 x ≤ 0)
    (h17 : form1401 x ≤ 0)
    (h18 : 0 ≤ form1504 x)
    (h19 : form1733 x ≤ 0)
    : False := by
  unfold form1732 form1378 form1044 form955 form909 form808 form734 form731 form719 form689 form522 form515 form464 form429 form246 form41 form1028 form1401 form1504 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 6 * h0 + 5 * h1 + 2 * h2 + 7 * h3 + 2 * h4 + 2 * h5 + 2 * h6 + 9 * h7 + 4 * h8 + 4 * h9 + 1 * h10 + 3 * h11 + 1 * h12 + 2 * h13 + 5 * h14 + 3 * h15 + 2 * h16 + 5 * h17 + 5 * h18 + 1 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 850 would falsify these necessary sign disjuncts. -/
theorem conflict850 (x : Fin 35 → ℝ)
    (h0 : 0 < form1732 x)
    (h1 : form1046 x < 0)
    (h2 : 0 < form719 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form510 x)
    (h7 : form464 x < 0)
    (h8 : 0 < form463 x)
    (h9 : 0 < form429 x)
    (h10 : form404 x < 0)
    (h11 : form132 x < 0)
    (h12 : form78 x < 0)
    (h13 : form62 x < 0)
    (h14 : 0 ≤ form1044 x)
    (h15 : 0 ≤ form1068 x)
    (h16 : form1108 x ≤ 0)
    (h17 : form1215 x ≤ 0)
    (h18 : 0 ≤ form1338 x)
    (h19 : form1733 x ≤ 0)
    : False := by
  unfold form1732 form1046 form719 form524 form522 form515 form510 form464 form463 form429 form404 form132 form78 form62 form1044 form1068 form1108 form1215 form1338 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 6 * h0 + 4 * h1 + 1 * h2 + 11 * h3 + 8 * h4 + 2 * h5 + 4 * h6 + 1 * h7 + 6 * h8 + 4 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 4 * h14 + 1 * h15 + 2 * h16 + 3 * h17 + 1 * h18 + 8 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 851 would falsify these necessary sign disjuncts. -/
theorem conflict851 (x : Fin 35 → ℝ)
    (h0 : 0 < form1732 x)
    (h1 : form1046 x < 0)
    (h2 : 0 < form689 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form510 x)
    (h7 : form464 x < 0)
    (h8 : 0 < form463 x)
    (h9 : 0 < form429 x)
    (h10 : form404 x < 0)
    (h11 : form132 x < 0)
    (h12 : form62 x < 0)
    (h13 : 0 ≤ form1044 x)
    (h14 : 0 ≤ form1068 x)
    (h15 : form1108 x ≤ 0)
    (h16 : 0 ≤ form1338 x)
    (h17 : form1356 x ≤ 0)
    (h18 : 0 ≤ form1704 x)
    (h19 : form1733 x ≤ 0)
    : False := by
  unfold form1732 form1046 form689 form524 form522 form515 form510 form464 form463 form429 form404 form132 form62 form1044 form1068 form1108 form1338 form1356 form1704 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 1 * h1 + 1 * h2 + 9 * h3 + 7 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 5 * h8 + 2 * h9 + 2 * h10 + 1 * h11 + 2 * h12 + 1 * h13 + 1 * h14 + 2 * h15 + 1 * h16 + 1 * h17 + 1 * h18 + 5 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 852 would falsify these necessary sign disjuncts. -/
theorem conflict852 (x : Fin 35 → ℝ)
    (h0 : 0 < form1732 x)
    (h1 : form955 x < 0)
    (h2 : form808 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form624 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form463 x)
    (h9 : 0 < form429 x)
    (h10 : 0 < form246 x)
    (h11 : 0 < form179 x)
    (h12 : 0 < form129 x)
    (h13 : 0 < form41 x)
    (h14 : form1028 x ≤ 0)
    (h15 : 0 ≤ form1124 x)
    (h16 : form1494 x ≤ 0)
    (h17 : 0 ≤ form1504 x)
    (h18 : form1578 x ≤ 0)
    (h19 : form1733 x ≤ 0)
    : False := by
  unfold form1732 form955 form808 form731 form719 form624 form524 form515 form463 form429 form246 form179 form129 form41 form1028 form1124 form1494 form1504 form1578 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 4 * h1 + 8 * h2 + 4 * h3 + 3 * h4 + 1 * h5 + 5 * h6 + 4 * h7 + 1 * h8 + 2 * h9 + 5 * h10 + 1 * h11 + 1 * h12 + 2 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 3 * h17 + 3 * h18 + 4 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 853 would falsify these necessary sign disjuncts. -/
theorem conflict853 (x : Fin 35 → ℝ)
    (h0 : 0 < form1732 x)
    (h1 : form955 x < 0)
    (h2 : form808 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form624 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form429 x)
    (h9 : 0 < form246 x)
    (h10 : 0 < form179 x)
    (h11 : 0 < form175 x)
    (h12 : 0 < form129 x)
    (h13 : form62 x < 0)
    (h14 : 0 < form41 x)
    (h15 : form1332 x ≤ 0)
    (h16 : 0 ≤ form1378 x)
    (h17 : 0 ≤ form1504 x)
    (h18 : form1578 x ≤ 0)
    (h19 : form1733 x ≤ 0)
    : False := by
  unfold form1732 form955 form808 form731 form719 form624 form524 form515 form429 form246 form179 form175 form129 form62 form41 form1332 form1378 form1504 form1578 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 3 * h0 + 3 * h1 + 6 * h2 + 3 * h3 + 2 * h4 + 1 * h5 + 6 * h6 + 3 * h7 + 1 * h8 + 3 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 2 * h14 + 1 * h15 + 1 * h16 + 3 * h17 + 2 * h18 + 4 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 854 would falsify these necessary sign disjuncts. -/
theorem conflict854 (x : Fin 35 → ℝ)
    (h0 : 0 < form1732 x)
    (h1 : form955 x < 0)
    (h2 : form808 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form624 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form429 x)
    (h9 : 0 < form246 x)
    (h10 : 0 < form179 x)
    (h11 : 0 < form175 x)
    (h12 : 0 < form129 x)
    (h13 : form62 x < 0)
    (h14 : 0 < form41 x)
    (h15 : 0 ≤ form1378 x)
    (h16 : form1460 x ≤ 0)
    (h17 : 0 ≤ form1504 x)
    (h18 : form1578 x ≤ 0)
    (h19 : form1733 x ≤ 0)
    : False := by
  unfold form1732 form955 form808 form731 form719 form624 form524 form515 form429 form246 form179 form175 form129 form62 form41 form1378 form1460 form1504 form1578 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 4 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 4 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 2 * h13 + 2 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 1 * h18 + 2 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 855 would falsify these necessary sign disjuncts. -/
theorem conflict855 (x : Fin 35 → ℝ)
    (h0 : 0 < form1596 x)
    (h1 : form1225 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form620 x)
    (h5 : 0 < form615 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form510 x)
    (h9 : 0 < form463 x)
    (h10 : 0 < form175 x)
    (h11 : form62 x < 0)
    (h12 : 0 < form41 x)
    (h13 : form1340 x ≤ 0)
    (h14 : 0 ≤ form1378 x)
    (h15 : 0 ≤ form1425 x)
    (h16 : form1484 x ≤ 0)
    (h17 : form1578 x ≤ 0)
    (h18 : form1733 x ≤ 0)
    (h19 : 0 ≤ form1796 x)
    : False := by
  unfold form1596 form1225 form731 form719 form620 form615 form524 form522 form510 form463 form175 form62 form41 form1340 form1378 form1425 form1484 form1578 form1733 form1796 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 7 * h1 + 7 * h2 + 4 * h3 + 1 * h4 + 1 * h5 + 8 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 8 * h11 + 2 * h12 + 2 * h13 + 3 * h14 + 5 * h15 + 1 * h16 + 6 * h17 + 3 * h18 + 2 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 856 would falsify these necessary sign disjuncts. -/
theorem conflict856 (x : Fin 35 → ℝ)
    (h0 : 0 < form1577 x)
    (h1 : form1109 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form519 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form510 x)
    (h8 : 0 < form504 x)
    (h9 : 0 < form463 x)
    (h10 : 0 < form429 x)
    (h11 : 0 < form246 x)
    (h12 : 0 ≤ form1044 x)
    (h13 : 0 ≤ form1068 x)
    (h14 : 0 ≤ form1108 x)
    (h15 : form1340 x ≤ 0)
    (h16 : 0 ≤ form1354 x)
    (h17 : 0 ≤ form1480 x)
    (h18 : form1578 x ≤ 0)
    (h19 : form1612 x ≤ 0)
    : False := by
  unfold form1577 form1109 form731 form719 form522 form519 form515 form510 form504 form463 form429 form246 form1044 form1068 form1108 form1340 form1354 form1480 form1578 form1612 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 5 * h1 + 4 * h2 + 2 * h3 + 4 * h4 + 4 * h5 + 6 * h6 + 5 * h7 + 5 * h8 + 7 * h9 + 1 * h10 + 4 * h11 + 1 * h12 + 2 * h13 + 2 * h14 + 1 * h15 + 1 * h16 + 3 * h17 + 3 * h18 + 5 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 857 would falsify these necessary sign disjuncts. -/
theorem conflict857 (x : Fin 35 → ℝ)
    (h0 : 0 < form1577 x)
    (h1 : form1109 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form519 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form510 x)
    (h8 : 0 < form504 x)
    (h9 : 0 < form463 x)
    (h10 : 0 < form429 x)
    (h11 : 0 < form246 x)
    (h12 : 0 ≤ form1044 x)
    (h13 : 0 ≤ form1068 x)
    (h14 : 0 ≤ form1108 x)
    (h15 : form1340 x ≤ 0)
    (h16 : 0 ≤ form1449 x)
    (h17 : 0 ≤ form1480 x)
    (h18 : form1578 x ≤ 0)
    (h19 : form1612 x ≤ 0)
    : False := by
  unfold form1577 form1109 form731 form719 form522 form519 form515 form510 form504 form463 form429 form246 form1044 form1068 form1108 form1340 form1449 form1480 form1578 form1612 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 4 * h1 + 4 * h2 + 2 * h3 + 3 * h4 + 3 * h5 + 5 * h6 + 4 * h7 + 4 * h8 + 6 * h9 + 1 * h10 + 4 * h11 + 1 * h12 + 1 * h13 + 2 * h14 + 1 * h15 + 1 * h16 + 3 * h17 + 3 * h18 + 5 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 858 would falsify these necessary sign disjuncts. -/
theorem conflict858 (x : Fin 35 → ℝ)
    (h0 : form1486 x < 0)
    (h1 : form955 x < 0)
    (h2 : form808 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form429 x)
    (h8 : 0 < form246 x)
    (h9 : 0 < form179 x)
    (h10 : form62 x < 0)
    (h11 : 0 < form41 x)
    (h12 : form1028 x ≤ 0)
    (h13 : 0 ≤ form1066 x)
    (h14 : 0 ≤ form1076 x)
    (h15 : 0 ≤ form1207 x)
    (h16 : form1356 x ≤ 0)
    (h17 : 0 ≤ form1504 x)
    (h18 : form1578 x ≤ 0)
    (h19 : form1733 x ≤ 0)
    : False := by
  unfold form1486 form955 form808 form731 form719 form524 form515 form429 form246 form179 form62 form41 form1028 form1066 form1076 form1207 form1356 form1504 form1578 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 3 * h1 + 8 * h2 + 3 * h3 + 3 * h4 + 5 * h5 + 2 * h6 + 2 * h7 + 5 * h8 + 2 * h9 + 3 * h10 + 2 * h11 + 1 * h12 + 2 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 2 * h17 + 3 * h18 + 1 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 859 would falsify these necessary sign disjuncts. -/
theorem conflict859 (x : Fin 35 → ℝ)
    (h0 : form1378 x < 0)
    (h1 : form1336 x < 0)
    (h2 : form1201 x < 0)
    (h3 : 0 < form976 x)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form429 x)
    (h10 : 0 < form246 x)
    (h11 : 0 < form179 x)
    (h12 : 0 < form129 x)
    (h13 : form78 x < 0)
    (h14 : form62 x < 0)
    (h15 : 0 < form41 x)
    (h16 : 0 < form6 x)
    (h17 : form1332 x ≤ 0)
    (h18 : 0 ≤ form1504 x)
    (h19 : form1578 x ≤ 0)
    : False := by
  unfold form1378 form1336 form1201 form976 form731 form729 form524 form522 form515 form429 form246 form179 form129 form78 form62 form41 form6 form1332 form1504 form1578 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 3 * h0 + 2 * h1 + 6 * h2 + 7 * h3 + 11 * h4 + 5 * h5 + 7 * h6 + 7 * h7 + 2 * h8 + 4 * h9 + 2 * h10 + 4 * h11 + 2 * h12 + 5 * h13 + 9 * h14 + 6 * h15 + 2 * h16 + 2 * h17 + 7 * h18 + 3 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 860 would falsify these necessary sign disjuncts. -/
theorem conflict860 (x : Fin 35 → ℝ)
    (h0 : form1330 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form624 x)
    (h3 : 0 < form620 x)
    (h4 : 0 < form615 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form510 x)
    (h7 : form464 x < 0)
    (h8 : 0 < form463 x)
    (h9 : 0 < form429 x)
    (h10 : 0 < form246 x)
    (h11 : 0 < form179 x)
    (h12 : form132 x < 0)
    (h13 : form62 x < 0)
    (h14 : 0 < form41 x)
    (h15 : 0 ≤ form1044 x)
    (h16 : 0 ≤ form1207 x)
    (h17 : form1348 x ≤ 0)
    (h18 : form1356 x ≤ 0)
    (h19 : 0 ≤ form1733 x)
    : False := by
  unfold form1330 form719 form624 form620 form615 form522 form510 form464 form463 form429 form246 form179 form132 form62 form41 form1044 form1207 form1348 form1356 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 3 * h7 + 3 * h8 + 4 * h9 + 2 * h10 + 1 * h11 + 3 * h12 + 3 * h13 + 2 * h14 + 2 * h15 + 2 * h16 + 1 * h17 + 2 * h18 + 2 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 861 would falsify these necessary sign disjuncts. -/
theorem conflict861 (x : Fin 35 → ℝ)
    (h0 : 0 < form1240 x)
    (h1 : form1201 x < 0)
    (h2 : form1037 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form510 x)
    (h9 : 0 < form504 x)
    (h10 : 0 < form179 x)
    (h11 : form62 x < 0)
    (h12 : 0 < form41 x)
    (h13 : 0 ≤ form1036 x)
    (h14 : form1207 x ≤ 0)
    (h15 : form1356 x ≤ 0)
    (h16 : 0 ≤ form1401 x)
    (h17 : 0 ≤ form1449 x)
    (h18 : form1578 x ≤ 0)
    (h19 : 0 ≤ form1676 x)
    : False := by
  unfold form1240 form1201 form1037 form731 form719 form524 form522 form515 form510 form504 form179 form62 form41 form1036 form1207 form1356 form1401 form1449 form1578 form1676 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 4 * h1 + 2 * h2 + 4 * h3 + 3 * h4 + 4 * h5 + 2 * h6 + 1 * h7 + 2 * h8 + 2 * h9 + 1 * h10 + 5 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 3 * h16 + 1 * h17 + 3 * h18 + 1 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 862 would falsify these necessary sign disjuncts. -/
theorem conflict862 (x : Fin 35 → ℝ)
    (h0 : form1225 x < 0)
    (h1 : form955 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form246 x)
    (h7 : form62 x < 0)
    (h8 : 0 < form41 x)
    (h9 : 0 ≤ form1044 x)
    (h10 : form1068 x ≤ 0)
    (h11 : form1340 x ≤ 0)
    (h12 : 0 ≤ form1378 x)
    (h13 : 0 ≤ form1425 x)
    (h14 : 0 ≤ form1449 x)
    (h15 : form1486 x ≤ 0)
    (h16 : form1578 x ≤ 0)
    (h17 : 0 ≤ form1604 x)
    (h18 : 0 ≤ form1685 x)
    (h19 : form1733 x ≤ 0)
    : False := by
  unfold form1225 form955 form731 form719 form524 form515 form246 form62 form41 form1044 form1068 form1340 form1378 form1425 form1449 form1486 form1578 form1604 form1685 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 14 * h0 + 4 * h1 + 18 * h2 + 9 * h3 + 8 * h4 + 1 * h5 + 2 * h6 + 10 * h7 + 1 * h8 + 2 * h9 + 2 * h10 + 4 * h11 + 2 * h12 + 11 * h13 + 2 * h14 + 1 * h15 + 13 * h16 + 2 * h17 + 1 * h18 + 4 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 863 would falsify these necessary sign disjuncts. -/
theorem conflict863 (x : Fin 35 → ℝ)
    (h0 : form1201 x < 0)
    (h1 : 0 < form1029 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form510 x)
    (h9 : 0 < form179 x)
    (h10 : form62 x < 0)
    (h11 : form1028 x ≤ 0)
    (h12 : 0 ≤ form1207 x)
    (h13 : form1340 x ≤ 0)
    (h14 : 0 ≤ form1378 x)
    (h15 : 0 ≤ form1401 x)
    (h16 : form1486 x ≤ 0)
    (h17 : form1578 x ≤ 0)
    (h18 : 0 ≤ form1604 x)
    (h19 : form1732 x ≤ 0)
    : False := by
  unfold form1201 form1029 form731 form729 form719 form717 form524 form522 form510 form179 form62 form1028 form1207 form1340 form1378 form1401 form1486 form1578 form1604 form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 5 * h0 + 3 * h1 + 6 * h2 + 1 * h3 + 3 * h4 + 1 * h5 + 4 * h6 + 2 * h7 + 3 * h8 + 1 * h9 + 5 * h10 + 3 * h11 + 1 * h12 + 3 * h13 + 2 * h14 + 4 * h15 + 1 * h16 + 5 * h17 + 1 * h18 + 3 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 864 would falsify these necessary sign disjuncts. -/
theorem conflict864 (x : Fin 35 → ℝ)
    (h0 : form1201 x < 0)
    (h1 : 0 < form1029 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form510 x)
    (h9 : 0 < form179 x)
    (h10 : form62 x < 0)
    (h11 : form1028 x ≤ 0)
    (h12 : 0 ≤ form1207 x)
    (h13 : form1340 x ≤ 0)
    (h14 : 0 ≤ form1378 x)
    (h15 : 0 ≤ form1401 x)
    (h16 : form1578 x ≤ 0)
    (h17 : 0 ≤ form1604 x)
    (h18 : form1652 x ≤ 0)
    (h19 : form1732 x ≤ 0)
    : False := by
  unfold form1201 form1029 form731 form729 form719 form717 form524 form522 form510 form179 form62 form1028 form1207 form1340 form1378 form1401 form1578 form1604 form1652 form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 5 * h0 + 3 * h1 + 6 * h2 + 1 * h3 + 3 * h4 + 1 * h5 + 4 * h6 + 2 * h7 + 3 * h8 + 1 * h9 + 5 * h10 + 3 * h11 + 1 * h12 + 3 * h13 + 2 * h14 + 4 * h15 + 4 * h16 + 1 * h17 + 1 * h18 + 3 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 865 would falsify these necessary sign disjuncts. -/
theorem conflict865 (x : Fin 35 → ℝ)
    (h0 : form1109 x < 0)
    (h1 : 0 < form1069 x)
    (h2 : form955 x < 0)
    (h3 : form808 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form510 x)
    (h9 : 0 < form504 x)
    (h10 : 0 < form463 x)
    (h11 : 0 < form429 x)
    (h12 : 0 < form179 x)
    (h13 : 0 < form129 x)
    (h14 : form115 x < 0)
    (h15 : form62 x < 0)
    (h16 : form1028 x ≤ 0)
    (h17 : 0 ≤ form1044 x)
    (h18 : 0 ≤ form1068 x)
    (h19 : 0 ≤ form1733 x)
    : False := by
  unfold form1109 form1069 form955 form808 form731 form719 form524 form515 form510 form504 form463 form429 form179 form129 form115 form62 form1028 form1044 form1068 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 3 * h0 + 2 * h1 + 1 * h2 + 4 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 5 * h8 + 3 * h9 + 4 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 3 * h15 + 2 * h16 + 1 * h17 + 2 * h18 + 1 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 866 would falsify these necessary sign disjuncts. -/
theorem conflict866 (x : Fin 35 → ℝ)
    (h0 : form1108 x < 0)
    (h1 : form1046 x < 0)
    (h2 : 0 < form719 x)
    (h3 : 0 < form620 x)
    (h4 : 0 < form615 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form510 x)
    (h8 : form464 x < 0)
    (h9 : 0 < form429 x)
    (h10 : form404 x < 0)
    (h11 : 0 < form246 x)
    (h12 : form115 x < 0)
    (h13 : form62 x < 0)
    (h14 : 0 < form41 x)
    (h15 : 0 ≤ form1044 x)
    (h16 : 0 ≤ form1066 x)
    (h17 : form1332 x ≤ 0)
    (h18 : 0 ≤ form1704 x)
    (h19 : form1733 x ≤ 0)
    : False := by
  unfold form1108 form1046 form719 form620 form615 form524 form515 form510 form464 form429 form404 form246 form115 form62 form41 form1044 form1066 form1332 form1704 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 3 * h1 + 3 * h2 + 2 * h3 + 2 * h4 + 4 * h5 + 2 * h6 + 5 * h7 + 1 * h8 + 7 * h9 + 3 * h10 + 7 * h11 + 3 * h12 + 1 * h13 + 1 * h14 + 3 * h15 + 6 * h16 + 1 * h17 + 4 * h18 + 3 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 867 would falsify these necessary sign disjuncts. -/
theorem conflict867 (x : Fin 35 → ℝ)
    (h0 : 0 < form1066 x)
    (h1 : form1044 x < 0)
    (h2 : form867 x < 0)
    (h3 : 0 < form719 x)
    (h4 : 0 < form515 x)
    (h5 : form464 x < 0)
    (h6 : 0 < form429 x)
    (h7 : form132 x < 0)
    (h8 : form115 x < 0)
    (h9 : form62 x < 0)
    (h10 : 0 < form41 x)
    (h11 : form1028 x ≤ 0)
    (h12 : 0 ≤ form1065 x)
    (h13 : 0 ≤ form1108 x)
    (h14 : form1207 x ≤ 0)
    (h15 : 0 ≤ form1354 x)
    (h16 : 0 ≤ form1356 x)
    (h17 : form1578 x ≤ 0)
    (h18 : 0 ≤ form1733 x)
    (h19 : 0 ≤ form1804 x)
    : False := by
  unfold form1066 form1044 form867 form719 form515 form464 form429 form132 form115 form62 form41 form1028 form1065 form1108 form1207 form1354 form1356 form1578 form1733 form1804 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 3 * h0 + 4 * h1 + 6 * h2 + 4 * h3 + 2 * h4 + 7 * h5 + 5 * h6 + 1 * h7 + 9 * h8 + 7 * h9 + 12 * h10 + 9 * h11 + 1 * h12 + 7 * h13 + 6 * h14 + 2 * h15 + 4 * h16 + 5 * h17 + 1 * h18 + 9 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 868 would falsify these necessary sign disjuncts. -/
theorem conflict868 (x : Fin 35 → ℝ)
    (h0 : 0 < form1066 x)
    (h1 : form1044 x < 0)
    (h2 : form867 x < 0)
    (h3 : 0 < form719 x)
    (h4 : 0 < form515 x)
    (h5 : form464 x < 0)
    (h6 : 0 < form429 x)
    (h7 : form132 x < 0)
    (h8 : form115 x < 0)
    (h9 : form62 x < 0)
    (h10 : 0 < form41 x)
    (h11 : form1028 x ≤ 0)
    (h12 : 0 ≤ form1065 x)
    (h13 : 0 ≤ form1108 x)
    (h14 : form1207 x ≤ 0)
    (h15 : 0 ≤ form1356 x)
    (h16 : 0 ≤ form1449 x)
    (h17 : form1578 x ≤ 0)
    (h18 : 0 ≤ form1733 x)
    (h19 : 0 ≤ form1804 x)
    : False := by
  unfold form1066 form1044 form867 form719 form515 form464 form429 form132 form115 form62 form41 form1028 form1065 form1108 form1207 form1356 form1449 form1578 form1733 form1804 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 3 * h0 + 4 * h1 + 6 * h2 + 4 * h3 + 2 * h4 + 7 * h5 + 5 * h6 + 1 * h7 + 9 * h8 + 7 * h9 + 10 * h10 + 9 * h11 + 1 * h12 + 7 * h13 + 6 * h14 + 4 * h15 + 2 * h16 + 5 * h17 + 1 * h18 + 9 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 869 would falsify these necessary sign disjuncts. -/
theorem conflict869 (x : Fin 35 → ℝ)
    (h0 : 0 < form1066 x)
    (h1 : form883 x < 0)
    (h2 : 0 < form734 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form689 x)
    (h8 : 0 < form429 x)
    (h9 : 0 < form246 x)
    (h10 : 0 ≤ form808 x)
    (h11 : 0 ≤ form909 x)
    (h12 : 0 ≤ form1044 x)
    (h13 : form1068 x ≤ 0)
    (h14 : form1108 x ≤ 0)
    (h15 : form1356 x ≤ 0)
    (h16 : form1486 x ≤ 0)
    (h17 : 0 ≤ form1504 x)
    (h18 : form1578 x ≤ 0)
    (h19 : form1733 x ≤ 0)
    : False := by
  unfold form1066 form883 form734 form731 form729 form719 form717 form689 form429 form246 form808 form909 form1044 form1068 form1108 form1356 form1486 form1504 form1578 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 6 * h0 + 2 * h1 + 8 * h2 + 12 * h3 + 4 * h4 + 10 * h5 + 4 * h6 + 2 * h7 + 1 * h8 + 5 * h9 + 6 * h10 + 8 * h11 + 1 * h12 + 6 * h13 + 2 * h14 + 5 * h15 + 7 * h16 + 4 * h17 + 3 * h18 + 1 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 870 would falsify these necessary sign disjuncts. -/
theorem conflict870 (x : Fin 35 → ℝ)
    (h0 : 0 < form1066 x)
    (h1 : form867 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form429 x)
    (h9 : 0 < form246 x)
    (h10 : 0 < form179 x)
    (h11 : form132 x < 0)
    (h12 : form62 x < 0)
    (h13 : 0 ≤ form1028 x)
    (h14 : 0 ≤ form1065 x)
    (h15 : 0 ≤ form1108 x)
    (h16 : 0 ≤ form1207 x)
    (h17 : form1356 x ≤ 0)
    (h18 : form1370 x ≤ 0)
    (h19 : 0 ≤ form1733 x)
    : False := by
  unfold form1066 form867 form731 form729 form719 form717 form524 form522 form429 form246 form179 form132 form62 form1028 form1065 form1108 form1207 form1356 form1370 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 3 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 2 * h16 + 3 * h17 + 2 * h18 + 1 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 871 would falsify these necessary sign disjuncts. -/
theorem conflict871 (x : Fin 35 → ℝ)
    (h0 : 0 < form1066 x)
    (h1 : form867 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form429 x)
    (h9 : 0 < form246 x)
    (h10 : 0 < form179 x)
    (h11 : form132 x < 0)
    (h12 : form62 x < 0)
    (h13 : 0 ≤ form1028 x)
    (h14 : 0 ≤ form1065 x)
    (h15 : form1108 x ≤ 0)
    (h16 : 0 ≤ form1207 x)
    (h17 : form1356 x ≤ 0)
    (h18 : 0 ≤ form1733 x)
    (h19 : form1788 x ≤ 0)
    : False := by
  unfold form1066 form867 form731 form729 form719 form717 form524 form522 form429 form246 form179 form132 form62 form1028 form1065 form1108 form1207 form1356 form1733 form1788 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 3 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 2 * h16 + 3 * h17 + 1 * h18 + 2 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 872 would falsify these necessary sign disjuncts. -/
theorem conflict872 (x : Fin 35 → ℝ)
    (h0 : 0 < form1066 x)
    (h1 : form867 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form429 x)
    (h9 : 0 < form246 x)
    (h10 : 0 < form179 x)
    (h11 : form114 x < 0)
    (h12 : 0 ≤ form1028 x)
    (h13 : 0 ≤ form1065 x)
    (h14 : form1108 x ≤ 0)
    (h15 : 0 ≤ form1207 x)
    (h16 : form1356 x ≤ 0)
    (h17 : form1462 x ≤ 0)
    (h18 : form1578 x ≤ 0)
    (h19 : 0 ≤ form1733 x)
    : False := by
  unfold form1066 form867 form731 form729 form719 form717 form524 form522 form429 form246 form179 form114 form1028 form1065 form1108 form1207 form1356 form1462 form1578 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 3 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 2 * h15 + 3 * h16 + 2 * h17 + 2 * h18 + 1 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 873 would falsify these necessary sign disjuncts. -/
theorem conflict873 (x : Fin 35 → ℝ)
    (h0 : form1045 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form689 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form519 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form510 x)
    (h8 : 0 < form504 x)
    (h9 : form278 x < 0)
    (h10 : 0 < form246 x)
    (h11 : form115 x < 0)
    (h12 : 0 ≤ form1044 x)
    (h13 : 0 ≤ form1068 x)
    (h14 : form1108 x ≤ 0)
    (h15 : 0 ≤ form1330 x)
    (h16 : 0 ≤ form1378 x)
    (h17 : 0 ≤ form1433 x)
    (h18 : 0 ≤ form1527 x)
    (h19 : form1612 x ≤ 0)
    : False := by
  unfold form1045 form719 form689 form524 form522 form519 form515 form510 form504 form278 form246 form115 form1044 form1068 form1108 form1330 form1378 form1433 form1527 form1612 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 11 * h1 + 4 * h2 + 4 * h3 + 2 * h4 + 11 * h5 + 6 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 4 * h10 + 10 * h11 + 1 * h12 + 1 * h13 + 2 * h14 + 1 * h15 + 5 * h16 + 1 * h17 + 3 * h18 + 5 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 874 would falsify these necessary sign disjuncts. -/
theorem conflict874 (x : Fin 35 → ℝ)
    (h0 : form955 x < 0)
    (h1 : form808 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form624 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form463 x)
    (h8 : 0 < form429 x)
    (h9 : 0 < form246 x)
    (h10 : 0 < form179 x)
    (h11 : 0 < form129 x)
    (h12 : form62 x < 0)
    (h13 : 0 < form41 x)
    (h14 : form1028 x ≤ 0)
    (h15 : 0 ≤ form1124 x)
    (h16 : form1215 x ≤ 0)
    (h17 : 0 ≤ form1504 x)
    (h18 : form1578 x ≤ 0)
    (h19 : form1733 x ≤ 0)
    : False := by
  unfold form955 form808 form731 form719 form624 form524 form515 form463 form429 form246 form179 form129 form62 form41 form1028 form1124 form1215 form1504 form1578 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 4 * h1 + 2 * h2 + 2 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 2 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 1 * h18 + 1 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 875 would falsify these necessary sign disjuncts. -/
theorem conflict875 (x : Fin 35 → ℝ)
    (h0 : form955 x < 0)
    (h1 : form808 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form519 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form463 x)
    (h9 : 0 < form429 x)
    (h10 : 0 < form246 x)
    (h11 : 0 ≤ form1044 x)
    (h12 : 0 ≤ form1068 x)
    (h13 : form1108 x ≤ 0)
    (h14 : form1356 x ≤ 0)
    (h15 : 0 ≤ form1449 x)
    (h16 : 0 ≤ form1480 x)
    (h17 : 0 ≤ form1551 x)
    (h18 : form1578 x ≤ 0)
    (h19 : form1612 x ≤ 0)
    : False := by
  unfold form955 form808 form731 form719 form524 form522 form519 form515 form463 form429 form246 form1044 form1068 form1108 form1356 form1449 form1480 form1551 form1578 form1612 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 8 * h1 + 4 * h2 + 3 * h3 + 4 * h4 + 6 * h5 + 6 * h6 + 5 * h7 + 5 * h8 + 1 * h9 + 4 * h10 + 1 * h11 + 1 * h12 + 2 * h13 + 1 * h14 + 1 * h15 + 2 * h16 + 1 * h17 + 3 * h18 + 1 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 876 would falsify these necessary sign disjuncts. -/
theorem conflict876 (x : Fin 35 → ℝ)
    (h0 : 0 < form902 x)
    (h1 : form808 x < 0)
    (h2 : 0 < form719 x)
    (h3 : 0 < form689 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form519 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form510 x)
    (h9 : 0 < form429 x)
    (h10 : 0 < form246 x)
    (h11 : form115 x < 0)
    (h12 : 0 ≤ form1044 x)
    (h13 : 0 ≤ form1068 x)
    (h14 : form1108 x ≤ 0)
    (h15 : 0 ≤ form1330 x)
    (h16 : 0 ≤ form1378 x)
    (h17 : form1508 x ≤ 0)
    (h18 : 0 ≤ form1527 x)
    (h19 : form1612 x ≤ 0)
    : False := by
  unfold form902 form808 form719 form689 form524 form522 form519 form515 form510 form429 form246 form115 form1044 form1068 form1108 form1330 form1378 form1508 form1527 form1612 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 11 * h2 + 2 * h3 + 5 * h4 + 4 * h5 + 14 * h6 + 8 * h7 + 2 * h8 + 1 * h9 + 3 * h10 + 10 * h11 + 1 * h12 + 3 * h13 + 4 * h14 + 1 * h15 + 7 * h16 + 1 * h17 + 3 * h18 + 4 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 877 would falsify these necessary sign disjuncts. -/
theorem conflict877 (x : Fin 35 → ℝ)
    (h0 : 0 < form902 x)
    (h1 : form808 x < 0)
    (h2 : 0 < form719 x)
    (h3 : 0 < form689 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form519 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form510 x)
    (h9 : 0 < form429 x)
    (h10 : 0 < form246 x)
    (h11 : form115 x < 0)
    (h12 : 0 ≤ form1044 x)
    (h13 : 0 ≤ form1068 x)
    (h14 : form1108 x ≤ 0)
    (h15 : 0 ≤ form1330 x)
    (h16 : 0 ≤ form1378 x)
    (h17 : 0 ≤ form1527 x)
    (h18 : form1532 x ≤ 0)
    (h19 : form1612 x ≤ 0)
    : False := by
  unfold form902 form808 form719 form689 form524 form522 form519 form515 form510 form429 form246 form115 form1044 form1068 form1108 form1330 form1378 form1527 form1532 form1612 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 12 * h2 + 2 * h3 + 5 * h4 + 3 * h5 + 14 * h6 + 8 * h7 + 2 * h8 + 1 * h9 + 3 * h10 + 11 * h11 + 1 * h12 + 3 * h13 + 4 * h14 + 1 * h15 + 8 * h16 + 3 * h17 + 1 * h18 + 4 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 878 would falsify these necessary sign disjuncts. -/
theorem conflict878 (x : Fin 35 → ℝ)
    (h0 : form824 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form519 x)
    (h8 : 0 < form515 x)
    (h9 : form464 x < 0)
    (h10 : 0 < form429 x)
    (h11 : 0 < form246 x)
    (h12 : 0 < form179 x)
    (h13 : 0 < form41 x)
    (h14 : 0 ≤ form1066 x)
    (h15 : form1356 x ≤ 0)
    (h16 : form1401 x ≤ 0)
    (h17 : 0 ≤ form1504 x)
    (h18 : form1612 x ≤ 0)
    (h19 : 0 ≤ form1668 x)
    : False := by
  unfold form824 form731 form729 form719 form717 form524 form522 form519 form515 form464 form429 form246 form179 form41 form1066 form1356 form1401 form1504 form1612 form1668 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 2 * h1 + 2 * h2 + 3 * h3 + 2 * h4 + 6 * h5 + 3 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 2 * h10 + 5 * h11 + 1 * h12 + 1 * h13 + 4 * h14 + 4 * h15 + 2 * h16 + 5 * h17 + 2 * h18 + 1 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 879 would falsify these necessary sign disjuncts. -/
theorem conflict879 (x : Fin 35 → ℝ)
    (h0 : form1734 x < 0)
    (h1 : form1733 x < 0)
    (h2 : 0 < form1240 x)
    (h3 : form1201 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form719 x)
    (h7 : 0 < form717 x)
    (h8 : 0 < form524 x)
    (h9 : 0 < form522 x)
    (h10 : 0 < form429 x)
    (h11 : 0 < form179 x)
    (h12 : 0 < form175 x)
    (h13 : form62 x < 0)
    (h14 : 0 < form41 x)
    (h15 : form1340 x ≤ 0)
    (h16 : form1370 x ≤ 0)
    (h17 : 0 ≤ form1401 x)
    (h18 : 0 ≤ form1433 x)
    (h19 : form1578 x ≤ 0)
    (h20 : 0 ≤ form1732 x)
    : False := by
  unfold form1734 form1733 form1240 form1201 form731 form729 form719 form717 form524 form522 form429 form179 form175 form62 form41 form1340 form1370 form1401 form1433 form1578 form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 3 * h1 + 2 * h2 + 6 * h3 + 7 * h4 + 1 * h5 + 4 * h6 + 1 * h7 + 8 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 8 * h13 + 1 * h14 + 2 * h15 + 1 * h16 + 5 * h17 + 1 * h18 + 5 * h19 + 2 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 880 would falsify these necessary sign disjuncts. -/
theorem conflict880 (x : Fin 35 → ℝ)
    (h0 : form1734 x < 0)
    (h1 : form1733 x < 0)
    (h2 : 0 < form1240 x)
    (h3 : form1201 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form620 x)
    (h7 : 0 < form615 x)
    (h8 : 0 < form524 x)
    (h9 : 0 < form522 x)
    (h10 : 0 < form515 x)
    (h11 : 0 < form510 x)
    (h12 : 0 < form429 x)
    (h13 : 0 < form179 x)
    (h14 : form62 x < 0)
    (h15 : 0 < form41 x)
    (h16 : form1036 x ≤ 0)
    (h17 : form1486 x ≤ 0)
    (h18 : form1578 x ≤ 0)
    (h19 : 0 ≤ form1612 x)
    (h20 : 0 ≤ form1732 x)
    : False := by
  unfold form1734 form1733 form1240 form1201 form731 form719 form620 form615 form524 form522 form515 form510 form429 form179 form62 form41 form1036 form1486 form1578 form1612 form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 4 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 1 * h13 + 4 * h14 + 2 * h15 + 1 * h16 + 1 * h17 + 1 * h18 + 1 * h19 + 2 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 881 would falsify these necessary sign disjuncts. -/
theorem conflict881 (x : Fin 35 → ℝ)
    (h0 : form1734 x < 0)
    (h1 : 0 < form1732 x)
    (h2 : form955 x < 0)
    (h3 : form808 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form620 x)
    (h7 : 0 < form615 x)
    (h8 : 0 < form524 x)
    (h9 : 0 < form510 x)
    (h10 : 0 < form463 x)
    (h11 : 0 < form429 x)
    (h12 : 0 < form246 x)
    (h13 : 0 < form41 x)
    (h14 : form1028 x ≤ 0)
    (h15 : 0 ≤ form1044 x)
    (h16 : form1065 x ≤ 0)
    (h17 : 0 ≤ form1504 x)
    (h18 : form1578 x ≤ 0)
    (h19 : form1693 x ≤ 0)
    (h20 : form1733 x ≤ 0)
    : False := by
  unfold form1734 form1732 form955 form808 form731 form719 form620 form615 form524 form510 form463 form429 form246 form41 form1028 form1044 form1065 form1504 form1578 form1693 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 4 * h3 + 1 * h4 + 3 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 2 * h11 + 4 * h12 + 3 * h13 + 1 * h14 + 1 * h15 + 2 * h16 + 1 * h17 + 1 * h18 + 5 * h19 + 3 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 882 would falsify these necessary sign disjuncts. -/
theorem conflict882 (x : Fin 35 → ℝ)
    (h0 : form1734 x < 0)
    (h1 : 0 < form1732 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form620 x)
    (h4 : 0 < form615 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form510 x)
    (h9 : 0 < form429 x)
    (h10 : 0 < form246 x)
    (h11 : 0 < form179 x)
    (h12 : form1044 x ≤ 0)
    (h13 : 0 ≤ form1066 x)
    (h14 : 0 ≤ form1068 x)
    (h15 : form1132 x ≤ 0)
    (h16 : form1486 x ≤ 0)
    (h17 : 0 ≤ form1504 x)
    (h18 : form1578 x ≤ 0)
    (h19 : form1612 x ≤ 0)
    (h20 : form1733 x ≤ 0)
    : False := by
  unfold form1734 form1732 form719 form620 form615 form524 form522 form515 form510 form429 form246 form179 form1044 form1066 form1068 form1132 form1486 form1504 form1578 form1612 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 7 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 14 * h5 + 5 * h6 + 7 * h7 + 1 * h8 + 1 * h9 + 7 * h10 + 1 * h11 + 4 * h12 + 4 * h13 + 2 * h14 + 3 * h15 + 2 * h16 + 3 * h17 + 2 * h18 + 1 * h19 + 10 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 883 would falsify these necessary sign disjuncts. -/
theorem conflict883 (x : Fin 35 → ℝ)
    (h0 : form1734 x < 0)
    (h1 : 0 < form1732 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form620 x)
    (h4 : 0 < form615 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form510 x)
    (h9 : 0 < form429 x)
    (h10 : 0 < form246 x)
    (h11 : 0 < form179 x)
    (h12 : form1044 x ≤ 0)
    (h13 : 0 ≤ form1066 x)
    (h14 : 0 ≤ form1068 x)
    (h15 : form1140 x ≤ 0)
    (h16 : form1486 x ≤ 0)
    (h17 : 0 ≤ form1504 x)
    (h18 : form1578 x ≤ 0)
    (h19 : form1612 x ≤ 0)
    (h20 : form1733 x ≤ 0)
    : False := by
  unfold form1734 form1732 form719 form620 form615 form524 form522 form515 form510 form429 form246 form179 form1044 form1066 form1068 form1140 form1486 form1504 form1578 form1612 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 11 * h1 + 4 * h2 + 2 * h3 + 2 * h4 + 25 * h5 + 10 * h6 + 14 * h7 + 2 * h8 + 2 * h9 + 14 * h10 + 2 * h11 + 5 * h12 + 8 * h13 + 1 * h14 + 3 * h15 + 4 * h16 + 6 * h17 + 4 * h18 + 2 * h19 + 17 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 884 would falsify these necessary sign disjuncts. -/
theorem conflict884 (x : Fin 35 → ℝ)
    (h0 : form1734 x < 0)
    (h1 : 0 < form1436 x)
    (h2 : 0 < form1240 x)
    (h3 : form1201 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form429 x)
    (h9 : 0 < form246 x)
    (h10 : 0 < form179 x)
    (h11 : 0 < form129 x)
    (h12 : 0 < form41 x)
    (h13 : form1356 x ≤ 0)
    (h14 : 0 ≤ form1401 x)
    (h15 : form1428 x ≤ 0)
    (h16 : 0 ≤ form1486 x)
    (h17 : form1578 x ≤ 0)
    (h18 : form1596 x ≤ 0)
    (h19 : form1716 x ≤ 0)
    (h20 : 0 ≤ form1732 x)
    : False := by
  unfold form1734 form1436 form1240 form1201 form731 form719 form524 form515 form429 form246 form179 form129 form41 form1356 form1401 form1428 form1486 form1578 form1596 form1716 form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 4 * h1 + 1 * h2 + 3 * h3 + 3 * h4 + 2 * h5 + 7 * h6 + 5 * h7 + 1 * h8 + 5 * h9 + 1 * h10 + 1 * h11 + 3 * h12 + 4 * h13 + 3 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 1 * h18 + 5 * h19 + 5 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 885 would falsify these necessary sign disjuncts. -/
theorem conflict885 (x : Fin 35 → ℝ)
    (h0 : form1734 x < 0)
    (h1 : 0 < form1436 x)
    (h2 : 0 < form1240 x)
    (h3 : form1201 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form246 x)
    (h9 : 0 < form179 x)
    (h10 : 0 < form41 x)
    (h11 : 0 ≤ form1044 x)
    (h12 : 0 ≤ form1232 x)
    (h13 : form1356 x ≤ 0)
    (h14 : form1370 x ≤ 0)
    (h15 : 0 ≤ form1401 x)
    (h16 : 0 ≤ form1486 x)
    (h17 : form1578 x ≤ 0)
    (h18 : form1596 x ≤ 0)
    (h19 : form1716 x ≤ 0)
    (h20 : 0 ≤ form1732 x)
    : False := by
  unfold form1734 form1436 form1240 form1201 form731 form719 form524 form515 form246 form179 form41 form1044 form1232 form1356 form1370 form1401 form1486 form1578 form1596 form1716 form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 6 * h1 + 1 * h2 + 6 * h3 + 6 * h4 + 4 * h5 + 10 * h6 + 7 * h7 + 8 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 7 * h13 + 1 * h14 + 7 * h15 + 2 * h16 + 4 * h17 + 3 * h18 + 7 * h19 + 6 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 886 would falsify these necessary sign disjuncts. -/
theorem conflict886 (x : Fin 35 → ℝ)
    (h0 : form1734 x < 0)
    (h1 : 0 < form1436 x)
    (h2 : form1201 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form429 x)
    (h8 : 0 < form246 x)
    (h9 : 0 < form179 x)
    (h10 : 0 < form41 x)
    (h11 : 0 ≤ form1044 x)
    (h12 : 0 ≤ form1338 x)
    (h13 : form1356 x ≤ 0)
    (h14 : form1370 x ≤ 0)
    (h15 : 0 ≤ form1401 x)
    (h16 : 0 ≤ form1486 x)
    (h17 : form1578 x ≤ 0)
    (h18 : form1596 x ≤ 0)
    (h19 : form1716 x ≤ 0)
    (h20 : 0 ≤ form1732 x)
    : False := by
  unfold form1734 form1436 form1201 form731 form719 form524 form515 form429 form246 form179 form41 form1044 form1338 form1356 form1370 form1401 form1486 form1578 form1596 form1716 form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 8 * h1 + 9 * h2 + 9 * h3 + 5 * h4 + 14 * h5 + 10 * h6 + 1 * h7 + 12 * h8 + 2 * h9 + 5 * h10 + 2 * h11 + 1 * h12 + 9 * h13 + 1 * h14 + 9 * h15 + 3 * h16 + 5 * h17 + 4 * h18 + 11 * h19 + 8 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 887 would falsify these necessary sign disjuncts. -/
theorem conflict887 (x : Fin 35 → ℝ)
    (h0 : form1734 x < 0)
    (h1 : 0 < form1436 x)
    (h2 : form1201 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form429 x)
    (h8 : 0 < form246 x)
    (h9 : 0 < form179 x)
    (h10 : 0 < form41 x)
    (h11 : 0 ≤ form1044 x)
    (h12 : form1356 x ≤ 0)
    (h13 : form1370 x ≤ 0)
    (h14 : 0 ≤ form1401 x)
    (h15 : 0 ≤ form1433 x)
    (h16 : 0 ≤ form1486 x)
    (h17 : form1578 x ≤ 0)
    (h18 : form1596 x ≤ 0)
    (h19 : form1716 x ≤ 0)
    (h20 : 0 ≤ form1732 x)
    : False := by
  unfold form1734 form1436 form1201 form731 form719 form524 form515 form429 form246 form179 form41 form1044 form1356 form1370 form1401 form1433 form1486 form1578 form1596 form1716 form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 8 * h1 + 9 * h2 + 9 * h3 + 5 * h4 + 14 * h5 + 10 * h6 + 1 * h7 + 12 * h8 + 2 * h9 + 4 * h10 + 2 * h11 + 9 * h12 + 1 * h13 + 9 * h14 + 1 * h15 + 3 * h16 + 5 * h17 + 4 * h18 + 11 * h19 + 8 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 888 would falsify these necessary sign disjuncts. -/
theorem conflict888 (x : Fin 35 → ℝ)
    (h0 : form1734 x < 0)
    (h1 : 0 < form1436 x)
    (h2 : form955 x < 0)
    (h3 : form808 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form429 x)
    (h10 : 0 < form246 x)
    (h11 : form62 x < 0)
    (h12 : 0 < form41 x)
    (h13 : 0 ≤ form1207 x)
    (h14 : 0 ≤ form1232 x)
    (h15 : form1356 x ≤ 0)
    (h16 : form1370 x ≤ 0)
    (h17 : form1401 x ≤ 0)
    (h18 : form1578 x ≤ 0)
    (h19 : 0 ≤ form1612 x)
    (h20 : 0 ≤ form1732 x)
    : False := by
  unfold form1734 form1436 form955 form808 form731 form719 form524 form522 form515 form429 form246 form62 form41 form1207 form1232 form1356 form1370 form1401 form1578 form1612 form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 12 * h2 + 16 * h3 + 12 * h4 + 7 * h5 + 7 * h6 + 4 * h7 + 2 * h8 + 1 * h9 + 2 * h10 + 7 * h11 + 2 * h12 + 1 * h13 + 1 * h14 + 4 * h15 + 1 * h16 + 3 * h17 + 7 * h18 + 9 * h19 + 3 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 889 would falsify these necessary sign disjuncts. -/
theorem conflict889 (x : Fin 35 → ℝ)
    (h0 : form1734 x < 0)
    (h1 : form1330 x < 0)
    (h2 : 0 < form719 x)
    (h3 : 0 < form620 x)
    (h4 : 0 < form615 x)
    (h5 : 0 < form510 x)
    (h6 : form464 x < 0)
    (h7 : 0 < form463 x)
    (h8 : 0 < form429 x)
    (h9 : 0 < form246 x)
    (h10 : 0 < form179 x)
    (h11 : form132 x < 0)
    (h12 : form115 x < 0)
    (h13 : form62 x < 0)
    (h14 : 0 < form41 x)
    (h15 : 0 ≤ form1044 x)
    (h16 : 0 ≤ form1066 x)
    (h17 : 0 ≤ form1207 x)
    (h18 : form1348 x ≤ 0)
    (h19 : form1356 x ≤ 0)
    (h20 : 0 ≤ form1733 x)
    : False := by
  unfold form1734 form1330 form719 form620 form615 form510 form464 form463 form429 form246 form179 form132 form115 form62 form41 form1044 form1066 form1207 form1348 form1356 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 3 * h6 + 2 * h7 + 4 * h8 + 3 * h9 + 1 * h10 + 3 * h11 + 1 * h12 + 4 * h13 + 3 * h14 + 2 * h15 + 1 * h16 + 2 * h17 + 1 * h18 + 2 * h19 + 3 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 890 would falsify these necessary sign disjuncts. -/
theorem conflict890 (x : Fin 35 → ℝ)
    (h0 : 0 < form1732 x)
    (h1 : 0 < form1596 x)
    (h2 : form955 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form524 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form515 x)
    (h10 : 0 < form429 x)
    (h11 : form62 x < 0)
    (h12 : form1044 x ≤ 0)
    (h13 : 0 ≤ form1183 x)
    (h14 : 0 ≤ form1340 x)
    (h15 : 0 ≤ form1378 x)
    (h16 : form1425 x ≤ 0)
    (h17 : form1486 x ≤ 0)
    (h18 : form1578 x ≤ 0)
    (h19 : form1604 x ≤ 0)
    (h20 : form1733 x ≤ 0)
    : False := by
  unfold form1732 form1596 form955 form731 form729 form719 form717 form524 form522 form515 form429 form62 form1044 form1183 form1340 form1378 form1425 form1486 form1578 form1604 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 5 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 6 * h5 + 1 * h6 + 13 * h7 + 5 * h8 + 5 * h9 + 4 * h10 + 3 * h11 + 4 * h12 + 1 * h13 + 1 * h14 + 8 * h15 + 2 * h16 + 5 * h17 + 4 * h18 + 3 * h19 + 9 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 891 would falsify these necessary sign disjuncts. -/
theorem conflict891 (x : Fin 35 → ℝ)
    (h0 : 0 < form1732 x)
    (h1 : form1353 x < 0)
    (h2 : form1046 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form510 x)
    (h9 : 0 < form429 x)
    (h10 : 0 < form246 x)
    (h11 : form132 x < 0)
    (h12 : form78 x < 0)
    (h13 : 0 ≤ form1044 x)
    (h14 : 0 ≤ form1068 x)
    (h15 : form1108 x ≤ 0)
    (h16 : form1215 x ≤ 0)
    (h17 : 0 ≤ form1231 x)
    (h18 : 0 ≤ form1346 x)
    (h19 : form1348 x ≤ 0)
    (h20 : form1733 x ≤ 0)
    : False := by
  unfold form1732 form1353 form1046 form731 form719 form524 form522 form515 form510 form429 form246 form132 form78 form1044 form1068 form1108 form1215 form1231 form1346 form1348 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 9 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 2 * h4 + 11 * h5 + 5 * h6 + 5 * h7 + 2 * h8 + 4 * h9 + 5 * h10 + 5 * h11 + 1 * h12 + 4 * h13 + 2 * h14 + 2 * h15 + 4 * h16 + 2 * h17 + 4 * h18 + 1 * h19 + 9 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 892 would falsify these necessary sign disjuncts. -/
theorem conflict892 (x : Fin 35 → ℝ)
    (h0 : 0 < form1732 x)
    (h1 : 0 < form1068 x)
    (h2 : 0 < form1066 x)
    (h3 : form867 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form719 x)
    (h7 : 0 < form717 x)
    (h8 : 0 < form524 x)
    (h9 : 0 < form522 x)
    (h10 : 0 < form515 x)
    (h11 : 0 < form429 x)
    (h12 : form404 x < 0)
    (h13 : 0 < form246 x)
    (h14 : form62 x < 0)
    (h15 : 0 ≤ form1044 x)
    (h16 : form1065 x ≤ 0)
    (h17 : form1108 x ≤ 0)
    (h18 : 0 ≤ form1183 x)
    (h19 : form1356 x ≤ 0)
    (h20 : form1733 x ≤ 0)
    : False := by
  unfold form1732 form1068 form1066 form867 form731 form729 form719 form717 form524 form522 form515 form429 form404 form246 form62 form1044 form1065 form1108 form1183 form1356 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 7 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 4 * h6 + 1 * h7 + 11 * h8 + 3 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 3 * h13 + 5 * h14 + 1 * h15 + 3 * h16 + 2 * h17 + 1 * h18 + 2 * h19 + 3 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 893 would falsify these necessary sign disjuncts. -/
theorem conflict893 (x : Fin 35 → ℝ)
    (h0 : 0 < form1732 x)
    (h1 : form1065 x < 0)
    (h2 : form1046 x < 0)
    (h3 : form1024 x < 0)
    (h4 : 0 < form996 x)
    (h5 : form793 x < 0)
    (h6 : 0 < form719 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form510 x)
    (h9 : 0 < form463 x)
    (h10 : 0 < form429 x)
    (h11 : 0 < form246 x)
    (h12 : 0 < form179 x)
    (h13 : 0 < form129 x)
    (h14 : form1044 x ≤ 0)
    (h15 : 0 ≤ form1066 x)
    (h16 : 0 ≤ form1068 x)
    (h17 : form1252 x ≤ 0)
    (h18 : 0 ≤ form1504 x)
    (h19 : form1578 x ≤ 0)
    (h20 : form1733 x ≤ 0)
    : False := by
  unfold form1732 form1065 form1046 form1024 form996 form793 form719 form515 form510 form463 form429 form246 form179 form129 form1044 form1066 form1068 form1252 form1504 form1578 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 4 * h3 + 2 * h4 + 16 * h5 + 4 * h6 + 5 * h7 + 1 * h8 + 4 * h9 + 1 * h10 + 10 * h11 + 2 * h12 + 1 * h13 + 1 * h14 + 8 * h15 + 3 * h16 + 4 * h17 + 3 * h18 + 3 * h19 + 8 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 894 would falsify these necessary sign disjuncts. -/
theorem conflict894 (x : Fin 35 → ℝ)
    (h0 : 0 < form1732 x)
    (h1 : form1065 x < 0)
    (h2 : form1046 x < 0)
    (h3 : 0 < form996 x)
    (h4 : form793 x < 0)
    (h5 : 0 < form719 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form510 x)
    (h8 : 0 < form463 x)
    (h9 : 0 < form429 x)
    (h10 : 0 < form246 x)
    (h11 : 0 < form179 x)
    (h12 : 0 < form129 x)
    (h13 : form1024 x ≤ 0)
    (h14 : form1044 x ≤ 0)
    (h15 : 0 ≤ form1066 x)
    (h16 : 0 ≤ form1068 x)
    (h17 : form1252 x ≤ 0)
    (h18 : 0 ≤ form1504 x)
    (h19 : form1578 x ≤ 0)
    (h20 : form1733 x ≤ 0)
    : False := by
  unfold form1732 form1065 form1046 form996 form793 form719 form515 form510 form463 form429 form246 form179 form129 form1024 form1044 form1066 form1068 form1252 form1504 form1578 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 16 * h4 + 4 * h5 + 5 * h6 + 1 * h7 + 4 * h8 + 1 * h9 + 10 * h10 + 2 * h11 + 1 * h12 + 4 * h13 + 1 * h14 + 8 * h15 + 3 * h16 + 4 * h17 + 3 * h18 + 3 * h19 + 8 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 895 would falsify these necessary sign disjuncts. -/
theorem conflict895 (x : Fin 35 → ℝ)
    (h0 : 0 < form1732 x)
    (h1 : 0 < form734 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form689 x)
    (h4 : 0 < form620 x)
    (h5 : 0 < form615 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form510 x)
    (h9 : 0 ≤ form808 x)
    (h10 : 0 ≤ form843 x)
    (h11 : 0 ≤ form851 x)
    (h12 : 0 ≤ form909 x)
    (h13 : 0 ≤ form970 x)
    (h14 : 0 ≤ form1068 x)
    (h15 : form1108 x ≤ 0)
    (h16 : 0 ≤ form1191 x)
    (h17 : form1252 x ≤ 0)
    (h18 : 0 ≤ form1504 x)
    (h19 : form1578 x ≤ 0)
    (h20 : form1733 x ≤ 0)
    : False := by
  unfold form1732 form734 form731 form689 form620 form615 form522 form515 form510 form808 form843 form851 form909 form970 form1068 form1108 form1191 form1252 form1504 form1578 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 8 * h1 + 2 * h2 + 6 * h3 + 7 * h4 + 6 * h5 + 3 * h6 + 2 * h7 + 6 * h8 + 14 * h9 + 6 * h10 + 2 * h11 + 6 * h12 + 1 * h13 + 2 * h14 + 1 * h15 + 7 * h16 + 15 * h17 + 1 * h18 + 1 * h19 + 3 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 896 would falsify these necessary sign disjuncts. -/
theorem conflict896 (x : Fin 35 → ℝ)
    (h0 : 0 < form1577 x)
    (h1 : 0 < form1576 x)
    (h2 : 0 < form1575 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form714 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form429 x)
    (h9 : 0 < form246 x)
    (h10 : 0 < form179 x)
    (h11 : 0 < form175 x)
    (h12 : 0 < form129 x)
    (h13 : form62 x < 0)
    (h14 : 0 < form41 x)
    (h15 : form1028 x ≤ 0)
    (h16 : 0 ≤ form1356 x)
    (h17 : form1425 x ≤ 0)
    (h18 : form1578 x ≤ 0)
    (h19 : form1684 x ≤ 0)
    (h20 : form1733 x ≤ 0)
    : False := by
  unfold form1577 form1576 form1575 form731 form719 form714 form524 form515 form429 form246 form179 form175 form129 form62 form41 form1028 form1356 form1425 form1578 form1684 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 9 * h0 + 1 * h1 + 1 * h2 + 9 * h3 + 4 * h4 + 1 * h5 + 7 * h6 + 2 * h7 + 4 * h8 + 2 * h9 + 4 * h10 + 1 * h11 + 4 * h12 + 13 * h13 + 8 * h14 + 4 * h15 + 4 * h16 + 4 * h17 + 7 * h18 + 6 * h19 + 3 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 897 would falsify these necessary sign disjuncts. -/
theorem conflict897 (x : Fin 35 → ℝ)
    (h0 : 0 < form1576 x)
    (h1 : 0 < form1575 x)
    (h2 : 0 < form1436 x)
    (h3 : form1201 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form714 x)
    (h7 : 0 < form524 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form429 x)
    (h10 : 0 < form246 x)
    (h11 : 0 < form179 x)
    (h12 : 0 < form175 x)
    (h13 : form62 x < 0)
    (h14 : 0 < form41 x)
    (h15 : 0 ≤ form1183 x)
    (h16 : form1356 x ≤ 0)
    (h17 : 0 ≤ form1401 x)
    (h18 : form1578 x ≤ 0)
    (h19 : form1580 x ≤ 0)
    (h20 : 0 ≤ form1732 x)
    : False := by
  unfold form1576 form1575 form1436 form1201 form731 form719 form714 form524 form515 form429 form246 form179 form175 form62 form41 form1183 form1356 form1401 form1578 form1580 form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 3 * h0 + 3 * h1 + 17 * h2 + 9 * h3 + 9 * h4 + 4 * h5 + 3 * h6 + 17 * h7 + 10 * h8 + 2 * h9 + 8 * h10 + 4 * h11 + 5 * h12 + 11 * h13 + 4 * h14 + 2 * h15 + 7 * h16 + 15 * h17 + 13 * h18 + 10 * h19 + 10 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 898 would falsify these necessary sign disjuncts. -/
theorem conflict898 (x : Fin 35 → ℝ)
    (h0 : form1486 x < 0)
    (h1 : form1045 x < 0)
    (h2 : form955 x < 0)
    (h3 : form808 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form519 x)
    (h9 : 0 < form515 x)
    (h10 : 0 < form510 x)
    (h11 : 0 < form504 x)
    (h12 : 0 < form463 x)
    (h13 : 0 < form246 x)
    (h14 : form1068 x ≤ 0)
    (h15 : 0 ≤ form1232 x)
    (h16 : form1356 x ≤ 0)
    (h17 : 0 ≤ form1480 x)
    (h18 : form1551 x ≤ 0)
    (h19 : form1578 x ≤ 0)
    (h20 : 0 ≤ form1612 x)
    : False := by
  unfold form1486 form1045 form955 form808 form731 form719 form524 form522 form519 form515 form510 form504 form463 form246 form1068 form1232 form1356 form1480 form1551 form1578 form1612 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 2 * h3 + 2 * h4 + 1 * h5 + 2 * h6 + 5 * h7 + 3 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 3 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 1 * h18 + 2 * h19 + 1 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 899 would falsify these necessary sign disjuncts. -/
theorem conflict899 (x : Fin 35 → ℝ)
    (h0 : form1462 x < 0)
    (h1 : form1045 x < 0)
    (h2 : form955 x < 0)
    (h3 : form808 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form519 x)
    (h9 : 0 < form515 x)
    (h10 : 0 < form510 x)
    (h11 : 0 < form504 x)
    (h12 : 0 < form463 x)
    (h13 : 0 < form246 x)
    (h14 : form1068 x ≤ 0)
    (h15 : 0 ≤ form1232 x)
    (h16 : form1356 x ≤ 0)
    (h17 : 0 ≤ form1480 x)
    (h18 : form1551 x ≤ 0)
    (h19 : form1578 x ≤ 0)
    (h20 : 0 ≤ form1612 x)
    : False := by
  unfold form1462 form1045 form955 form808 form731 form719 form524 form522 form519 form515 form510 form504 form463 form246 form1068 form1232 form1356 form1480 form1551 form1578 form1612 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 2 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 3 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 1 * h18 + 2 * h19 + 1 * h20
  exact (lt_irrefl _ impossible)

#print axioms conflict899
end E827Upper.Hard34327199744
