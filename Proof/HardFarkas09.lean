module

public import Proof.HardForms
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace E827Upper.Hard34327199744
set_option maxHeartbeats 0
set_option maxRecDepth 20000

/-- Falsifying clause 900 would falsify these necessary sign disjuncts. -/
theorem conflict900 (x : Fin 35 → ℝ)
    (h0 : form1225 x < 0)
    (h1 : 0 < form1030 x)
    (h2 : 0 < form1024 x)
    (h3 : form955 x < 0)
    (h4 : 0 < form924 x)
    (h5 : 0 < form731 x)
    (h6 : 0 < form719 x)
    (h7 : 0 < form524 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form515 x)
    (h10 : 0 < form429 x)
    (h11 : 0 < form246 x)
    (h12 : form62 x < 0)
    (h13 : 0 ≤ form1028 x)
    (h14 : 0 ≤ form1207 x)
    (h15 : form1231 x ≤ 0)
    (h16 : form1356 x ≤ 0)
    (h17 : 0 ≤ form1378 x)
    (h18 : 0 ≤ form1425 x)
    (h19 : form1578 x ≤ 0)
    (h20 : form1733 x ≤ 0)
    : False := by
  unfold form1225 form1030 form1024 form955 form924 form731 form719 form524 form522 form515 form429 form246 form62 form1028 form1207 form1231 form1356 form1378 form1425 form1578 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 17 * h0 + 1 * h1 + 8 * h2 + 6 * h3 + 1 * h4 + 23 * h5 + 15 * h6 + 13 * h7 + 1 * h8 + 3 * h9 + 1 * h10 + 2 * h11 + 13 * h12 + 2 * h13 + 5 * h14 + 2 * h15 + 3 * h16 + 5 * h17 + 12 * h18 + 15 * h19 + 1 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 901 would falsify these necessary sign disjuncts. -/
theorem conflict901 (x : Fin 35 → ℝ)
    (h0 : form1201 x < 0)
    (h1 : form970 x < 0)
    (h2 : 0 < form822 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form680 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form429 x)
    (h10 : 0 < form246 x)
    (h11 : 0 < form179 x)
    (h12 : form62 x < 0)
    (h13 : form1191 x ≤ 0)
    (h14 : 0 ≤ form1207 x)
    (h15 : form1340 x ≤ 0)
    (h16 : 0 ≤ form1378 x)
    (h17 : 0 ≤ form1401 x)
    (h18 : form1578 x ≤ 0)
    (h19 : form1596 x ≤ 0)
    (h20 : form1732 x ≤ 0)
    : False := by
  unfold form1201 form970 form822 form731 form719 form680 form524 form522 form515 form429 form246 form179 form62 form1191 form1207 form1340 form1378 form1401 form1578 form1596 form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 2 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 3 * h11 + 1 * h12 + 2 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 2 * h17 + 1 * h18 + 2 * h19 + 1 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 902 would falsify these necessary sign disjuncts. -/
theorem conflict902 (x : Fin 35 → ℝ)
    (h0 : form1201 x < 0)
    (h1 : 0 < form822 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form680 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form429 x)
    (h9 : 0 < form246 x)
    (h10 : 0 < form179 x)
    (h11 : form62 x < 0)
    (h12 : form970 x ≤ 0)
    (h13 : form1191 x ≤ 0)
    (h14 : 0 ≤ form1207 x)
    (h15 : form1340 x ≤ 0)
    (h16 : 0 ≤ form1378 x)
    (h17 : 0 ≤ form1401 x)
    (h18 : form1578 x ≤ 0)
    (h19 : form1596 x ≤ 0)
    (h20 : form1732 x ≤ 0)
    : False := by
  unfold form1201 form822 form731 form719 form680 form524 form522 form515 form429 form246 form179 form62 form970 form1191 form1207 form1340 form1378 form1401 form1578 form1596 form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 2 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 3 * h10 + 1 * h11 + 1 * h12 + 2 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 2 * h17 + 1 * h18 + 2 * h19 + 1 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 903 would falsify these necessary sign disjuncts. -/
theorem conflict903 (x : Fin 35 → ℝ)
    (h0 : form1108 x < 0)
    (h1 : form1046 x < 0)
    (h2 : 0 < form719 x)
    (h3 : 0 < form620 x)
    (h4 : 0 < form615 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form510 x)
    (h8 : form464 x < 0)
    (h9 : 0 < form463 x)
    (h10 : 0 < form429 x)
    (h11 : form404 x < 0)
    (h12 : 0 < form246 x)
    (h13 : form115 x < 0)
    (h14 : form62 x < 0)
    (h15 : 0 < form41 x)
    (h16 : 0 ≤ form1044 x)
    (h17 : 0 ≤ form1066 x)
    (h18 : form1348 x ≤ 0)
    (h19 : 0 ≤ form1704 x)
    (h20 : form1733 x ≤ 0)
    : False := by
  unfold form1108 form1046 form719 form620 form615 form524 form515 form510 form464 form463 form429 form404 form246 form115 form62 form41 form1044 form1066 form1348 form1704 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 2 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 4 * h7 + 1 * h8 + 1 * h9 + 5 * h10 + 1 * h11 + 3 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 3 * h16 + 2 * h17 + 1 * h18 + 2 * h19 + 1 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 904 would falsify these necessary sign disjuncts. -/
theorem conflict904 (x : Fin 35 → ℝ)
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
    (h14 : 0 ≤ form1191 x)
    (h15 : form1207 x ≤ 0)
    (h16 : form1231 x ≤ 0)
    (h17 : 0 ≤ form1356 x)
    (h18 : form1578 x ≤ 0)
    (h19 : 0 ≤ form1733 x)
    (h20 : 0 ≤ form1804 x)
    : False := by
  unfold form1066 form1044 form867 form719 form515 form464 form429 form132 form115 form62 form41 form1028 form1065 form1108 form1191 form1207 form1231 form1356 form1578 form1733 form1804 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 3 * h0 + 6 * h1 + 10 * h2 + 4 * h3 + 2 * h4 + 9 * h5 + 5 * h6 + 3 * h7 + 11 * h8 + 11 * h9 + 16 * h10 + 9 * h11 + 1 * h12 + 11 * h13 + 2 * h14 + 2 * h15 + 2 * h16 + 4 * h17 + 7 * h18 + 3 * h19 + 11 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 905 would falsify these necessary sign disjuncts. -/
theorem conflict905 (x : Fin 35 → ℝ)
    (h0 : 0 < form1066 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form624 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : form464 x < 0)
    (h9 : 0 < form429 x)
    (h10 : form404 x < 0)
    (h11 : 0 < form246 x)
    (h12 : form115 x < 0)
    (h13 : form62 x < 0)
    (h14 : 0 ≤ form1028 x)
    (h15 : form1065 x ≤ 0)
    (h16 : form1108 x ≤ 0)
    (h17 : 0 ≤ form1207 x)
    (h18 : form1356 x ≤ 0)
    (h19 : form1428 x ≤ 0)
    (h20 : form1733 x ≤ 0)
    : False := by
  unfold form1066 form731 form729 form719 form717 form624 form524 form522 form464 form429 form404 form246 form115 form62 form1028 form1065 form1108 form1207 form1356 form1428 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 8 * h0 + 2 * h1 + 2 * h2 + 6 * h3 + 2 * h4 + 1 * h5 + 9 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 5 * h11 + 1 * h12 + 3 * h13 + 2 * h14 + 2 * h15 + 1 * h16 + 2 * h17 + 4 * h18 + 1 * h19 + 1 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 906 would falsify these necessary sign disjuncts. -/
theorem conflict906 (x : Fin 35 → ℝ)
    (h0 : form955 x < 0)
    (h1 : form824 x < 0)
    (h2 : form808 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form519 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form463 x)
    (h10 : 0 < form429 x)
    (h11 : 0 < form246 x)
    (h12 : 0 ≤ form1044 x)
    (h13 : 0 ≤ form1068 x)
    (h14 : form1108 x ≤ 0)
    (h15 : form1356 x ≤ 0)
    (h16 : 0 ≤ form1370 x)
    (h17 : 0 ≤ form1480 x)
    (h18 : 0 ≤ form1551 x)
    (h19 : form1578 x ≤ 0)
    (h20 : form1612 x ≤ 0)
    : False := by
  unfold form955 form824 form808 form731 form719 form524 form522 form519 form515 form463 form429 form246 form1044 form1068 form1108 form1356 form1370 form1480 form1551 form1578 form1612 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 4 * h2 + 1 * h3 + 1 * h4 + 5 * h5 + 8 * h6 + 6 * h7 + 4 * h8 + 6 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 2 * h13 + 3 * h14 + 1 * h15 + 1 * h16 + 2 * h17 + 1 * h18 + 1 * h19 + 2 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 907 would falsify these necessary sign disjuncts. -/
theorem conflict907 (x : Fin 35 → ℝ)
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
    (h11 : form824 x ≤ 0)
    (h12 : 0 ≤ form1044 x)
    (h13 : 0 ≤ form1068 x)
    (h14 : form1108 x ≤ 0)
    (h15 : form1356 x ≤ 0)
    (h16 : 0 ≤ form1370 x)
    (h17 : 0 ≤ form1480 x)
    (h18 : 0 ≤ form1551 x)
    (h19 : form1578 x ≤ 0)
    (h20 : form1612 x ≤ 0)
    : False := by
  unfold form955 form808 form731 form719 form524 form522 form519 form515 form463 form429 form246 form824 form1044 form1068 form1108 form1356 form1370 form1480 form1551 form1578 form1612 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 4 * h1 + 1 * h2 + 1 * h3 + 5 * h4 + 8 * h5 + 6 * h6 + 4 * h7 + 6 * h8 + 1 * h9 + 2 * h10 + 2 * h11 + 1 * h12 + 2 * h13 + 3 * h14 + 1 * h15 + 1 * h16 + 2 * h17 + 1 * h18 + 1 * h19 + 2 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 908 would falsify these necessary sign disjuncts. -/
theorem conflict908 (x : Fin 35 → ℝ)
    (h0 : form955 x < 0)
    (h1 : form808 x < 0)
    (h2 : 0 < form729 x)
    (h3 : 0 < form624 x)
    (h4 : 0 < form620 x)
    (h5 : 0 < form615 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form510 x)
    (h8 : 0 < form463 x)
    (h9 : 0 < form429 x)
    (h10 : 0 < form246 x)
    (h11 : form98 x < 0)
    (h12 : 0 < form61 x)
    (h13 : 0 < form41 x)
    (h14 : 0 < form20 x)
    (h15 : form1028 x ≤ 0)
    (h16 : 0 ≤ form1124 x)
    (h17 : 0 ≤ form1504 x)
    (h18 : form1577 x ≤ 0)
    (h19 : 0 ≤ form1704 x)
    (h20 : form1733 x ≤ 0)
    : False := by
  unfold form955 form808 form729 form624 form620 form615 form515 form510 form463 form429 form246 form98 form61 form41 form20 form1028 form1124 form1504 form1577 form1704 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 8 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 2 * h8 + 4 * h9 + 3 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 2 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 3 * h18 + 2 * h19 + 1 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 909 would falsify these necessary sign disjuncts. -/
theorem conflict909 (x : Fin 35 → ℝ)
    (h0 : 0 < form909 x)
    (h1 : form824 x < 0)
    (h2 : 0 < form734 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form524 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form519 x)
    (h10 : 0 < form515 x)
    (h11 : form464 x < 0)
    (h12 : 0 < form429 x)
    (h13 : 0 < form246 x)
    (h14 : 0 < form41 x)
    (h15 : 0 ≤ form1066 x)
    (h16 : form1140 x ≤ 0)
    (h17 : form1356 x ≤ 0)
    (h18 : form1401 x ≤ 0)
    (h19 : 0 ≤ form1504 x)
    (h20 : form1612 x ≤ 0)
    : False := by
  unfold form909 form824 form734 form731 form729 form719 form717 form524 form522 form519 form515 form464 form429 form246 form41 form1066 form1140 form1356 form1401 form1504 form1612 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 4 * h3 + 3 * h4 + 4 * h5 + 3 * h6 + 5 * h7 + 3 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 4 * h13 + 1 * h14 + 4 * h15 + 1 * h16 + 4 * h17 + 2 * h18 + 4 * h19 + 1 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 910 would falsify these necessary sign disjuncts. -/
theorem conflict910 (x : Fin 35 → ℝ)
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
    (h14 : form1068 x ≤ 0)
    (h15 : 0 ≤ form1354 x)
    (h16 : form1356 x ≤ 0)
    (h17 : form1486 x ≤ 0)
    (h18 : 0 ≤ form1504 x)
    (h19 : form1578 x ≤ 0)
    (h20 : form1612 x ≤ 0)
    (h21 : form1733 x ≤ 0)
    : False := by
  unfold form1734 form1732 form719 form620 form615 form524 form522 form515 form510 form429 form246 form179 form1044 form1066 form1068 form1354 form1356 form1486 form1504 form1578 form1612 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 16 * h1 + 8 * h2 + 1 * h3 + 1 * h4 + 41 * h5 + 17 * h6 + 19 * h7 + 1 * h8 + 4 * h9 + 25 * h10 + 10 * h11 + 7 * h12 + 13 * h13 + 4 * h14 + 3 * h15 + 3 * h16 + 11 * h17 + 9 * h18 + 8 * h19 + 4 * h20 + 25 * h21
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 911 would falsify these necessary sign disjuncts. -/
theorem conflict911 (x : Fin 35 → ℝ)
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
    (h14 : form1068 x ≤ 0)
    (h15 : form1356 x ≤ 0)
    (h16 : 0 ≤ form1449 x)
    (h17 : form1486 x ≤ 0)
    (h18 : 0 ≤ form1504 x)
    (h19 : form1578 x ≤ 0)
    (h20 : form1612 x ≤ 0)
    (h21 : form1733 x ≤ 0)
    : False := by
  unfold form1734 form1732 form719 form620 form615 form524 form522 form515 form510 form429 form246 form179 form1044 form1066 form1068 form1356 form1449 form1486 form1504 form1578 form1612 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 14 * h1 + 7 * h2 + 2 * h3 + 2 * h4 + 34 * h5 + 13 * h6 + 17 * h7 + 2 * h8 + 5 * h9 + 23 * h10 + 8 * h11 + 5 * h12 + 11 * h13 + 5 * h14 + 3 * h15 + 3 * h16 + 10 * h17 + 9 * h18 + 7 * h19 + 5 * h20 + 20 * h21
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 912 would falsify these necessary sign disjuncts. -/
theorem conflict912 (x : Fin 35 → ℝ)
    (h0 : form1734 x < 0)
    (h1 : 0 < form1577 x)
    (h2 : form1401 x < 0)
    (h3 : form1037 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form620 x)
    (h7 : 0 < form615 x)
    (h8 : 0 < form524 x)
    (h9 : 0 < form522 x)
    (h10 : 0 < form515 x)
    (h11 : 0 < form510 x)
    (h12 : 0 < form504 x)
    (h13 : 0 < form429 x)
    (h14 : 0 < form246 x)
    (h15 : 0 < form179 x)
    (h16 : form115 x < 0)
    (h17 : form62 x < 0)
    (h18 : 0 < form41 x)
    (h19 : 0 ≤ form1092 x)
    (h20 : form1578 x ≤ 0)
    (h21 : 0 ≤ form1733 x)
    : False := by
  unfold form1734 form1577 form1401 form1037 form731 form719 form620 form615 form524 form522 form515 form510 form504 form429 form246 form179 form115 form62 form41 form1092 form1578 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 3 * h1 + 1 * h2 + 1 * h3 + 3 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 2 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 5 * h17 + 3 * h18 + 1 * h19 + 2 * h20 + 1 * h21
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 913 would falsify these necessary sign disjuncts. -/
theorem conflict913 (x : Fin 35 → ℝ)
    (h0 : form1734 x < 0)
    (h1 : 0 < form1577 x)
    (h2 : form1401 x < 0)
    (h3 : form1037 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form620 x)
    (h7 : 0 < form615 x)
    (h8 : 0 < form524 x)
    (h9 : 0 < form522 x)
    (h10 : 0 < form515 x)
    (h11 : 0 < form510 x)
    (h12 : 0 < form504 x)
    (h13 : 0 < form429 x)
    (h14 : 0 < form246 x)
    (h15 : 0 < form179 x)
    (h16 : form115 x < 0)
    (h17 : form62 x < 0)
    (h18 : 0 < form41 x)
    (h19 : 0 ≤ form1124 x)
    (h20 : form1578 x ≤ 0)
    (h21 : 0 ≤ form1733 x)
    : False := by
  unfold form1734 form1577 form1401 form1037 form731 form719 form620 form615 form524 form522 form515 form510 form504 form429 form246 form179 form115 form62 form41 form1124 form1578 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 2 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 4 * h17 + 3 * h18 + 1 * h19 + 1 * h20 + 1 * h21
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 914 would falsify these necessary sign disjuncts. -/
theorem conflict914 (x : Fin 35 → ℝ)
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
    (h11 : 0 < form179 x)
    (h12 : form62 x < 0)
    (h13 : 0 < form41 x)
    (h14 : 0 ≤ form1207 x)
    (h15 : 0 ≤ form1338 x)
    (h16 : form1356 x ≤ 0)
    (h17 : form1370 x ≤ 0)
    (h18 : form1401 x ≤ 0)
    (h19 : form1578 x ≤ 0)
    (h20 : 0 ≤ form1612 x)
    (h21 : 0 ≤ form1732 x)
    : False := by
  unfold form1734 form1436 form955 form808 form731 form719 form524 form522 form515 form429 form246 form179 form62 form41 form1207 form1338 form1356 form1370 form1401 form1578 form1612 form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 14 * h2 + 20 * h3 + 14 * h4 + 8 * h5 + 9 * h6 + 5 * h7 + 2 * h8 + 2 * h9 + 2 * h10 + 1 * h11 + 10 * h12 + 4 * h13 + 1 * h14 + 1 * h15 + 4 * h16 + 1 * h17 + 4 * h18 + 8 * h19 + 11 * h20 + 3 * h21
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 915 would falsify these necessary sign disjuncts. -/
theorem conflict915 (x : Fin 35 → ℝ)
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
    (h11 : 0 < form179 x)
    (h12 : form62 x < 0)
    (h13 : 0 < form41 x)
    (h14 : 0 ≤ form1207 x)
    (h15 : form1356 x ≤ 0)
    (h16 : form1370 x ≤ 0)
    (h17 : form1401 x ≤ 0)
    (h18 : 0 ≤ form1433 x)
    (h19 : form1578 x ≤ 0)
    (h20 : 0 ≤ form1612 x)
    (h21 : 0 ≤ form1732 x)
    : False := by
  unfold form1734 form1436 form955 form808 form731 form719 form524 form522 form515 form429 form246 form179 form62 form41 form1207 form1356 form1370 form1401 form1433 form1578 form1612 form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 14 * h2 + 20 * h3 + 14 * h4 + 8 * h5 + 9 * h6 + 5 * h7 + 2 * h8 + 2 * h9 + 2 * h10 + 1 * h11 + 10 * h12 + 3 * h13 + 1 * h14 + 4 * h15 + 1 * h16 + 4 * h17 + 1 * h18 + 8 * h19 + 11 * h20 + 3 * h21
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 916 would falsify these necessary sign disjuncts. -/
theorem conflict916 (x : Fin 35 → ℝ)
    (h0 : form1734 x < 0)
    (h1 : form1225 x < 0)
    (h2 : 0 < form1031 x)
    (h3 : 0 < form1030 x)
    (h4 : form1007 x < 0)
    (h5 : form955 x < 0)
    (h6 : 0 < form731 x)
    (h7 : 0 < form729 x)
    (h8 : 0 < form719 x)
    (h9 : 0 < form717 x)
    (h10 : 0 < form680 x)
    (h11 : 0 < form522 x)
    (h12 : 0 < form515 x)
    (h13 : 0 < form429 x)
    (h14 : form115 x < 0)
    (h15 : 0 ≤ form1207 x)
    (h16 : 0 ≤ form1340 x)
    (h17 : 0 ≤ form1378 x)
    (h18 : 0 ≤ form1425 x)
    (h19 : form1578 x ≤ 0)
    (h20 : 0 ≤ form1596 x)
    (h21 : form1660 x ≤ 0)
    : False := by
  unfold form1734 form1225 form1031 form1030 form1007 form955 form731 form729 form719 form717 form680 form522 form515 form429 form115 form1207 form1340 form1378 form1425 form1578 form1596 form1660 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 4 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 5 * h5 + 10 * h6 + 1 * h7 + 9 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 3 * h13 + 1 * h14 + 3 * h15 + 2 * h16 + 3 * h17 + 1 * h18 + 4 * h19 + 1 * h20 + 6 * h21
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 917 would falsify these necessary sign disjuncts. -/
theorem conflict917 (x : Fin 35 → ℝ)
    (h0 : form1733 x < 0)
    (h1 : form1432 x < 0)
    (h2 : form1046 x < 0)
    (h3 : form955 x < 0)
    (h4 : form922 x < 0)
    (h5 : 0 < form731 x)
    (h6 : 0 < form719 x)
    (h7 : 0 < form717 x)
    (h8 : 0 < form615 x)
    (h9 : 0 < form524 x)
    (h10 : 0 < form522 x)
    (h11 : 0 < form515 x)
    (h12 : 0 < form510 x)
    (h13 : 0 < form429 x)
    (h14 : 0 < form246 x)
    (h15 : 0 < form179 x)
    (h16 : form62 x < 0)
    (h17 : form1401 x ≤ 0)
    (h18 : form1428 x ≤ 0)
    (h19 : form1486 x ≤ 0)
    (h20 : 0 ≤ form1612 x)
    (h21 : 0 ≤ form1732 x)
    : False := by
  unfold form1733 form1432 form1046 form955 form922 form731 form719 form717 form615 form524 form522 form515 form510 form429 form246 form179 form62 form1401 form1428 form1486 form1612 form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 5 * h0 + 1 * h1 + 2 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 9 * h9 + 8 * h10 + 2 * h11 + 4 * h12 + 4 * h13 + 2 * h14 + 4 * h15 + 4 * h16 + 4 * h17 + 1 * h18 + 2 * h19 + 6 * h20 + 5 * h21
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 918 would falsify these necessary sign disjuncts. -/
theorem conflict918 (x : Fin 35 → ℝ)
    (h0 : 0 < form1732 x)
    (h1 : 0 < form976 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form620 x)
    (h6 : 0 < form615 x)
    (h7 : 0 < form524 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form515 x)
    (h10 : 0 < form510 x)
    (h11 : 0 < form429 x)
    (h12 : 0 < form246 x)
    (h13 : 0 ≤ form1044 x)
    (h14 : 0 ≤ form1066 x)
    (h15 : form1076 x ≤ 0)
    (h16 : 0 ≤ form1231 x)
    (h17 : form1436 x ≤ 0)
    (h18 : form1486 x ≤ 0)
    (h19 : 0 ≤ form1504 x)
    (h20 : form1578 x ≤ 0)
    (h21 : form1733 x ≤ 0)
    : False := by
  unfold form1732 form976 form731 form729 form719 form620 form615 form524 form522 form515 form510 form429 form246 form1044 form1066 form1076 form1231 form1436 form1486 form1504 form1578 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 5 * h7 + 2 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 4 * h12 + 1 * h13 + 3 * h14 + 2 * h15 + 1 * h16 + 2 * h17 + 2 * h18 + 1 * h19 + 2 * h20 + 5 * h21
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 919 would falsify these necessary sign disjuncts. -/
theorem conflict919 (x : Fin 35 → ℝ)
    (h0 : 0 < form1732 x)
    (h1 : form955 x < 0)
    (h2 : form808 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form620 x)
    (h5 : 0 < form615 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form510 x)
    (h9 : 0 < form429 x)
    (h10 : 0 < form246 x)
    (h11 : 0 < form179 x)
    (h12 : 0 < form60 x)
    (h13 : 0 < form41 x)
    (h14 : form1028 x ≤ 0)
    (h15 : form1044 x ≤ 0)
    (h16 : 0 ≤ form1065 x)
    (h17 : 0 ≤ form1191 x)
    (h18 : form1486 x ≤ 0)
    (h19 : 0 ≤ form1504 x)
    (h20 : form1578 x ≤ 0)
    (h21 : form1733 x ≤ 0)
    : False := by
  unfold form1732 form955 form808 form731 form620 form615 form524 form515 form510 form429 form246 form179 form60 form41 form1028 form1044 form1065 form1191 form1486 form1504 form1578 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 5 * h0 + 3 * h1 + 12 * h2 + 3 * h3 + 3 * h4 + 3 * h5 + 10 * h6 + 8 * h7 + 3 * h8 + 3 * h9 + 11 * h10 + 2 * h11 + 2 * h12 + 2 * h13 + 3 * h14 + 1 * h15 + 4 * h16 + 3 * h17 + 4 * h18 + 7 * h19 + 7 * h20 + 9 * h21
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 920 would falsify these necessary sign disjuncts. -/
theorem conflict920 (x : Fin 35 → ℝ)
    (h0 : form1461 x < 0)
    (h1 : form1045 x < 0)
    (h2 : form955 x < 0)
    (h3 : 0 < form902 x)
    (h4 : form808 x < 0)
    (h5 : 0 < form731 x)
    (h6 : 0 < form719 x)
    (h7 : 0 < form524 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form519 x)
    (h10 : 0 < form515 x)
    (h11 : 0 < form510 x)
    (h12 : 0 < form504 x)
    (h13 : 0 < form463 x)
    (h14 : 0 < form429 x)
    (h15 : 0 < form246 x)
    (h16 : 0 ≤ form1044 x)
    (h17 : 0 ≤ form1068 x)
    (h18 : form1108 x ≤ 0)
    (h19 : 0 ≤ form1480 x)
    (h20 : form1578 x ≤ 0)
    (h21 : form1612 x ≤ 0)
    : False := by
  unfold form1461 form1045 form955 form902 form808 form731 form719 form524 form522 form519 form515 form510 form504 form463 form429 form246 form1044 form1068 form1108 form1480 form1578 form1612 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 2 * h3 + 4 * h4 + 2 * h5 + 1 * h6 + 3 * h7 + 8 * h8 + 7 * h9 + 6 * h10 + 2 * h11 + 1 * h12 + 6 * h13 + 1 * h14 + 2 * h15 + 1 * h16 + 2 * h17 + 3 * h18 + 2 * h19 + 1 * h20 + 1 * h21
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 921 would falsify these necessary sign disjuncts. -/
theorem conflict921 (x : Fin 35 → ℝ)
    (h0 : form1330 x < 0)
    (h1 : 0 < form1066 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form624 x)
    (h7 : 0 < form524 x)
    (h8 : 0 < form522 x)
    (h9 : form464 x < 0)
    (h10 : 0 < form429 x)
    (h11 : form404 x < 0)
    (h12 : 0 < form246 x)
    (h13 : form115 x < 0)
    (h14 : form62 x < 0)
    (h15 : 0 ≤ form1028 x)
    (h16 : form1065 x ≤ 0)
    (h17 : form1108 x ≤ 0)
    (h18 : 0 ≤ form1207 x)
    (h19 : form1356 x ≤ 0)
    (h20 : form1460 x ≤ 0)
    (h21 : form1733 x ≤ 0)
    : False := by
  unfold form1330 form1066 form731 form729 form719 form717 form624 form524 form522 form464 form429 form404 form246 form115 form62 form1028 form1065 form1108 form1207 form1356 form1460 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 8 * h1 + 2 * h2 + 2 * h3 + 6 * h4 + 2 * h5 + 1 * h6 + 9 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 5 * h12 + 1 * h13 + 3 * h14 + 2 * h15 + 2 * h16 + 1 * h17 + 2 * h18 + 4 * h19 + 1 * h20 + 1 * h21
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 922 would falsify these necessary sign disjuncts. -/
theorem conflict922 (x : Fin 35 → ℝ)
    (h0 : 0 < form1240 x)
    (h1 : form1201 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form624 x)
    (h7 : 0 < form620 x)
    (h8 : 0 < form615 x)
    (h9 : 0 < form524 x)
    (h10 : 0 < form522 x)
    (h11 : 0 < form510 x)
    (h12 : 0 < form429 x)
    (h13 : 0 < form179 x)
    (h14 : form62 x < 0)
    (h15 : 0 < form41 x)
    (h16 : 0 ≤ form1207 x)
    (h17 : form1356 x ≤ 0)
    (h18 : 0 ≤ form1401 x)
    (h19 : form1428 x ≤ 0)
    (h20 : form1578 x ≤ 0)
    (h21 : 0 ≤ form1732 x)
    : False := by
  unfold form1240 form1201 form731 form729 form719 form717 form624 form620 form615 form524 form522 form510 form429 form179 form62 form41 form1207 form1356 form1401 form1428 form1578 form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 4 * h1 + 5 * h2 + 1 * h3 + 4 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 5 * h9 + 2 * h10 + 1 * h11 + 3 * h12 + 1 * h13 + 6 * h14 + 3 * h15 + 1 * h16 + 2 * h17 + 2 * h18 + 1 * h19 + 2 * h20 + 2 * h21
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 923 would falsify these necessary sign disjuncts. -/
theorem conflict923 (x : Fin 35 → ℝ)
    (h0 : 0 < form1240 x)
    (h1 : form1201 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form624 x)
    (h7 : 0 < form620 x)
    (h8 : 0 < form615 x)
    (h9 : 0 < form524 x)
    (h10 : 0 < form522 x)
    (h11 : 0 < form510 x)
    (h12 : 0 < form429 x)
    (h13 : 0 < form179 x)
    (h14 : form62 x < 0)
    (h15 : 0 < form41 x)
    (h16 : 0 ≤ form1207 x)
    (h17 : form1356 x ≤ 0)
    (h18 : 0 ≤ form1401 x)
    (h19 : form1460 x ≤ 0)
    (h20 : form1578 x ≤ 0)
    (h21 : 0 ≤ form1732 x)
    : False := by
  unfold form1240 form1201 form731 form729 form719 form717 form624 form620 form615 form524 form522 form510 form429 form179 form62 form41 form1207 form1356 form1401 form1460 form1578 form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 5 * h1 + 6 * h2 + 1 * h3 + 4 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 6 * h9 + 3 * h10 + 1 * h11 + 3 * h12 + 1 * h13 + 7 * h14 + 4 * h15 + 1 * h16 + 2 * h17 + 2 * h18 + 1 * h19 + 3 * h20 + 2 * h21
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 924 would falsify these necessary sign disjuncts. -/
theorem conflict924 (x : Fin 35 → ℝ)
    (h0 : 0 < form1240 x)
    (h1 : form1201 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form624 x)
    (h7 : 0 < form620 x)
    (h8 : 0 < form615 x)
    (h9 : 0 < form524 x)
    (h10 : 0 < form522 x)
    (h11 : 0 < form510 x)
    (h12 : 0 < form429 x)
    (h13 : 0 < form179 x)
    (h14 : form62 x < 0)
    (h15 : 0 < form41 x)
    (h16 : 0 ≤ form1207 x)
    (h17 : form1356 x ≤ 0)
    (h18 : 0 ≤ form1401 x)
    (h19 : form1484 x ≤ 0)
    (h20 : form1578 x ≤ 0)
    (h21 : 0 ≤ form1732 x)
    : False := by
  unfold form1240 form1201 form731 form729 form719 form717 form624 form620 form615 form524 form522 form510 form429 form179 form62 form41 form1207 form1356 form1401 form1484 form1578 form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 6 * h1 + 7 * h2 + 1 * h3 + 5 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 6 * h9 + 2 * h10 + 1 * h11 + 3 * h12 + 1 * h13 + 8 * h14 + 4 * h15 + 1 * h16 + 2 * h17 + 3 * h18 + 1 * h19 + 4 * h20 + 2 * h21
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 925 would falsify these necessary sign disjuncts. -/
theorem conflict925 (x : Fin 35 → ℝ)
    (h0 : form1225 x < 0)
    (h1 : form1077 x < 0)
    (h2 : form955 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form510 x)
    (h8 : 0 < form504 x)
    (h9 : 0 < form246 x)
    (h10 : form62 x < 0)
    (h11 : 0 < form41 x)
    (h12 : 0 ≤ form1044 x)
    (h13 : form1340 x ≤ 0)
    (h14 : 0 ≤ form1378 x)
    (h15 : 0 ≤ form1425 x)
    (h16 : 0 ≤ form1449 x)
    (h17 : form1486 x ≤ 0)
    (h18 : form1578 x ≤ 0)
    (h19 : 0 ≤ form1604 x)
    (h20 : 0 ≤ form1685 x)
    (h21 : form1733 x ≤ 0)
    : False := by
  unfold form1225 form1077 form955 form731 form719 form524 form515 form510 form504 form246 form62 form41 form1044 form1340 form1378 form1425 form1449 form1486 form1578 form1604 form1685 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 16 * h0 + 2 * h1 + 4 * h2 + 20 * h3 + 11 * h4 + 12 * h5 + 3 * h6 + 2 * h7 + 2 * h8 + 2 * h9 + 12 * h10 + 1 * h11 + 2 * h12 + 4 * h13 + 4 * h14 + 13 * h15 + 2 * h16 + 1 * h17 + 15 * h18 + 2 * h19 + 1 * h20 + 6 * h21
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 926 would falsify these necessary sign disjuncts. -/
theorem conflict926 (x : Fin 35 → ℝ)
    (h0 : form1225 x < 0)
    (h1 : 0 < form1031 x)
    (h2 : 0 < form1030 x)
    (h3 : form955 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form680 x)
    (h7 : 0 < form524 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form515 x)
    (h10 : 0 < form429 x)
    (h11 : 0 < form246 x)
    (h12 : form62 x < 0)
    (h13 : 0 < form41 x)
    (h14 : 0 ≤ form1028 x)
    (h15 : 0 ≤ form1207 x)
    (h16 : form1231 x ≤ 0)
    (h17 : form1340 x ≤ 0)
    (h18 : 0 ≤ form1378 x)
    (h19 : 0 ≤ form1425 x)
    (h20 : form1578 x ≤ 0)
    (h21 : form1733 x ≤ 0)
    : False := by
  unfold form1225 form1031 form1030 form955 form731 form719 form680 form524 form522 form515 form429 form246 form62 form41 form1028 form1207 form1231 form1340 form1378 form1425 form1578 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 37 * h0 + 1 * h1 + 1 * h2 + 11 * h3 + 48 * h4 + 28 * h5 + 1 * h6 + 23 * h7 + 2 * h8 + 5 * h9 + 1 * h10 + 4 * h11 + 30 * h12 + 7 * h13 + 4 * h14 + 10 * h15 + 4 * h16 + 6 * h17 + 9 * h18 + 28 * h19 + 33 * h20 + 8 * h21
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 927 would falsify these necessary sign disjuncts. -/
theorem conflict927 (x : Fin 35 → ℝ)
    (h0 : form1225 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form620 x)
    (h4 : 0 < form615 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form510 x)
    (h9 : form62 x < 0)
    (h10 : 0 < form41 x)
    (h11 : 0 ≤ form1044 x)
    (h12 : form1340 x ≤ 0)
    (h13 : 0 ≤ form1378 x)
    (h14 : 0 ≤ form1425 x)
    (h15 : form1486 x ≤ 0)
    (h16 : form1532 x ≤ 0)
    (h17 : form1578 x ≤ 0)
    (h18 : 0 ≤ form1604 x)
    (h19 : 0 ≤ form1685 x)
    (h20 : form1733 x ≤ 0)
    (h21 : 0 ≤ form1796 x)
    : False := by
  unfold form1225 form731 form719 form620 form615 form524 form522 form515 form510 form62 form41 form1044 form1340 form1378 form1425 form1486 form1532 form1578 form1604 form1685 form1733 form1796 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 10 * h0 + 10 * h1 + 5 * h2 + 2 * h3 + 2 * h4 + 12 * h5 + 2 * h6 + 1 * h7 + 2 * h8 + 10 * h9 + 1 * h10 + 2 * h11 + 4 * h12 + 4 * h13 + 9 * h14 + 1 * h15 + 2 * h16 + 9 * h17 + 2 * h18 + 3 * h19 + 6 * h20 + 2 * h21
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 928 would falsify these necessary sign disjuncts. -/
theorem conflict928 (x : Fin 35 → ℝ)
    (h0 : 0 < form1066 x)
    (h1 : 0 < form719 x)
    (h2 : 0 < form620 x)
    (h3 : 0 < form615 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form510 x)
    (h8 : 0 < form429 x)
    (h9 : 0 < form246 x)
    (h10 : form62 x < 0)
    (h11 : form1065 x ≤ 0)
    (h12 : form1100 x ≤ 0)
    (h13 : 0 ≤ form1338 x)
    (h14 : form1340 x ≤ 0)
    (h15 : 0 ≤ form1425 x)
    (h16 : form1486 x ≤ 0)
    (h17 : form1578 x ≤ 0)
    (h18 : form1604 x ≤ 0)
    (h19 : 0 ≤ form1685 x)
    (h20 : form1733 x ≤ 0)
    (h21 : 0 ≤ form1796 x)
    : False := by
  unfold form1066 form719 form620 form615 form524 form522 form515 form510 form429 form246 form62 form1065 form1100 form1338 form1340 form1425 form1486 form1578 form1604 form1685 form1733 form1796 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 27 * h0 + 11 * h1 + 4 * h2 + 4 * h3 + 44 * h4 + 8 * h5 + 3 * h6 + 4 * h7 + 1 * h8 + 12 * h9 + 20 * h10 + 17 * h11 + 6 * h12 + 2 * h13 + 7 * h14 + 1 * h15 + 5 * h16 + 3 * h17 + 1 * h18 + 1 * h19 + 13 * h20 + 6 * h21
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 929 would falsify these necessary sign disjuncts. -/
theorem conflict929 (x : Fin 35 → ℝ)
    (h0 : 0 < form1066 x)
    (h1 : 0 < form719 x)
    (h2 : 0 < form620 x)
    (h3 : 0 < form615 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form510 x)
    (h8 : 0 < form429 x)
    (h9 : 0 < form246 x)
    (h10 : form62 x < 0)
    (h11 : form1065 x ≤ 0)
    (h12 : form1100 x ≤ 0)
    (h13 : form1340 x ≤ 0)
    (h14 : 0 ≤ form1425 x)
    (h15 : 0 ≤ form1433 x)
    (h16 : form1486 x ≤ 0)
    (h17 : form1578 x ≤ 0)
    (h18 : form1604 x ≤ 0)
    (h19 : 0 ≤ form1685 x)
    (h20 : form1733 x ≤ 0)
    (h21 : 0 ≤ form1796 x)
    : False := by
  unfold form1066 form719 form620 form615 form524 form522 form515 form510 form429 form246 form62 form1065 form1100 form1340 form1425 form1433 form1486 form1578 form1604 form1685 form1733 form1796 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 25 * h0 + 11 * h1 + 4 * h2 + 4 * h3 + 40 * h4 + 8 * h5 + 3 * h6 + 4 * h7 + 3 * h8 + 12 * h9 + 20 * h10 + 15 * h11 + 6 * h12 + 5 * h13 + 1 * h14 + 2 * h15 + 5 * h16 + 3 * h17 + 3 * h18 + 1 * h19 + 11 * h20 + 6 * h21
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 930 would falsify these necessary sign disjuncts. -/
theorem conflict930 (x : Fin 35 → ℝ)
    (h0 : form1045 x < 0)
    (h1 : form955 x < 0)
    (h2 : 0 < form902 x)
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
    (h13 : 0 < form429 x)
    (h14 : 0 < form246 x)
    (h15 : 0 ≤ form1044 x)
    (h16 : 0 ≤ form1068 x)
    (h17 : form1108 x ≤ 0)
    (h18 : 0 ≤ form1480 x)
    (h19 : form1484 x ≤ 0)
    (h20 : form1578 x ≤ 0)
    (h21 : form1612 x ≤ 0)
    : False := by
  unfold form1045 form955 form902 form808 form731 form719 form524 form522 form519 form515 form510 form504 form463 form429 form246 form1044 form1068 form1108 form1480 form1484 form1578 form1612 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 4 * h3 + 2 * h4 + 1 * h5 + 4 * h6 + 10 * h7 + 9 * h8 + 7 * h9 + 3 * h10 + 1 * h11 + 7 * h12 + 1 * h13 + 2 * h14 + 1 * h15 + 2 * h16 + 3 * h17 + 2 * h18 + 1 * h19 + 1 * h20 + 1 * h21
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 931 would falsify these necessary sign disjuncts. -/
theorem conflict931 (x : Fin 35 → ℝ)
    (h0 : form1045 x < 0)
    (h1 : 0 < form902 x)
    (h2 : form808 x < 0)
    (h3 : 0 < form719 x)
    (h4 : 0 < form689 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form519 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form510 x)
    (h10 : 0 < form504 x)
    (h11 : 0 < form429 x)
    (h12 : 0 < form246 x)
    (h13 : form115 x < 0)
    (h14 : 0 ≤ form1044 x)
    (h15 : 0 ≤ form1068 x)
    (h16 : form1108 x ≤ 0)
    (h17 : 0 ≤ form1330 x)
    (h18 : 0 ≤ form1378 x)
    (h19 : form1460 x ≤ 0)
    (h20 : 0 ≤ form1527 x)
    (h21 : form1612 x ≤ 0)
    : False := by
  unfold form1045 form902 form808 form719 form689 form524 form522 form519 form515 form510 form504 form429 form246 form115 form1044 form1068 form1108 form1330 form1378 form1460 form1527 form1612 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 12 * h3 + 2 * h4 + 6 * h5 + 5 * h6 + 15 * h7 + 9 * h8 + 3 * h9 + 1 * h10 + 1 * h11 + 3 * h12 + 11 * h13 + 1 * h14 + 3 * h15 + 4 * h16 + 1 * h17 + 8 * h18 + 1 * h19 + 3 * h20 + 4 * h21
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 932 would falsify these necessary sign disjuncts. -/
theorem conflict932 (x : Fin 35 → ℝ)
    (h0 : form1045 x < 0)
    (h1 : 0 < form902 x)
    (h2 : form808 x < 0)
    (h3 : 0 < form719 x)
    (h4 : 0 < form689 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form519 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form510 x)
    (h10 : 0 < form504 x)
    (h11 : 0 < form429 x)
    (h12 : 0 < form246 x)
    (h13 : form115 x < 0)
    (h14 : 0 ≤ form1044 x)
    (h15 : 0 ≤ form1068 x)
    (h16 : form1108 x ≤ 0)
    (h17 : 0 ≤ form1330 x)
    (h18 : 0 ≤ form1378 x)
    (h19 : form1484 x ≤ 0)
    (h20 : 0 ≤ form1527 x)
    (h21 : form1612 x ≤ 0)
    : False := by
  unfold form1045 form902 form808 form719 form689 form524 form522 form519 form515 form510 form504 form429 form246 form115 form1044 form1068 form1108 form1330 form1378 form1484 form1527 form1612 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 13 * h3 + 2 * h4 + 6 * h5 + 4 * h6 + 15 * h7 + 9 * h8 + 3 * h9 + 1 * h10 + 1 * h11 + 3 * h12 + 12 * h13 + 1 * h14 + 3 * h15 + 4 * h16 + 1 * h17 + 9 * h18 + 1 * h19 + 3 * h20 + 4 * h21
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 933 would falsify these necessary sign disjuncts. -/
theorem conflict933 (x : Fin 35 → ℝ)
    (h0 : form955 x < 0)
    (h1 : form808 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form463 x)
    (h9 : 0 < form429 x)
    (h10 : 0 < form246 x)
    (h11 : 0 < form179 x)
    (h12 : 0 < form129 x)
    (h13 : form62 x < 0)
    (h14 : 0 < form41 x)
    (h15 : form1028 x ≤ 0)
    (h16 : 0 ≤ form1124 x)
    (h17 : 0 ≤ form1207 x)
    (h18 : form1356 x ≤ 0)
    (h19 : 0 ≤ form1504 x)
    (h20 : form1578 x ≤ 0)
    (h21 : form1733 x ≤ 0)
    : False := by
  unfold form955 form808 form731 form729 form719 form717 form524 form515 form463 form429 form246 form179 form129 form62 form41 form1028 form1124 form1207 form1356 form1504 form1578 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 7 * h0 + 16 * h1 + 8 * h2 + 1 * h3 + 6 * h4 + 1 * h5 + 7 * h6 + 4 * h7 + 2 * h8 + 3 * h9 + 7 * h10 + 3 * h11 + 2 * h12 + 4 * h13 + 6 * h14 + 2 * h15 + 3 * h16 + 1 * h17 + 2 * h18 + 4 * h19 + 5 * h20 + 1 * h21
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 934 would falsify these necessary sign disjuncts. -/
theorem conflict934 (x : Fin 35 → ℝ)
    (h0 : form1735 x < 0)
    (h1 : 0 < form994 x)
    (h2 : 0 < form909 x)
    (h3 : form824 x < 0)
    (h4 : 0 < form734 x)
    (h5 : 0 < form731 x)
    (h6 : 0 < form719 x)
    (h7 : 0 < form524 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form515 x)
    (h10 : form464 x < 0)
    (h11 : 0 < form429 x)
    (h12 : 0 < form246 x)
    (h13 : 0 < form179 x)
    (h14 : form132 x < 0)
    (h15 : form62 x < 0)
    (h16 : 0 ≤ form1044 x)
    (h17 : 0 ≤ form1066 x)
    (h18 : form1156 x ≤ 0)
    (h19 : form1356 x ≤ 0)
    (h20 : form1401 x ≤ 0)
    (h21 : 0 ≤ form1504 x)
    (h22 : 0 ≤ form1734 x)
    : False := by
  unfold form1735 form994 form909 form824 form734 form731 form719 form524 form522 form515 form464 form429 form246 form179 form132 form62 form1044 form1066 form1156 form1356 form1401 form1504 form1734 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 6 * h3 + 2 * h4 + 2 * h5 + 3 * h6 + 4 * h7 + 2 * h8 + 1 * h9 + 3 * h10 + 3 * h11 + 6 * h12 + 1 * h13 + 4 * h14 + 2 * h15 + 1 * h16 + 4 * h17 + 2 * h18 + 4 * h19 + 2 * h20 + 5 * h21 + 1 * h22
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 935 would falsify these necessary sign disjuncts. -/
theorem conflict935 (x : Fin 35 → ℝ)
    (h0 : form1734 x < 0)
    (h1 : form1330 x < 0)
    (h2 : 0 < form719 x)
    (h3 : 0 < form620 x)
    (h4 : 0 < form615 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form510 x)
    (h8 : form464 x < 0)
    (h9 : 0 < form463 x)
    (h10 : 0 < form429 x)
    (h11 : 0 < form246 x)
    (h12 : 0 < form179 x)
    (h13 : form132 x < 0)
    (h14 : form115 x < 0)
    (h15 : form62 x < 0)
    (h16 : 0 < form41 x)
    (h17 : 0 ≤ form1044 x)
    (h18 : 0 ≤ form1066 x)
    (h19 : 0 ≤ form1207 x)
    (h20 : form1332 x ≤ 0)
    (h21 : form1356 x ≤ 0)
    (h22 : 0 ≤ form1733 x)
    : False := by
  unfold form1734 form1330 form719 form620 form615 form524 form515 form510 form464 form463 form429 form246 form179 form132 form115 form62 form41 form1044 form1066 form1207 form1332 form1356 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 3 * h1 + 4 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 5 * h8 + 3 * h9 + 6 * h10 + 7 * h11 + 1 * h12 + 7 * h13 + 1 * h14 + 7 * h15 + 4 * h16 + 3 * h17 + 3 * h18 + 4 * h19 + 1 * h20 + 4 * h21 + 4 * h22
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 936 would falsify these necessary sign disjuncts. -/
theorem conflict936 (x : Fin 35 → ℝ)
    (h0 : 0 < form1732 x)
    (h1 : form1046 x < 0)
    (h2 : form955 x < 0)
    (h3 : form808 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form719 x)
    (h7 : 0 < form717 x)
    (h8 : 0 < form620 x)
    (h9 : 0 < form615 x)
    (h10 : 0 < form524 x)
    (h11 : 0 < form515 x)
    (h12 : 0 < form510 x)
    (h13 : 0 < form246 x)
    (h14 : 0 < form179 x)
    (h15 : 0 < form18 x)
    (h16 : form1028 x ≤ 0)
    (h17 : form1044 x ≤ 0)
    (h18 : 0 ≤ form1092 x)
    (h19 : form1436 x ≤ 0)
    (h20 : 0 ≤ form1504 x)
    (h21 : form1578 x ≤ 0)
    (h22 : form1733 x ≤ 0)
    : False := by
  unfold form1732 form1046 form955 form808 form731 form729 form719 form717 form620 form615 form524 form515 form510 form246 form179 form18 form1028 form1044 form1092 form1436 form1504 form1578 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 2 * h2 + 6 * h3 + 4 * h4 + 2 * h5 + 2 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 6 * h10 + 5 * h11 + 2 * h12 + 6 * h13 + 2 * h14 + 4 * h15 + 1 * h16 + 2 * h17 + 4 * h18 + 2 * h19 + 4 * h20 + 4 * h21 + 6 * h22
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 937 would falsify these necessary sign disjuncts. -/
theorem conflict937 (x : Fin 35 → ℝ)
    (h0 : 0 < form1732 x)
    (h1 : 0 < form1030 x)
    (h2 : form955 x < 0)
    (h3 : 0 < form924 x)
    (h4 : form808 x < 0)
    (h5 : 0 < form731 x)
    (h6 : 0 < form719 x)
    (h7 : 0 < form524 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form429 x)
    (h10 : 0 < form246 x)
    (h11 : 0 < form179 x)
    (h12 : form62 x < 0)
    (h13 : 0 < form41 x)
    (h14 : 0 ≤ form1028 x)
    (h15 : 0 ≤ form1066 x)
    (h16 : 0 ≤ form1076 x)
    (h17 : 0 ≤ form1207 x)
    (h18 : form1231 x ≤ 0)
    (h19 : form1356 x ≤ 0)
    (h20 : 0 ≤ form1504 x)
    (h21 : form1578 x ≤ 0)
    (h22 : form1733 x ≤ 0)
    : False := by
  unfold form1732 form1030 form955 form924 form808 form731 form719 form524 form515 form429 form246 form179 form62 form41 form1028 form1066 form1076 form1207 form1231 form1356 form1504 form1578 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 5 * h0 + 1 * h1 + 13 * h2 + 1 * h3 + 26 * h4 + 13 * h5 + 10 * h6 + 15 * h7 + 9 * h8 + 2 * h9 + 14 * h10 + 1 * h11 + 3 * h12 + 5 * h13 + 1 * h14 + 5 * h15 + 1 * h16 + 5 * h17 + 2 * h18 + 3 * h19 + 7 * h20 + 10 * h21 + 6 * h22
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 938 would falsify these necessary sign disjuncts. -/
theorem conflict938 (x : Fin 35 → ℝ)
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
    (h13 : 0 < form129 x)
    (h14 : form62 x < 0)
    (h15 : 0 < form41 x)
    (h16 : form1036 x ≤ 0)
    (h17 : form1356 x ≤ 0)
    (h18 : 0 ≤ form1378 x)
    (h19 : 0 ≤ form1401 x)
    (h20 : form1578 x ≤ 0)
    (h21 : form1580 x ≤ 0)
    (h22 : 0 ≤ form1732 x)
    : False := by
  unfold form1576 form1575 form1436 form1201 form731 form719 form714 form524 form515 form429 form246 form179 form175 form129 form62 form41 form1036 form1356 form1378 form1401 form1578 form1580 form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 7 * h2 + 7 * h3 + 7 * h4 + 4 * h5 + 1 * h6 + 9 * h7 + 4 * h8 + 2 * h9 + 2 * h10 + 2 * h11 + 1 * h12 + 2 * h13 + 9 * h14 + 4 * h15 + 2 * h16 + 3 * h17 + 2 * h18 + 9 * h19 + 7 * h20 + 4 * h21 + 2 * h22
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 939 would falsify these necessary sign disjuncts. -/
theorem conflict939 (x : Fin 35 → ℝ)
    (h0 : form1509 x < 0)
    (h1 : form1045 x < 0)
    (h2 : form955 x < 0)
    (h3 : form808 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form620 x)
    (h7 : 0 < form615 x)
    (h8 : 0 < form524 x)
    (h9 : 0 < form522 x)
    (h10 : 0 < form519 x)
    (h11 : 0 < form515 x)
    (h12 : 0 < form510 x)
    (h13 : 0 < form504 x)
    (h14 : 0 < form463 x)
    (h15 : 0 < form246 x)
    (h16 : 0 ≤ form1044 x)
    (h17 : 0 ≤ form1068 x)
    (h18 : form1108 x ≤ 0)
    (h19 : 0 ≤ form1216 x)
    (h20 : 0 ≤ form1480 x)
    (h21 : form1578 x ≤ 0)
    (h22 : form1612 x ≤ 0)
    : False := by
  unfold form1509 form1045 form955 form808 form731 form719 form620 form615 form524 form522 form519 form515 form510 form504 form463 form246 form1044 form1068 form1108 form1216 form1480 form1578 form1612 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 6 * h3 + 1 * h4 + 2 * h5 + 2 * h6 + 2 * h7 + 2 * h8 + 4 * h9 + 6 * h10 + 6 * h11 + 3 * h12 + 2 * h13 + 5 * h14 + 5 * h15 + 3 * h16 + 2 * h17 + 3 * h18 + 3 * h19 + 5 * h20 + 2 * h21 + 3 * h22
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 940 would falsify these necessary sign disjuncts. -/
theorem conflict940 (x : Fin 35 → ℝ)
    (h0 : form1436 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form620 x)
    (h6 : 0 < form615 x)
    (h7 : 0 < form524 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form519 x)
    (h10 : 0 < form515 x)
    (h11 : 0 < form510 x)
    (h12 : form464 x < 0)
    (h13 : 0 < form429 x)
    (h14 : 0 < form246 x)
    (h15 : 0 < form179 x)
    (h16 : form62 x < 0)
    (h17 : 0 < form41 x)
    (h18 : 0 ≤ form1066 x)
    (h19 : form1348 x ≤ 0)
    (h20 : form1401 x ≤ 0)
    (h21 : 0 ≤ form1504 x)
    (h22 : form1734 x ≤ 0)
    : False := by
  unfold form1436 form731 form729 form719 form717 form620 form615 form524 form522 form519 form515 form510 form464 form429 form246 form179 form62 form41 form1066 form1348 form1401 form1504 form1734 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 2 * h13 + 2 * h14 + 1 * h15 + 2 * h16 + 2 * h17 + 1 * h18 + 1 * h19 + 1 * h20 + 2 * h21 + 1 * h22
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 941 would falsify these necessary sign disjuncts. -/
theorem conflict941 (x : Fin 35 → ℝ)
    (h0 : form1330 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form624 x)
    (h3 : 0 < form620 x)
    (h4 : 0 < form615 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form510 x)
    (h9 : form464 x < 0)
    (h10 : 0 < form463 x)
    (h11 : 0 < form429 x)
    (h12 : 0 < form246 x)
    (h13 : 0 < form179 x)
    (h14 : form132 x < 0)
    (h15 : form62 x < 0)
    (h16 : 0 < form41 x)
    (h17 : 0 ≤ form1044 x)
    (h18 : 0 ≤ form1207 x)
    (h19 : form1332 x ≤ 0)
    (h20 : form1356 x ≤ 0)
    (h21 : 0 ≤ form1378 x)
    (h22 : 0 ≤ form1733 x)
    : False := by
  unfold form1330 form719 form624 form620 form615 form524 form522 form515 form510 form464 form463 form429 form246 form179 form132 form62 form41 form1044 form1207 form1332 form1356 form1378 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 3 * h0 + 3 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 5 * h9 + 4 * h10 + 6 * h11 + 4 * h12 + 1 * h13 + 7 * h14 + 5 * h15 + 2 * h16 + 3 * h17 + 4 * h18 + 1 * h19 + 4 * h20 + 2 * h21 + 2 * h22
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 942 would falsify these necessary sign disjuncts. -/
theorem conflict942 (x : Fin 35 → ℝ)
    (h0 : form1225 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form620 x)
    (h4 : 0 < form615 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form510 x)
    (h9 : 0 < form246 x)
    (h10 : form62 x < 0)
    (h11 : 0 < form41 x)
    (h12 : 0 ≤ form1044 x)
    (h13 : 0 ≤ form1065 x)
    (h14 : form1340 x ≤ 0)
    (h15 : 0 ≤ form1425 x)
    (h16 : form1486 x ≤ 0)
    (h17 : form1532 x ≤ 0)
    (h18 : form1578 x ≤ 0)
    (h19 : 0 ≤ form1604 x)
    (h20 : 0 ≤ form1685 x)
    (h21 : form1733 x ≤ 0)
    (h22 : 0 ≤ form1796 x)
    : False := by
  unfold form1225 form731 form719 form620 form615 form524 form522 form515 form510 form246 form62 form41 form1044 form1065 form1340 form1425 form1486 form1532 form1578 form1604 form1685 form1733 form1796 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 14 * h0 + 14 * h1 + 5 * h2 + 2 * h3 + 2 * h4 + 8 * h5 + 2 * h6 + 1 * h7 + 2 * h8 + 4 * h9 + 10 * h10 + 1 * h11 + 2 * h12 + 4 * h13 + 4 * h14 + 13 * h15 + 1 * h16 + 2 * h17 + 13 * h18 + 2 * h19 + 3 * h20 + 6 * h21 + 2 * h22
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 943 would falsify these necessary sign disjuncts. -/
theorem conflict943 (x : Fin 35 → ℝ)
    (h0 : 0 < form1066 x)
    (h1 : 0 < form719 x)
    (h2 : 0 < form620 x)
    (h3 : 0 < form615 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form510 x)
    (h8 : 0 < form429 x)
    (h9 : 0 < form246 x)
    (h10 : form62 x < 0)
    (h11 : form1044 x ≤ 0)
    (h12 : form1065 x ≤ 0)
    (h13 : form1100 x ≤ 0)
    (h14 : 0 ≤ form1232 x)
    (h15 : form1340 x ≤ 0)
    (h16 : 0 ≤ form1425 x)
    (h17 : form1486 x ≤ 0)
    (h18 : form1578 x ≤ 0)
    (h19 : form1604 x ≤ 0)
    (h20 : form1685 x ≤ 0)
    (h21 : form1733 x ≤ 0)
    (h22 : 0 ≤ form1796 x)
    : False := by
  unfold form1066 form719 form620 form615 form524 form522 form515 form510 form429 form246 form62 form1044 form1065 form1100 form1232 form1340 form1425 form1486 form1578 form1604 form1685 form1733 form1796 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 19 * h0 + 9 * h1 + 2 * h2 + 2 * h3 + 30 * h4 + 6 * h5 + 3 * h6 + 2 * h7 + 1 * h8 + 10 * h9 + 14 * h10 + 2 * h11 + 11 * h12 + 4 * h13 + 2 * h14 + 3 * h15 + 1 * h16 + 3 * h17 + 3 * h18 + 3 * h19 + 1 * h20 + 9 * h21 + 4 * h22
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 944 would falsify these necessary sign disjuncts. -/
theorem conflict944 (x : Fin 35 → ℝ)
    (h0 : form1045 x < 0)
    (h1 : form955 x < 0)
    (h2 : form808 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form620 x)
    (h6 : 0 < form615 x)
    (h7 : 0 < form524 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form519 x)
    (h10 : 0 < form515 x)
    (h11 : 0 < form510 x)
    (h12 : 0 < form504 x)
    (h13 : 0 < form463 x)
    (h14 : 0 < form246 x)
    (h15 : 0 ≤ form1044 x)
    (h16 : 0 ≤ form1068 x)
    (h17 : form1108 x ≤ 0)
    (h18 : 0 ≤ form1216 x)
    (h19 : 0 ≤ form1480 x)
    (h20 : form1532 x ≤ 0)
    (h21 : form1578 x ≤ 0)
    (h22 : form1612 x ≤ 0)
    : False := by
  unfold form1045 form955 form808 form731 form719 form620 form615 form524 form522 form519 form515 form510 form504 form463 form246 form1044 form1068 form1108 form1216 form1480 form1532 form1578 form1612 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 6 * h2 + 1 * h3 + 2 * h4 + 2 * h5 + 2 * h6 + 3 * h7 + 6 * h8 + 7 * h9 + 7 * h10 + 4 * h11 + 2 * h12 + 6 * h13 + 5 * h14 + 3 * h15 + 2 * h16 + 3 * h17 + 3 * h18 + 5 * h19 + 1 * h20 + 2 * h21 + 3 * h22
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 945 would falsify these necessary sign disjuncts. -/
theorem conflict945 (x : Fin 35 → ℝ)
    (h0 : form1045 x < 0)
    (h1 : form955 x < 0)
    (h2 : form808 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form519 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form510 x)
    (h10 : 0 < form504 x)
    (h11 : 0 < form463 x)
    (h12 : 0 < form429 x)
    (h13 : 0 < form246 x)
    (h14 : 0 ≤ form1044 x)
    (h15 : 0 ≤ form1068 x)
    (h16 : form1108 x ≤ 0)
    (h17 : 0 ≤ form1338 x)
    (h18 : form1340 x ≤ 0)
    (h19 : 0 ≤ form1480 x)
    (h20 : form1551 x ≤ 0)
    (h21 : form1578 x ≤ 0)
    (h22 : form1612 x ≤ 0)
    : False := by
  unfold form1045 form955 form808 form731 form719 form524 form522 form519 form515 form510 form504 form463 form429 form246 form1044 form1068 form1108 form1338 form1340 form1480 form1551 form1578 form1612 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 4 * h1 + 8 * h2 + 4 * h3 + 1 * h4 + 6 * h5 + 13 * h6 + 11 * h7 + 7 * h8 + 1 * h9 + 1 * h10 + 10 * h11 + 1 * h12 + 4 * h13 + 1 * h14 + 2 * h15 + 3 * h16 + 1 * h17 + 1 * h18 + 5 * h19 + 2 * h20 + 3 * h21 + 1 * h22
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 946 would falsify these necessary sign disjuncts. -/
theorem conflict946 (x : Fin 35 → ℝ)
    (h0 : form1045 x < 0)
    (h1 : form955 x < 0)
    (h2 : form808 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form519 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form510 x)
    (h10 : 0 < form504 x)
    (h11 : 0 < form463 x)
    (h12 : 0 < form429 x)
    (h13 : 0 < form246 x)
    (h14 : 0 ≤ form1044 x)
    (h15 : 0 ≤ form1068 x)
    (h16 : form1108 x ≤ 0)
    (h17 : 0 ≤ form1338 x)
    (h18 : form1356 x ≤ 0)
    (h19 : 0 ≤ form1480 x)
    (h20 : form1551 x ≤ 0)
    (h21 : form1578 x ≤ 0)
    (h22 : form1612 x ≤ 0)
    : False := by
  unfold form1045 form955 form808 form731 form719 form524 form522 form519 form515 form510 form504 form463 form429 form246 form1044 form1068 form1108 form1338 form1356 form1480 form1551 form1578 form1612 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 4 * h1 + 8 * h2 + 4 * h3 + 2 * h4 + 6 * h5 + 12 * h6 + 10 * h7 + 7 * h8 + 1 * h9 + 1 * h10 + 9 * h11 + 1 * h12 + 4 * h13 + 1 * h14 + 2 * h15 + 3 * h16 + 1 * h17 + 1 * h18 + 4 * h19 + 1 * h20 + 3 * h21 + 1 * h22
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 947 would falsify these necessary sign disjuncts. -/
theorem conflict947 (x : Fin 35 → ℝ)
    (h0 : form1045 x < 0)
    (h1 : form955 x < 0)
    (h2 : form808 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form519 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form510 x)
    (h10 : 0 < form504 x)
    (h11 : 0 < form463 x)
    (h12 : 0 < form429 x)
    (h13 : 0 < form246 x)
    (h14 : 0 ≤ form1044 x)
    (h15 : 0 ≤ form1068 x)
    (h16 : form1108 x ≤ 0)
    (h17 : form1340 x ≤ 0)
    (h18 : 0 ≤ form1433 x)
    (h19 : 0 ≤ form1480 x)
    (h20 : form1551 x ≤ 0)
    (h21 : form1578 x ≤ 0)
    (h22 : form1612 x ≤ 0)
    : False := by
  unfold form1045 form955 form808 form731 form719 form524 form522 form519 form515 form510 form504 form463 form429 form246 form1044 form1068 form1108 form1340 form1433 form1480 form1551 form1578 form1612 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 4 * h1 + 8 * h2 + 4 * h3 + 1 * h4 + 5 * h5 + 11 * h6 + 9 * h7 + 6 * h8 + 1 * h9 + 1 * h10 + 9 * h11 + 1 * h12 + 4 * h13 + 1 * h14 + 1 * h15 + 2 * h16 + 1 * h17 + 1 * h18 + 5 * h19 + 2 * h20 + 3 * h21 + 1 * h22
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 948 would falsify these necessary sign disjuncts. -/
theorem conflict948 (x : Fin 35 → ℝ)
    (h0 : form1045 x < 0)
    (h1 : form955 x < 0)
    (h2 : form808 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form519 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form510 x)
    (h10 : 0 < form504 x)
    (h11 : 0 < form463 x)
    (h12 : 0 < form429 x)
    (h13 : 0 < form246 x)
    (h14 : 0 ≤ form1044 x)
    (h15 : 0 ≤ form1068 x)
    (h16 : form1108 x ≤ 0)
    (h17 : form1356 x ≤ 0)
    (h18 : 0 ≤ form1433 x)
    (h19 : 0 ≤ form1480 x)
    (h20 : form1551 x ≤ 0)
    (h21 : form1578 x ≤ 0)
    (h22 : form1612 x ≤ 0)
    : False := by
  unfold form1045 form955 form808 form731 form719 form524 form522 form519 form515 form510 form504 form463 form429 form246 form1044 form1068 form1108 form1356 form1433 form1480 form1551 form1578 form1612 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 4 * h1 + 8 * h2 + 4 * h3 + 2 * h4 + 5 * h5 + 10 * h6 + 8 * h7 + 6 * h8 + 1 * h9 + 1 * h10 + 8 * h11 + 1 * h12 + 4 * h13 + 1 * h14 + 1 * h15 + 2 * h16 + 1 * h17 + 1 * h18 + 4 * h19 + 1 * h20 + 3 * h21 + 1 * h22
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 949 would falsify these necessary sign disjuncts. -/
theorem conflict949 (x : Fin 35 → ℝ)
    (h0 : 0 < form970 x)
    (h1 : 0 < form902 x)
    (h2 : form793 x < 0)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form689 x)
    (h7 : 0 < form620 x)
    (h8 : 0 < form615 x)
    (h9 : 0 < form515 x)
    (h10 : 0 < form510 x)
    (h11 : 0 < form246 x)
    (h12 : 0 ≤ form808 x)
    (h13 : 0 ≤ form843 x)
    (h14 : 0 ≤ form1066 x)
    (h15 : form1068 x ≤ 0)
    (h16 : form1108 x ≤ 0)
    (h17 : 0 ≤ form1191 x)
    (h18 : form1356 x ≤ 0)
    (h19 : form1486 x ≤ 0)
    (h20 : 0 ≤ form1504 x)
    (h21 : form1578 x ≤ 0)
    (h22 : form1733 x ≤ 0)
    : False := by
  unfold form970 form902 form793 form729 form719 form717 form689 form620 form615 form515 form510 form246 form808 form843 form1066 form1068 form1108 form1191 form1356 form1486 form1504 form1578 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 8 * h1 + 18 * h2 + 4 * h3 + 6 * h4 + 4 * h5 + 2 * h6 + 4 * h7 + 3 * h8 + 9 * h9 + 11 * h10 + 14 * h11 + 6 * h12 + 4 * h13 + 15 * h14 + 10 * h15 + 1 * h16 + 4 * h17 + 4 * h18 + 12 * h19 + 4 * h20 + 4 * h21 + 10 * h22
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 950 would falsify these necessary sign disjuncts. -/
theorem conflict950 (x : Fin 35 → ℝ)
    (h0 : form1436 x < 0)
    (h1 : form1044 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form620 x)
    (h7 : 0 < form615 x)
    (h8 : 0 < form524 x)
    (h9 : 0 < form522 x)
    (h10 : 0 < form519 x)
    (h11 : 0 < form515 x)
    (h12 : 0 < form510 x)
    (h13 : form464 x < 0)
    (h14 : 0 < form429 x)
    (h15 : 0 < form246 x)
    (h16 : 0 < form179 x)
    (h17 : form62 x < 0)
    (h18 : 0 < form41 x)
    (h19 : 0 ≤ form1066 x)
    (h20 : form1332 x ≤ 0)
    (h21 : form1401 x ≤ 0)
    (h22 : 0 ≤ form1504 x)
    (h23 : form1734 x ≤ 0)
    : False := by
  unfold form1436 form1044 form731 form729 form719 form717 form620 form615 form524 form522 form519 form515 form510 form464 form429 form246 form179 form62 form41 form1066 form1332 form1401 form1504 form1734 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 2 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 4 * h8 + 3 * h9 + 3 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 2 * h14 + 3 * h15 + 1 * h16 + 3 * h17 + 3 * h18 + 2 * h19 + 1 * h20 + 2 * h21 + 3 * h22 + 2 * h23
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 951 would falsify these necessary sign disjuncts. -/
theorem conflict951 (x : Fin 35 → ℝ)
    (h0 : form1201 x < 0)
    (h1 : 0 < form1031 x)
    (h2 : 0 < form1030 x)
    (h3 : 0 < form1029 x)
    (h4 : form955 x < 0)
    (h5 : 0 < form731 x)
    (h6 : 0 < form729 x)
    (h7 : 0 < form719 x)
    (h8 : 0 < form717 x)
    (h9 : 0 < form680 x)
    (h10 : 0 < form524 x)
    (h11 : 0 < form522 x)
    (h12 : 0 < form515 x)
    (h13 : 0 < form510 x)
    (h14 : form62 x < 0)
    (h15 : 0 < form41 x)
    (h16 : form1028 x ≤ 0)
    (h17 : 0 ≤ form1207 x)
    (h18 : form1231 x ≤ 0)
    (h19 : form1340 x ≤ 0)
    (h20 : 0 ≤ form1378 x)
    (h21 : 0 ≤ form1401 x)
    (h22 : form1578 x ≤ 0)
    (h23 : 0 ≤ form1604 x)
    (h24 : form1732 x ≤ 0)
    : False := by
  unfold form1201 form1031 form1030 form1029 form955 form731 form729 form719 form717 form680 form524 form522 form515 form510 form62 form41 form1028 form1207 form1231 form1340 form1378 form1401 form1578 form1604 form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 29 * h0 + 1 * h1 + 1 * h2 + 9 * h3 + 7 * h4 + 40 * h5 + 4 * h6 + 19 * h7 + 4 * h8 + 1 * h9 + 19 * h10 + 11 * h11 + 1 * h12 + 9 * h13 + 25 * h14 + 6 * h15 + 5 * h16 + 10 * h17 + 4 * h18 + 11 * h19 + 4 * h20 + 20 * h21 + 25 * h22 + 1 * h23 + 4 * h24
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 952 would falsify these necessary sign disjuncts. -/
theorem conflict952 (x : Fin 35 → ℝ)
    (h0 : form1045 x < 0)
    (h1 : form955 x < 0)
    (h2 : form883 x < 0)
    (h3 : form808 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form620 x)
    (h7 : 0 < form615 x)
    (h8 : 0 < form524 x)
    (h9 : 0 < form522 x)
    (h10 : 0 < form519 x)
    (h11 : 0 < form515 x)
    (h12 : 0 < form510 x)
    (h13 : 0 < form504 x)
    (h14 : 0 < form463 x)
    (h15 : 0 < form246 x)
    (h16 : 0 ≤ form1044 x)
    (h17 : 0 ≤ form1068 x)
    (h18 : form1108 x ≤ 0)
    (h19 : 0 ≤ form1216 x)
    (h20 : form1356 x ≤ 0)
    (h21 : 0 ≤ form1480 x)
    (h22 : 0 ≤ form1551 x)
    (h23 : form1578 x ≤ 0)
    (h24 : form1612 x ≤ 0)
    : False := by
  unfold form1045 form955 form883 form808 form731 form719 form620 form615 form524 form522 form519 form515 form510 form504 form463 form246 form1044 form1068 form1108 form1216 form1356 form1480 form1551 form1578 form1612 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 4 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 3 * h9 + 4 * h10 + 4 * h11 + 2 * h12 + 1 * h13 + 3 * h14 + 3 * h15 + 2 * h16 + 1 * h17 + 2 * h18 + 2 * h19 + 1 * h20 + 3 * h21 + 1 * h22 + 1 * h23 + 2 * h24
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 953 would falsify these necessary sign disjuncts. -/
theorem conflict953 (x : Fin 35 → ℝ)
    (h0 : form1045 x < 0)
    (h1 : form955 x < 0)
    (h2 : form808 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form620 x)
    (h6 : 0 < form615 x)
    (h7 : 0 < form524 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form519 x)
    (h10 : 0 < form515 x)
    (h11 : 0 < form510 x)
    (h12 : 0 < form504 x)
    (h13 : 0 < form463 x)
    (h14 : 0 < form246 x)
    (h15 : form883 x ≤ 0)
    (h16 : 0 ≤ form1044 x)
    (h17 : 0 ≤ form1068 x)
    (h18 : form1108 x ≤ 0)
    (h19 : 0 ≤ form1216 x)
    (h20 : form1356 x ≤ 0)
    (h21 : 0 ≤ form1480 x)
    (h22 : 0 ≤ form1551 x)
    (h23 : form1578 x ≤ 0)
    (h24 : form1612 x ≤ 0)
    : False := by
  unfold form1045 form955 form808 form731 form719 form620 form615 form524 form522 form519 form515 form510 form504 form463 form246 form883 form1044 form1068 form1108 form1216 form1356 form1480 form1551 form1578 form1612 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 4 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 3 * h8 + 4 * h9 + 4 * h10 + 2 * h11 + 1 * h12 + 3 * h13 + 3 * h14 + 2 * h15 + 2 * h16 + 1 * h17 + 2 * h18 + 2 * h19 + 1 * h20 + 3 * h21 + 1 * h22 + 1 * h23 + 2 * h24
  exact (lt_irrefl _ impossible)

#print axioms conflict953
end E827Upper.Hard34327199744
