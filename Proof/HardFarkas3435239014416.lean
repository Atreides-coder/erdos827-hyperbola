module

public import Proof.HardForms34352390144
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace E827Upper.Hard34352390144
set_option maxHeartbeats 0
set_option maxRecDepth 20000

/-- Falsifying clause 1600 would falsify these necessary sign disjuncts. -/
theorem conflict1600 (x : Fin 35 → ℝ)
    (h0 : 0 < form1031 x)
    (h1 : 0 < form1030 x)
    (h2 : 0 < form1013 x)
    (h3 : form939 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form719 x)
    (h7 : 0 < form717 x)
    (h8 : 0 < form680 x)
    (h9 : 0 < form524 x)
    (h10 : 0 < form522 x)
    (h11 : 0 < form515 x)
    (h12 : 0 < form463 x)
    (h13 : form401 x < 0)
    (h14 : 0 < form238 x)
    (h15 : form112 x < 0)
    (h16 : 0 < form41 x)
    (h17 : form1028 x ≤ 0)
    (h18 : form1084 x ≤ 0)
    (h19 : 0 ≤ form1124 x)
    (h20 : form1167 x ≤ 0)
    (h21 : form1212 x ≤ 0)
    (h22 : 0 ≤ form1313 x)
    (h23 : 0 ≤ form1584 x)
    : False := by
  unfold form1031 form1030 form1013 form939 form731 form729 form719 form717 form680 form524 form522 form515 form463 form401 form238 form112 form41 form1028 form1084 form1124 form1167 form1212 form1313 form1584 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 8 * h2 + 2 * h3 + 3 * h4 + 3 * h5 + 1 * h6 + 3 * h7 + 1 * h8 + 6 * h9 + 9 * h10 + 3 * h11 + 3 * h12 + 3 * h13 + 3 * h14 + 1 * h15 + 3 * h16 + 3 * h17 + 3 * h18 + 4 * h19 + 4 * h20 + 2 * h21 + 3 * h22 + 2 * h23
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1601 would falsify these necessary sign disjuncts. -/
theorem conflict1601 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form689 x)
    (h5 : 0 < form687 x)
    (h6 : 0 < form684 x)
    (h7 : 0 < form680 x)
    (h8 : 0 < form620 x)
    (h9 : 0 < form524 x)
    (h10 : 0 < form522 x)
    (h11 : 0 < form519 x)
    (h12 : 0 < form515 x)
    (h13 : 0 < form463 x)
    (h14 : form401 x < 0)
    (h15 : 0 < form375 x)
    (h16 : 0 < form238 x)
    (h17 : 0 < form175 x)
    (h18 : 0 < form129 x)
    (h19 : form62 x < 0)
    (h20 : form60 x < 0)
    (h21 : 0 < form41 x)
    (h22 : 0 < form39 x)
    (h23 : form1132 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form689 form687 form684 form680 form620 form524 form522 form519 form515 form463 form401 form375 form238 form175 form129 form62 form60 form41 form39 form1132 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 1 * h18 + 3 * h19 + 2 * h20 + 2 * h21 + 1 * h22 + 1 * h23
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1602 would falsify these necessary sign disjuncts. -/
theorem conflict1602 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form689 x)
    (h5 : 0 < form687 x)
    (h6 : 0 < form684 x)
    (h7 : 0 < form680 x)
    (h8 : 0 < form620 x)
    (h9 : 0 < form524 x)
    (h10 : 0 < form522 x)
    (h11 : 0 < form519 x)
    (h12 : 0 < form515 x)
    (h13 : 0 < form463 x)
    (h14 : form401 x < 0)
    (h15 : 0 < form375 x)
    (h16 : 0 < form238 x)
    (h17 : 0 < form175 x)
    (h18 : 0 < form129 x)
    (h19 : form62 x < 0)
    (h20 : form60 x < 0)
    (h21 : 0 < form41 x)
    (h22 : 0 < form39 x)
    (h23 : form1156 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form689 form687 form684 form680 form620 form524 form522 form519 form515 form463 form401 form375 form238 form175 form129 form62 form60 form41 form39 form1156 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 3 * h9 + 3 * h10 + 1 * h11 + 1 * h12 + 2 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 1 * h18 + 3 * h19 + 2 * h20 + 2 * h21 + 1 * h22 + 1 * h23
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1603 would falsify these necessary sign disjuncts. -/
theorem conflict1603 (x : Fin 35 → ℝ)
    (h0 : form1630 x < 0)
    (h1 : 0 < form1101 x)
    (h2 : form1086 x < 0)
    (h3 : form1061 x < 0)
    (h4 : form1020 x < 0)
    (h5 : 0 < form731 x)
    (h6 : 0 < form729 x)
    (h7 : 0 < form719 x)
    (h8 : 0 < form717 x)
    (h9 : 0 < form522 x)
    (h10 : 0 < form515 x)
    (h11 : 0 < form504 x)
    (h12 : 0 < form463 x)
    (h13 : 0 < form238 x)
    (h14 : 0 < form129 x)
    (h15 : form60 x < 0)
    (h16 : 0 < form41 x)
    (h17 : 0 < form39 x)
    (h18 : form890 x ≤ 0)
    (h19 : form1060 x ≤ 0)
    (h20 : form1084 x ≤ 0)
    (h21 : form1100 x ≤ 0)
    (h22 : 0 ≤ form1289 x)
    (h23 : 0 ≤ form1497 x)
    (h24 : 0 ≤ form1764 x)
    : False := by
  unfold form1630 form1101 form1086 form1061 form1020 form731 form729 form719 form717 form522 form515 form504 form463 form238 form129 form60 form41 form39 form890 form1060 form1084 form1100 form1289 form1497 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 15 * h1 + 1 * h2 + 2 * h3 + 10 * h4 + 7 * h5 + 7 * h6 + 8 * h7 + 7 * h8 + 19 * h9 + 5 * h10 + 2 * h11 + 20 * h12 + 2 * h13 + 7 * h14 + 8 * h15 + 23 * h16 + 5 * h17 + 18 * h18 + 6 * h19 + 10 * h20 + 5 * h21 + 1 * h22 + 1 * h23 + 10 * h24
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1604 would falsify these necessary sign disjuncts. -/
theorem conflict1604 (x : Fin 35 → ℝ)
    (h0 : form1630 x < 0)
    (h1 : 0 < form1101 x)
    (h2 : form1086 x < 0)
    (h3 : form1061 x < 0)
    (h4 : form1020 x < 0)
    (h5 : 0 < form731 x)
    (h6 : 0 < form729 x)
    (h7 : 0 < form719 x)
    (h8 : 0 < form717 x)
    (h9 : 0 < form522 x)
    (h10 : 0 < form515 x)
    (h11 : 0 < form504 x)
    (h12 : 0 < form463 x)
    (h13 : 0 < form238 x)
    (h14 : 0 < form129 x)
    (h15 : form60 x < 0)
    (h16 : 0 < form41 x)
    (h17 : 0 < form39 x)
    (h18 : form890 x ≤ 0)
    (h19 : form1060 x ≤ 0)
    (h20 : form1084 x ≤ 0)
    (h21 : form1100 x ≤ 0)
    (h22 : 0 ≤ form1376 x)
    (h23 : 0 ≤ form1497 x)
    (h24 : 0 ≤ form1764 x)
    : False := by
  unfold form1630 form1101 form1086 form1061 form1020 form731 form729 form719 form717 form522 form515 form504 form463 form238 form129 form60 form41 form39 form890 form1060 form1084 form1100 form1376 form1497 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 15 * h1 + 1 * h2 + 2 * h3 + 10 * h4 + 7 * h5 + 7 * h6 + 8 * h7 + 7 * h8 + 19 * h9 + 5 * h10 + 2 * h11 + 20 * h12 + 2 * h13 + 7 * h14 + 8 * h15 + 23 * h16 + 4 * h17 + 18 * h18 + 6 * h19 + 10 * h20 + 5 * h21 + 1 * h22 + 1 * h23 + 10 * h24
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1605 would falsify these necessary sign disjuncts. -/
theorem conflict1605 (x : Fin 35 → ℝ)
    (h0 : form1344 x < 0)
    (h1 : 0 < form1071 x)
    (h2 : 0 < form1070 x)
    (h3 : form1061 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form719 x)
    (h7 : 0 < form717 x)
    (h8 : 0 < form689 x)
    (h9 : 0 < form680 x)
    (h10 : 0 < form524 x)
    (h11 : 0 < form522 x)
    (h12 : 0 < form519 x)
    (h13 : 0 < form515 x)
    (h14 : form112 x < 0)
    (h15 : form62 x < 0)
    (h16 : 0 < form41 x)
    (h17 : 0 < form0 x)
    (h18 : form1060 x ≤ 0)
    (h19 : form1068 x ≤ 0)
    (h20 : form1212 x ≤ 0)
    (h21 : 0 ≤ form1313 x)
    (h22 : 0 ≤ form1376 x)
    (h23 : 0 ≤ form1384 x)
    (h24 : form1644 x ≤ 0)
    : False := by
  unfold form1344 form1071 form1070 form1061 form731 form729 form719 form717 form689 form680 form524 form522 form519 form515 form112 form62 form41 form0 form1060 form1068 form1212 form1313 form1376 form1384 form1644 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 16 * h0 + 2 * h1 + 2 * h2 + 6 * h3 + 12 * h4 + 12 * h5 + 57 * h6 + 12 * h7 + 57 * h8 + 2 * h9 + 49 * h10 + 23 * h11 + 22 * h12 + 20 * h13 + 10 * h14 + 61 * h15 + 12 * h16 + 6 * h17 + 12 * h18 + 12 * h19 + 18 * h20 + 4 * h21 + 8 * h22 + 21 * h23 + 10 * h24
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1606 would falsify these necessary sign disjuncts. -/
theorem conflict1606 (x : Fin 35 → ℝ)
    (h0 : 0 < form1185 x)
    (h1 : form1100 x < 0)
    (h2 : 0 < form1070 x)
    (h3 : form1065 x < 0)
    (h4 : form1063 x < 0)
    (h5 : 0 < form1013 x)
    (h6 : 0 < form731 x)
    (h7 : 0 < form729 x)
    (h8 : 0 < form719 x)
    (h9 : 0 < form717 x)
    (h10 : 0 < form524 x)
    (h11 : 0 < form522 x)
    (h12 : 0 < form510 x)
    (h13 : 0 < form463 x)
    (h14 : form401 x < 0)
    (h15 : 0 < form375 x)
    (h16 : form62 x < 0)
    (h17 : form60 x < 0)
    (h18 : 0 < form41 x)
    (h19 : 0 ≤ form892 x)
    (h20 : 0 ≤ form1044 x)
    (h21 : 0 ≤ form1066 x)
    (h22 : form1167 x ≤ 0)
    (h23 : form1212 x ≤ 0)
    (h24 : 0 ≤ form1313 x)
    : False := by
  unfold form1185 form1100 form1070 form1065 form1063 form1013 form731 form729 form719 form717 form524 form522 form510 form463 form401 form375 form62 form60 form41 form892 form1044 form1066 form1167 form1212 form1313 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 6 * h1 + 1 * h2 + 5 * h3 + 1 * h4 + 8 * h5 + 4 * h6 + 5 * h7 + 5 * h8 + 5 * h9 + 19 * h10 + 15 * h11 + 1 * h12 + 10 * h13 + 5 * h14 + 4 * h15 + 13 * h16 + 1 * h17 + 3 * h18 + 1 * h19 + 4 * h20 + 5 * h21 + 5 * h22 + 8 * h23 + 4 * h24
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1607 would falsify these necessary sign disjuncts. -/
theorem conflict1607 (x : Fin 35 → ℝ)
    (h0 : form1100 x < 0)
    (h1 : 0 < form1070 x)
    (h2 : form1065 x < 0)
    (h3 : form1063 x < 0)
    (h4 : 0 < form1013 x)
    (h5 : 0 < form731 x)
    (h6 : 0 < form729 x)
    (h7 : 0 < form719 x)
    (h8 : 0 < form717 x)
    (h9 : 0 < form524 x)
    (h10 : 0 < form522 x)
    (h11 : 0 < form510 x)
    (h12 : 0 < form463 x)
    (h13 : form401 x < 0)
    (h14 : 0 < form375 x)
    (h15 : form62 x < 0)
    (h16 : form60 x < 0)
    (h17 : 0 < form41 x)
    (h18 : 0 ≤ form892 x)
    (h19 : 0 ≤ form1044 x)
    (h20 : 0 ≤ form1066 x)
    (h21 : form1167 x ≤ 0)
    (h22 : form1212 x ≤ 0)
    (h23 : 0 ≤ form1289 x)
    (h24 : 0 ≤ form1313 x)
    : False := by
  unfold form1100 form1070 form1065 form1063 form1013 form731 form729 form719 form717 form524 form522 form510 form463 form401 form375 form62 form60 form41 form892 form1044 form1066 form1167 form1212 form1289 form1313 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 6 * h0 + 1 * h1 + 7 * h2 + 1 * h3 + 8 * h4 + 5 * h5 + 5 * h6 + 7 * h7 + 5 * h8 + 22 * h9 + 15 * h10 + 1 * h11 + 10 * h12 + 5 * h13 + 4 * h14 + 15 * h15 + 1 * h16 + 4 * h17 + 1 * h18 + 4 * h19 + 7 * h20 + 5 * h21 + 8 * h22 + 1 * h23 + 4 * h24
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1608 would falsify these necessary sign disjuncts. -/
theorem conflict1608 (x : Fin 35 → ℝ)
    (h0 : form1100 x < 0)
    (h1 : 0 < form1070 x)
    (h2 : form1065 x < 0)
    (h3 : form1063 x < 0)
    (h4 : 0 < form1013 x)
    (h5 : 0 < form731 x)
    (h6 : 0 < form729 x)
    (h7 : 0 < form719 x)
    (h8 : 0 < form717 x)
    (h9 : 0 < form524 x)
    (h10 : 0 < form522 x)
    (h11 : 0 < form510 x)
    (h12 : 0 < form463 x)
    (h13 : form401 x < 0)
    (h14 : 0 < form375 x)
    (h15 : form62 x < 0)
    (h16 : form60 x < 0)
    (h17 : 0 < form41 x)
    (h18 : 0 ≤ form892 x)
    (h19 : 0 ≤ form1044 x)
    (h20 : 0 ≤ form1066 x)
    (h21 : form1167 x ≤ 0)
    (h22 : form1212 x ≤ 0)
    (h23 : 0 ≤ form1313 x)
    (h24 : 0 ≤ form1376 x)
    : False := by
  unfold form1100 form1070 form1065 form1063 form1013 form731 form729 form719 form717 form524 form522 form510 form463 form401 form375 form62 form60 form41 form892 form1044 form1066 form1167 form1212 form1313 form1376 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 6 * h0 + 1 * h1 + 7 * h2 + 1 * h3 + 6 * h4 + 5 * h5 + 5 * h6 + 7 * h7 + 5 * h8 + 22 * h9 + 14 * h10 + 1 * h11 + 10 * h12 + 5 * h13 + 4 * h14 + 15 * h15 + 1 * h16 + 4 * h17 + 1 * h18 + 4 * h19 + 7 * h20 + 5 * h21 + 8 * h22 + 4 * h23 + 1 * h24
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1609 would falsify these necessary sign disjuncts. -/
theorem conflict1609 (x : Fin 35 → ℝ)
    (h0 : form1086 x < 0)
    (h1 : 0 < form1065 x)
    (h2 : form1061 x < 0)
    (h3 : form1020 x < 0)
    (h4 : 0 < form1013 x)
    (h5 : form892 x < 0)
    (h6 : 0 < form731 x)
    (h7 : 0 < form729 x)
    (h8 : 0 < form717 x)
    (h9 : 0 < form522 x)
    (h10 : 0 < form519 x)
    (h11 : 0 < form515 x)
    (h12 : 0 < form504 x)
    (h13 : 0 < form463 x)
    (h14 : form401 x < 0)
    (h15 : 0 < form238 x)
    (h16 : form60 x < 0)
    (h17 : 0 < form41 x)
    (h18 : form1060 x ≤ 0)
    (h19 : form1084 x ≤ 0)
    (h20 : 0 ≤ form1124 x)
    (h21 : form1212 x ≤ 0)
    (h22 : 0 ≤ form1289 x)
    (h23 : 0 ≤ form1313 x)
    (h24 : 0 ≤ form1497 x)
    : False := by
  unfold form1086 form1065 form1061 form1020 form1013 form892 form731 form729 form717 form522 form519 form515 form504 form463 form401 form238 form60 form41 form1060 form1084 form1124 form1212 form1289 form1313 form1497 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 3 * h1 + 2 * h2 + 12 * h3 + 16 * h4 + 3 * h5 + 2 * h6 + 2 * h7 + 2 * h8 + 12 * h9 + 2 * h10 + 2 * h11 + 2 * h12 + 4 * h13 + 4 * h14 + 2 * h15 + 3 * h16 + 6 * h17 + 1 * h18 + 2 * h19 + 2 * h20 + 2 * h21 + 1 * h22 + 2 * h23 + 1 * h24
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1610 would falsify these necessary sign disjuncts. -/
theorem conflict1610 (x : Fin 35 → ℝ)
    (h0 : 0 < form1070 x)
    (h1 : form1064 x < 0)
    (h2 : form939 x < 0)
    (h3 : 0 < form866 x)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form689 x)
    (h8 : 0 < form680 x)
    (h9 : 0 < form524 x)
    (h10 : 0 < form522 x)
    (h11 : 0 < form519 x)
    (h12 : 0 < form515 x)
    (h13 : form401 x < 0)
    (h14 : 0 < form238 x)
    (h15 : form112 x < 0)
    (h16 : form62 x < 0)
    (h17 : 0 < form41 x)
    (h18 : form1060 x ≤ 0)
    (h19 : form1068 x ≤ 0)
    (h20 : 0 ≤ form1186 x)
    (h21 : 0 ≤ form1313 x)
    (h22 : 0 ≤ form1468 x)
    (h23 : 0 ≤ form1584 x)
    (h24 : form1644 x ≤ 0)
    : False := by
  unfold form1070 form1064 form939 form866 form731 form729 form717 form689 form680 form524 form522 form519 form515 form401 form238 form112 form62 form41 form1060 form1068 form1186 form1313 form1468 form1584 form1644 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 12 * h2 + 4 * h3 + 3 * h4 + 3 * h5 + 3 * h6 + 11 * h7 + 1 * h8 + 3 * h9 + 13 * h10 + 13 * h11 + 23 * h12 + 11 * h13 + 11 * h14 + 21 * h15 + 1 * h16 + 5 * h17 + 10 * h18 + 3 * h19 + 2 * h20 + 1 * h21 + 14 * h22 + 5 * h23 + 5 * h24
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1611 would falsify these necessary sign disjuncts. -/
theorem conflict1611 (x : Fin 35 → ℝ)
    (h0 : 0 < form1070 x)
    (h1 : form1064 x < 0)
    (h2 : form939 x < 0)
    (h3 : 0 < form866 x)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form689 x)
    (h8 : 0 < form680 x)
    (h9 : 0 < form524 x)
    (h10 : 0 < form522 x)
    (h11 : 0 < form519 x)
    (h12 : 0 < form515 x)
    (h13 : form401 x < 0)
    (h14 : 0 < form238 x)
    (h15 : form112 x < 0)
    (h16 : form62 x < 0)
    (h17 : 0 < form41 x)
    (h18 : form1060 x ≤ 0)
    (h19 : form1068 x ≤ 0)
    (h20 : 0 ≤ form1289 x)
    (h21 : 0 ≤ form1313 x)
    (h22 : 0 ≤ form1468 x)
    (h23 : 0 ≤ form1584 x)
    (h24 : form1644 x ≤ 0)
    : False := by
  unfold form1070 form1064 form939 form866 form731 form729 form717 form689 form680 form524 form522 form519 form515 form401 form238 form112 form62 form41 form1060 form1068 form1289 form1313 form1468 form1584 form1644 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 12 * h2 + 4 * h3 + 3 * h4 + 3 * h5 + 3 * h6 + 11 * h7 + 1 * h8 + 3 * h9 + 13 * h10 + 13 * h11 + 23 * h12 + 11 * h13 + 11 * h14 + 21 * h15 + 1 * h16 + 3 * h17 + 10 * h18 + 3 * h19 + 2 * h20 + 1 * h21 + 14 * h22 + 5 * h23 + 5 * h24
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1612 would falsify these necessary sign disjuncts. -/
theorem conflict1612 (x : Fin 35 → ℝ)
    (h0 : 0 < form1644 x)
    (h1 : form1024 x < 0)
    (h2 : 0 < form1005 x)
    (h3 : form944 x < 0)
    (h4 : form866 x < 0)
    (h5 : 0 < form822 x)
    (h6 : 0 < form731 x)
    (h7 : 0 < form729 x)
    (h8 : 0 < form717 x)
    (h9 : 0 < form620 x)
    (h10 : 0 < form615 x)
    (h11 : 0 < form522 x)
    (h12 : 0 < form463 x)
    (h13 : 0 < form375 x)
    (h14 : 0 < form238 x)
    (h15 : 0 < form129 x)
    (h16 : 0 < form41 x)
    (h17 : 0 < form39 x)
    (h18 : form890 x ≤ 0)
    (h19 : form1167 x ≤ 0)
    (h20 : form1183 x ≤ 0)
    (h21 : form1228 x ≤ 0)
    (h22 : 0 ≤ form1497 x)
    (h23 : 0 ≤ form1630 x)
    (h24 : form1658 x ≤ 0)
    (h25 : 0 ≤ form1764 x)
    : False := by
  unfold form1644 form1024 form1005 form944 form866 form822 form731 form729 form717 form620 form615 form522 form463 form375 form238 form129 form41 form39 form890 form1167 form1183 form1228 form1497 form1630 form1658 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 18 * h1 + 1 * h2 + 6 * h3 + 8 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 7 * h8 + 1 * h9 + 1 * h10 + 9 * h11 + 9 * h12 + 9 * h13 + 7 * h14 + 1 * h15 + 20 * h16 + 6 * h17 + 1 * h18 + 8 * h19 + 1 * h20 + 4 * h21 + 1 * h22 + 3 * h23 + 1 * h24 + 8 * h25
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1613 would falsify these necessary sign disjuncts. -/
theorem conflict1613 (x : Fin 35 → ℝ)
    (h0 : 0 < form1288 x)
    (h1 : 0 < form1031 x)
    (h2 : 0 < form1030 x)
    (h3 : 0 < form1029 x)
    (h4 : form1024 x < 0)
    (h5 : 0 < form731 x)
    (h6 : 0 < form729 x)
    (h7 : 0 < form719 x)
    (h8 : 0 < form689 x)
    (h9 : 0 < form687 x)
    (h10 : 0 < form680 x)
    (h11 : 0 < form522 x)
    (h12 : 0 < form515 x)
    (h13 : form401 x < 0)
    (h14 : 0 < form238 x)
    (h15 : form112 x < 0)
    (h16 : 0 < form106 x)
    (h17 : form93 x < 0)
    (h18 : 0 < form41 x)
    (h19 : form890 x ≤ 0)
    (h20 : form1028 x ≤ 0)
    (h21 : form1084 x ≤ 0)
    (h22 : 0 ≤ form1124 x)
    (h23 : form1442 x ≤ 0)
    (h24 : form1497 x ≤ 0)
    (h25 : 0 ≤ form1752 x)
    : False := by
  unfold form1288 form1031 form1030 form1029 form1024 form731 form729 form719 form689 form687 form680 form522 form515 form401 form238 form112 form106 form93 form41 form890 form1028 form1084 form1124 form1442 form1497 form1752 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 6 * h4 + 4 * h5 + 4 * h6 + 9 * h7 + 14 * h8 + 4 * h9 + 1 * h10 + 2 * h11 + 13 * h12 + 2 * h13 + 13 * h14 + 3 * h15 + 3 * h16 + 8 * h17 + 4 * h18 + 1 * h19 + 7 * h20 + 6 * h21 + 6 * h22 + 2 * h23 + 2 * h24 + 1 * h25
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1614 would falsify these necessary sign disjuncts. -/
theorem conflict1614 (x : Fin 35 → ℝ)
    (h0 : 0 < form1038 x)
    (h1 : form1037 x < 0)
    (h2 : form1020 x < 0)
    (h3 : form1006 x < 0)
    (h4 : form939 x < 0)
    (h5 : 0 < form731 x)
    (h6 : 0 < form729 x)
    (h7 : 0 < form719 x)
    (h8 : 0 < form717 x)
    (h9 : 0 < form680 x)
    (h10 : 0 < form522 x)
    (h11 : 0 < form504 x)
    (h12 : 0 < form463 x)
    (h13 : 0 < form375 x)
    (h14 : 0 < form238 x)
    (h15 : 0 < form129 x)
    (h16 : form112 x < 0)
    (h17 : 0 < form41 x)
    (h18 : 0 < form39 x)
    (h19 : form890 x ≤ 0)
    (h20 : 0 ≤ form1036 x)
    (h21 : form1167 x ≤ 0)
    (h22 : 0 ≤ form1630 x)
    (h23 : form1658 x ≤ 0)
    (h24 : 0 ≤ form1752 x)
    (h25 : 0 ≤ form1764 x)
    : False := by
  unfold form1038 form1037 form1020 form1006 form939 form731 form729 form719 form717 form680 form522 form504 form463 form375 form238 form129 form112 form41 form39 form890 form1036 form1167 form1630 form1658 form1752 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 5 * h1 + 8 * h2 + 1 * h3 + 4 * h4 + 8 * h5 + 8 * h6 + 3 * h7 + 8 * h8 + 1 * h9 + 6 * h10 + 5 * h11 + 9 * h12 + 7 * h13 + 3 * h14 + 7 * h15 + 7 * h16 + 14 * h17 + 6 * h18 + 5 * h19 + 3 * h20 + 9 * h21 + 1 * h22 + 1 * h23 + 4 * h24 + 4 * h25
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1615 would falsify these necessary sign disjuncts. -/
theorem conflict1615 (x : Fin 35 → ℝ)
    (h0 : 0 < form1038 x)
    (h1 : form1037 x < 0)
    (h2 : form1020 x < 0)
    (h3 : form939 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form719 x)
    (h7 : 0 < form717 x)
    (h8 : 0 < form680 x)
    (h9 : 0 < form522 x)
    (h10 : 0 < form504 x)
    (h11 : 0 < form463 x)
    (h12 : 0 < form375 x)
    (h13 : 0 < form238 x)
    (h14 : 0 < form129 x)
    (h15 : form112 x < 0)
    (h16 : 0 < form41 x)
    (h17 : 0 < form39 x)
    (h18 : 0 ≤ form881 x)
    (h19 : form890 x ≤ 0)
    (h20 : 0 ≤ form1036 x)
    (h21 : form1167 x ≤ 0)
    (h22 : 0 ≤ form1630 x)
    (h23 : form1658 x ≤ 0)
    (h24 : 0 ≤ form1752 x)
    (h25 : 0 ≤ form1764 x)
    : False := by
  unfold form1038 form1037 form1020 form939 form731 form729 form719 form717 form680 form522 form504 form463 form375 form238 form129 form112 form41 form39 form881 form890 form1036 form1167 form1630 form1658 form1752 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 5 * h1 + 10 * h2 + 4 * h3 + 8 * h4 + 8 * h5 + 2 * h6 + 8 * h7 + 1 * h8 + 6 * h9 + 5 * h10 + 9 * h11 + 7 * h12 + 4 * h13 + 6 * h14 + 7 * h15 + 15 * h16 + 7 * h17 + 1 * h18 + 5 * h19 + 4 * h20 + 10 * h21 + 1 * h22 + 2 * h23 + 4 * h24 + 5 * h25
  exact (lt_irrefl _ impossible)

#print axioms conflict1615
end E827Upper.Hard34352390144
