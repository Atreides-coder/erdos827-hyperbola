module

public import Proof.HardForms34352390144
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace E827Upper.Hard34352390144
set_option maxHeartbeats 0
set_option maxRecDepth 20000

/-- Falsifying clause 1000 would falsify these necessary sign disjuncts. -/
theorem conflict1000 (x : Fin 35 → ℝ)
    (h0 : 0 < form1066 x)
    (h1 : form1060 x < 0)
    (h2 : form1024 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form522 x)
    (h8 : form62 x < 0)
    (h9 : form60 x < 0)
    (h10 : 0 < form39 x)
    (h11 : 0 ≤ form1065 x)
    (h12 : form1226 x ≤ 0)
    (h13 : 0 ≤ form1313 x)
    (h14 : form1636 x ≤ 0)
    (h15 : 0 ≤ form1732 x)
    : False := by
  unfold form1066 form1060 form1024 form731 form729 form719 form717 form522 form62 form60 form39 form1065 form1226 form1313 form1636 form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 2 * h3 + 2 * h4 + 1 * h5 + 2 * h6 + 3 * h7 + 1 * h8 + 3 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1001 would falsify these necessary sign disjuncts. -/
theorem conflict1001 (x : Fin 35 → ℝ)
    (h0 : 0 < form1066 x)
    (h1 : form1060 x < 0)
    (h2 : form1020 x < 0)
    (h3 : 0 < form1013 x)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form719 x)
    (h7 : 0 < form717 x)
    (h8 : 0 < form522 x)
    (h9 : form401 x < 0)
    (h10 : form62 x < 0)
    (h11 : form60 x < 0)
    (h12 : 0 < form41 x)
    (h13 : form1028 x ≤ 0)
    (h14 : 0 ≤ form1313 x)
    (h15 : form1636 x ≤ 0)
    : False := by
  unfold form1066 form1060 form1020 form1013 form731 form729 form719 form717 form522 form401 form62 form60 form41 form1028 form1313 form1636 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 4 * h2 + 8 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 4 * h8 + 1 * h9 + 2 * h10 + 2 * h11 + 3 * h12 + 1 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1002 would falsify these necessary sign disjuncts. -/
theorem conflict1002 (x : Fin 35 → ℝ)
    (h0 : 0 < form1065 x)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form689 x)
    (h7 : 0 < form524 x)
    (h8 : 0 < form522 x)
    (h9 : form401 x < 0)
    (h10 : form62 x < 0)
    (h11 : form60 x < 0)
    (h12 : form1060 x ≤ 0)
    (h13 : form1100 x ≤ 0)
    (h14 : 0 ≤ form1313 x)
    (h15 : form1636 x ≤ 0)
    : False := by
  unfold form1065 form1013 form731 form729 form719 form717 form689 form524 form522 form401 form62 form60 form1060 form1100 form1313 form1636 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 3 * h8 + 1 * h9 + 2 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1003 would falsify these necessary sign disjuncts. -/
theorem conflict1003 (x : Fin 35 → ℝ)
    (h0 : 0 < form1065 x)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : form401 x < 0)
    (h8 : form62 x < 0)
    (h9 : form60 x < 0)
    (h10 : 0 < form41 x)
    (h11 : form1060 x ≤ 0)
    (h12 : form1068 x ≤ 0)
    (h13 : form1159 x ≤ 0)
    (h14 : 0 ≤ form1313 x)
    (h15 : 0 ≤ form1584 x)
    : False := by
  unfold form1065 form1013 form731 form729 form717 form524 form522 form401 form62 form60 form41 form1060 form1068 form1159 form1313 form1584 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 3 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1004 would falsify these necessary sign disjuncts. -/
theorem conflict1004 (x : Fin 35 → ℝ)
    (h0 : form1062 x < 0)
    (h1 : form1024 x < 0)
    (h2 : 0 < form522 x)
    (h3 : 0 < form515 x)
    (h4 : 0 < form463 x)
    (h5 : form401 x < 0)
    (h6 : form62 x < 0)
    (h7 : form60 x < 0)
    (h8 : 0 < form41 x)
    (h9 : 0 < form39 x)
    (h10 : form890 x ≤ 0)
    (h11 : 0 ≤ form1065 x)
    (h12 : form1212 x ≤ 0)
    (h13 : 0 ≤ form1313 x)
    (h14 : 0 ≤ form1452 x)
    (h15 : 0 ≤ form1497 x)
    : False := by
  unfold form1062 form1024 form522 form515 form463 form401 form62 form60 form41 form39 form890 form1065 form1212 form1313 form1452 form1497 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1005 would falsify these necessary sign disjuncts. -/
theorem conflict1005 (x : Fin 35 → ℝ)
    (h0 : form1061 x < 0)
    (h1 : 0 < form734 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form515 x)
    (h5 : 0 < form504 x)
    (h6 : 0 < form463 x)
    (h7 : 0 < form238 x)
    (h8 : form112 x < 0)
    (h9 : 0 < form41 x)
    (h10 : form890 x ≤ 0)
    (h11 : 0 ≤ form913 x)
    (h12 : 0 ≤ form1060 x)
    (h13 : 0 ≤ form1497 x)
    (h14 : form1630 x ≤ 0)
    (h15 : 0 ≤ form1764 x)
    : False := by
  unfold form1061 form734 form731 form719 form515 form504 form463 form238 form112 form41 form890 form913 form1060 form1497 form1630 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 2 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1006 would falsify these necessary sign disjuncts. -/
theorem conflict1006 (x : Fin 35 → ℝ)
    (h0 : form1061 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form620 x)
    (h6 : 0 < form615 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form504 x)
    (h9 : 0 < form375 x)
    (h10 : 0 < form129 x)
    (h11 : 0 < form41 x)
    (h12 : form890 x ≤ 0)
    (h13 : 0 ≤ form1474 x)
    (h14 : form1644 x ≤ 0)
    (h15 : 0 ≤ form1752 x)
    : False := by
  unfold form1061 form731 form729 form719 form717 form620 form615 form522 form504 form375 form129 form41 form890 form1474 form1644 form1752 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 1 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1007 would falsify these necessary sign disjuncts. -/
theorem conflict1007 (x : Fin 35 → ℝ)
    (h0 : form1060 x < 0)
    (h1 : form1037 x < 0)
    (h2 : form1020 x < 0)
    (h3 : 0 < form1013 x)
    (h4 : form892 x < 0)
    (h5 : 0 < form731 x)
    (h6 : 0 < form729 x)
    (h7 : 0 < form717 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form504 x)
    (h10 : 0 < form129 x)
    (h11 : form60 x < 0)
    (h12 : 0 < form41 x)
    (h13 : 0 ≤ form1065 x)
    (h14 : 0 ≤ form1100 x)
    (h15 : 0 ≤ form1194 x)
    : False := by
  unfold form1060 form1037 form1020 form1013 form892 form731 form729 form717 form522 form504 form129 form60 form41 form1065 form1100 form1194 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 2 * h2 + 4 * h3 + 1 * h4 + 2 * h5 + 2 * h6 + 2 * h7 + 5 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 2 * h12 + 2 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1008 would falsify these necessary sign disjuncts. -/
theorem conflict1008 (x : Fin 35 → ℝ)
    (h0 : form1060 x < 0)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : form807 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form463 x)
    (h9 : form62 x < 0)
    (h10 : form60 x < 0)
    (h11 : 0 ≤ form1065 x)
    (h12 : form1226 x ≤ 0)
    (h13 : 0 ≤ form1313 x)
    (h14 : form1460 x ≤ 0)
    (h15 : 0 ≤ form1497 x)
    : False := by
  unfold form1060 form1020 form1013 form807 form731 form729 form717 form522 form463 form62 form60 form1065 form1226 form1313 form1460 form1497 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 10 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 2 * h6 + 10 * h7 + 1 * h8 + 1 * h9 + 6 * h10 + 2 * h11 + 2 * h12 + 3 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1009 would falsify these necessary sign disjuncts. -/
theorem conflict1009 (x : Fin 35 → ℝ)
    (h0 : form1046 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form689 x)
    (h6 : 0 < form463 x)
    (h7 : 0 < form238 x)
    (h8 : 0 < form129 x)
    (h9 : form112 x < 0)
    (h10 : form890 x ≤ 0)
    (h11 : 0 ≤ form1044 x)
    (h12 : form1100 x ≤ 0)
    (h13 : form1191 x ≤ 0)
    (h14 : form1644 x ≤ 0)
    (h15 : 0 ≤ form1766 x)
    : False := by
  unfold form1046 form731 form729 form719 form717 form689 form463 form238 form129 form112 form890 form1044 form1100 form1191 form1644 form1766 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 2 * h3 + 2 * h4 + 3 * h5 + 1 * h6 + 2 * h7 + 2 * h8 + 2 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 2 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1010 would falsify these necessary sign disjuncts. -/
theorem conflict1010 (x : Fin 35 → ℝ)
    (h0 : form1044 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form519 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form463 x)
    (h7 : form401 x < 0)
    (h8 : 0 < form375 x)
    (h9 : 0 < form238 x)
    (h10 : 0 < form41 x)
    (h11 : form1084 x ≤ 0)
    (h12 : 0 ≤ form1124 x)
    (h13 : form1287 x ≤ 0)
    (h14 : 0 ≤ form1313 x)
    (h15 : 0 ≤ form1442 x)
    : False := by
  unfold form1044 form1013 form524 form522 form519 form515 form463 form401 form375 form238 form41 form1084 form1124 form1287 form1313 form1442 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 4 * h1 + 3 * h2 + 6 * h3 + 2 * h4 + 3 * h5 + 2 * h6 + 2 * h7 + 1 * h8 + 2 * h9 + 2 * h10 + 1 * h11 + 2 * h12 + 1 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1011 would falsify these necessary sign disjuncts. -/
theorem conflict1011 (x : Fin 35 → ℝ)
    (h0 : form1044 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form519 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form463 x)
    (h7 : form401 x < 0)
    (h8 : 0 < form238 x)
    (h9 : 0 < form41 x)
    (h10 : form1084 x ≤ 0)
    (h11 : 0 ≤ form1124 x)
    (h12 : form1287 x ≤ 0)
    (h13 : 0 ≤ form1313 x)
    (h14 : 0 ≤ form1442 x)
    (h15 : 0 ≤ form1550 x)
    : False := by
  unfold form1044 form1013 form524 form522 form519 form515 form463 form401 form238 form41 form1084 form1124 form1287 form1313 form1442 form1550 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 4 * h1 + 4 * h2 + 6 * h3 + 2 * h4 + 4 * h5 + 2 * h6 + 2 * h7 + 2 * h8 + 2 * h9 + 2 * h10 + 3 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1012 would falsify these necessary sign disjuncts. -/
theorem conflict1012 (x : Fin 35 → ℝ)
    (h0 : 0 < form1029 x)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : form892 x < 0)
    (h4 : 0 < form719 x)
    (h5 : 0 < form689 x)
    (h6 : 0 < form522 x)
    (h7 : form401 x < 0)
    (h8 : form112 x < 0)
    (h9 : 0 < form41 x)
    (h10 : form1084 x ≤ 0)
    (h11 : form1212 x ≤ 0)
    (h12 : 0 ≤ form1234 x)
    (h13 : 0 ≤ form1313 x)
    (h14 : form1444 x ≤ 0)
    (h15 : 0 ≤ form1497 x)
    : False := by
  unfold form1029 form1020 form1013 form892 form719 form689 form522 form401 form112 form41 form1084 form1212 form1234 form1313 form1444 form1497 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 6 * h1 + 8 * h2 + 1 * h3 + 2 * h4 + 2 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 3 * h9 + 1 * h10 + 1 * h11 + 3 * h12 + 1 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1013 would falsify these necessary sign disjuncts. -/
theorem conflict1013 (x : Fin 35 → ℝ)
    (h0 : 0 < form1029 x)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : form892 x < 0)
    (h4 : 0 < form719 x)
    (h5 : 0 < form689 x)
    (h6 : 0 < form522 x)
    (h7 : form401 x < 0)
    (h8 : form112 x < 0)
    (h9 : 0 < form41 x)
    (h10 : form1084 x ≤ 0)
    (h11 : form1212 x ≤ 0)
    (h12 : 0 ≤ form1234 x)
    (h13 : 0 ≤ form1313 x)
    (h14 : form1460 x ≤ 0)
    (h15 : 0 ≤ form1497 x)
    : False := by
  unfold form1029 form1020 form1013 form892 form719 form689 form522 form401 form112 form41 form1084 form1212 form1234 form1313 form1460 form1497 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 6 * h1 + 6 * h2 + 1 * h3 + 2 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 3 * h9 + 1 * h10 + 1 * h11 + 3 * h12 + 1 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1014 would falsify these necessary sign disjuncts. -/
theorem conflict1014 (x : Fin 35 → ℝ)
    (h0 : 0 < form1029 x)
    (h1 : 0 < form1013 x)
    (h2 : form939 x < 0)
    (h3 : form807 x < 0)
    (h4 : 0 < form689 x)
    (h5 : 0 < form687 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form510 x)
    (h10 : form60 x < 0)
    (h11 : 0 < form41 x)
    (h12 : form1028 x ≤ 0)
    (h13 : 0 ≤ form1194 x)
    (h14 : form1380 x ≤ 0)
    (h15 : 0 ≤ form1442 x)
    : False := by
  unfold form1029 form1013 form939 form807 form689 form687 form524 form522 form515 form510 form60 form41 form1028 form1194 form1380 form1442 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 3 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1015 would falsify these necessary sign disjuncts. -/
theorem conflict1015 (x : Fin 35 → ℝ)
    (h0 : 0 < form1029 x)
    (h1 : 0 < form1013 x)
    (h2 : form892 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form687 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form515 x)
    (h9 : form60 x < 0)
    (h10 : form1028 x ≤ 0)
    (h11 : 0 ≤ form1194 x)
    (h12 : 0 ≤ form1228 x)
    (h13 : form1292 x ≤ 0)
    (h14 : 0 ≤ form1313 x)
    (h15 : form1630 x ≤ 0)
    : False := by
  unfold form1029 form1013 form892 form731 form729 form717 form687 form522 form515 form60 form1028 form1194 form1228 form1292 form1313 form1630 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 2 * h6 + 3 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 2 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1016 would falsify these necessary sign disjuncts. -/
theorem conflict1016 (x : Fin 35 → ℝ)
    (h0 : 0 < form1029 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form687 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form510 x)
    (h10 : 0 < form463 x)
    (h11 : form1028 x ≤ 0)
    (h12 : form1065 x ≤ 0)
    (h13 : form1212 x ≤ 0)
    (h14 : 0 ≤ form1297 x)
    (h15 : 0 ≤ form1765 x)
    : False := by
  unfold form1029 form731 form729 form719 form717 form687 form524 form522 form515 form510 form463 form1028 form1065 form1212 form1297 form1765 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1017 would falsify these necessary sign disjuncts. -/
theorem conflict1017 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : form939 x < 0)
    (h3 : form807 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form689 x)
    (h8 : 0 < form687 x)
    (h9 : 0 < form522 x)
    (h10 : 0 < form463 x)
    (h11 : form62 x < 0)
    (h12 : form60 x < 0)
    (h13 : form1226 x ≤ 0)
    (h14 : 0 ≤ form1313 x)
    (h15 : 0 ≤ form1418 x)
    : False := by
  unfold form1020 form1013 form939 form807 form731 form729 form717 form689 form687 form522 form463 form62 form60 form1226 form1313 form1418 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 8 * h1 + 2 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 6 * h9 + 1 * h10 + 1 * h11 + 4 * h12 + 2 * h13 + 2 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1018 would falsify these necessary sign disjuncts. -/
theorem conflict1018 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form689 x)
    (h7 : 0 < form687 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form515 x)
    (h10 : 0 < form238 x)
    (h11 : form60 x < 0)
    (h12 : 0 < form41 x)
    (h13 : form1204 x ≤ 0)
    (h14 : 0 ≤ form1313 x)
    (h15 : form1740 x ≤ 0)
    : False := by
  unfold form1020 form1013 form731 form729 form719 form717 form689 form687 form522 form515 form238 form60 form41 form1204 form1313 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 6 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 3 * h8 + 2 * h9 + 2 * h10 + 2 * h11 + 2 * h12 + 1 * h13 + 1 * h14 + 2 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1019 would falsify these necessary sign disjuncts. -/
theorem conflict1019 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form689 x)
    (h7 : 0 < form687 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form515 x)
    (h10 : 0 < form238 x)
    (h11 : form60 x < 0)
    (h12 : 0 < form41 x)
    (h13 : form1220 x ≤ 0)
    (h14 : 0 ≤ form1313 x)
    (h15 : form1740 x ≤ 0)
    : False := by
  unfold form1020 form1013 form731 form729 form719 form717 form689 form687 form522 form515 form238 form60 form41 form1220 form1313 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 4 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 2 * h9 + 2 * h10 + 2 * h11 + 2 * h12 + 1 * h13 + 1 * h14 + 2 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1020 would falsify these necessary sign disjuncts. -/
theorem conflict1020 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form689 x)
    (h6 : 0 < form687 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form463 x)
    (h9 : form1044 x ≤ 0)
    (h10 : 0 ≤ form1092 x)
    (h11 : form1212 x ≤ 0)
    (h12 : form1226 x ≤ 0)
    (h13 : 0 ≤ form1313 x)
    (h14 : 0 ≤ form1740 x)
    (h15 : 0 ≤ form1756 x)
    : False := by
  unfold form1020 form1013 form731 form729 form717 form689 form687 form522 form463 form1044 form1092 form1212 form1226 form1313 form1740 form1756 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 4 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 3 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1021 would falsify these necessary sign disjuncts. -/
theorem conflict1021 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form687 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form519 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form463 x)
    (h10 : form60 x < 0)
    (h11 : form1060 x ≤ 0)
    (h12 : form1212 x ≤ 0)
    (h13 : form1226 x ≤ 0)
    (h14 : 0 ≤ form1313 x)
    (h15 : 0 ≤ form1452 x)
    : False := by
  unfold form1020 form1013 form731 form729 form717 form687 form522 form519 form515 form463 form60 form1060 form1212 form1226 form1313 form1452 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 4 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 4 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1022 would falsify these necessary sign disjuncts. -/
theorem conflict1022 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form687 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form515 x)
    (h8 : form401 x < 0)
    (h9 : 0 < form238 x)
    (h10 : form60 x < 0)
    (h11 : 0 < form41 x)
    (h12 : form1100 x ≤ 0)
    (h13 : 0 ≤ form1313 x)
    (h14 : form1692 x ≤ 0)
    (h15 : form1740 x ≤ 0)
    : False := by
  unfold form1020 form1013 form731 form729 form717 form687 form522 form515 form401 form238 form60 form41 form1100 form1313 form1692 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 4 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1023 would falsify these necessary sign disjuncts. -/
theorem conflict1023 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form689 x)
    (h6 : 0 < form687 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form238 x)
    (h9 : form112 x < 0)
    (h10 : form60 x < 0)
    (h11 : 0 < form41 x)
    (h12 : 0 < form39 x)
    (h13 : form890 x ≤ 0)
    (h14 : 0 ≤ form916 x)
    (h15 : 0 ≤ form1764 x)
    : False := by
  unfold form1020 form731 form729 form719 form717 form689 form687 form515 form238 form112 form60 form41 form39 form890 form916 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1024 would falsify these necessary sign disjuncts. -/
theorem conflict1024 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form689 x)
    (h6 : 0 < form687 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form238 x)
    (h9 : form112 x < 0)
    (h10 : 0 < form41 x)
    (h11 : 0 < form39 x)
    (h12 : form890 x ≤ 0)
    (h13 : 0 ≤ form916 x)
    (h14 : form1644 x ≤ 0)
    (h15 : 0 ≤ form1764 x)
    : False := by
  unfold form1020 form731 form729 form719 form717 form689 form687 form515 form238 form112 form41 form39 form890 form916 form1644 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 2 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1025 would falsify these necessary sign disjuncts. -/
theorem conflict1025 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form463 x)
    (h8 : form401 x < 0)
    (h9 : 0 < form19 x)
    (h10 : form1060 x ≤ 0)
    (h11 : form1068 x ≤ 0)
    (h12 : 0 ≤ form1124 x)
    (h13 : form1212 x ≤ 0)
    (h14 : form1292 x ≤ 0)
    (h15 : 0 ≤ form1313 x)
    : False := by
  unfold form1020 form731 form729 form719 form717 form522 form515 form463 form401 form19 form1060 form1068 form1124 form1212 form1292 form1313 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 3 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1026 would falsify these necessary sign disjuncts. -/
theorem conflict1026 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form689 x)
    (h5 : 0 < form687 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form463 x)
    (h8 : 0 < form39 x)
    (h9 : form1044 x ≤ 0)
    (h10 : 0 ≤ form1092 x)
    (h11 : form1226 x ≤ 0)
    (h12 : 0 ≤ form1313 x)
    (h13 : form1637 x ≤ 0)
    (h14 : 0 ≤ form1740 x)
    (h15 : 0 ≤ form1756 x)
    : False := by
  unfold form1020 form731 form729 form717 form689 form687 form522 form463 form39 form1044 form1092 form1226 form1313 form1637 form1740 form1756 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1027 would falsify these necessary sign disjuncts. -/
theorem conflict1027 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form620 x)
    (h2 : 0 < form615 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form515 x)
    (h5 : 0 < form463 x)
    (h6 : 0 < form375 x)
    (h7 : 0 < form238 x)
    (h8 : 0 < form129 x)
    (h9 : 0 < form41 x)
    (h10 : 0 < form39 x)
    (h11 : form890 x ≤ 0)
    (h12 : form1076 x ≤ 0)
    (h13 : form1159 x ≤ 0)
    (h14 : 0 ≤ form1497 x)
    (h15 : 0 ≤ form1764 x)
    : False := by
  unfold form1020 form620 form615 form522 form515 form463 form375 form238 form129 form41 form39 form890 form1076 form1159 form1497 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 2 * h6 + 2 * h7 + 1 * h8 + 4 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 2 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1028 would falsify these necessary sign disjuncts. -/
theorem conflict1028 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form620 x)
    (h2 : 0 < form615 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form515 x)
    (h5 : 0 < form463 x)
    (h6 : 0 < form375 x)
    (h7 : 0 < form238 x)
    (h8 : 0 < form129 x)
    (h9 : 0 < form41 x)
    (h10 : 0 < form39 x)
    (h11 : form890 x ≤ 0)
    (h12 : form1108 x ≤ 0)
    (h13 : form1159 x ≤ 0)
    (h14 : 0 ≤ form1497 x)
    (h15 : 0 ≤ form1764 x)
    : False := by
  unfold form1020 form620 form615 form522 form515 form463 form375 form238 form129 form41 form39 form890 form1108 form1159 form1497 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 2 * h6 + 2 * h7 + 1 * h8 + 3 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 2 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1029 would falsify these necessary sign disjuncts. -/
theorem conflict1029 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : form939 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form687 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : form401 x < 0)
    (h9 : form62 x < 0)
    (h10 : form60 x < 0)
    (h11 : 0 < form41 x)
    (h12 : form1028 x ≤ 0)
    (h13 : 0 ≤ form1313 x)
    (h14 : 0 ≤ form1584 x)
    (h15 : form1636 x ≤ 0)
    : False := by
  unfold form1013 form939 form731 form729 form717 form687 form524 form522 form401 form62 form60 form41 form1028 form1313 form1584 form1636 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 3 * h7 + 2 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1030 would falsify these necessary sign disjuncts. -/
theorem conflict1030 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : form939 x < 0)
    (h2 : 0 < form689 x)
    (h3 : 0 < form687 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form515 x)
    (h7 : form401 x < 0)
    (h8 : 0 < form238 x)
    (h9 : form62 x < 0)
    (h10 : form1100 x ≤ 0)
    (h11 : form1212 x ≤ 0)
    (h12 : 0 ≤ form1313 x)
    (h13 : 0 ≤ form1442 x)
    (h14 : 0 ≤ form1468 x)
    (h15 : form1502 x ≤ 0)
    : False := by
  unfold form1013 form939 form689 form687 form524 form522 form515 form401 form238 form62 form1100 form1212 form1313 form1442 form1468 form1502 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1031 would falsify these necessary sign disjuncts. -/
theorem conflict1031 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : form939 x < 0)
    (h2 : 0 < form689 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form515 x)
    (h6 : form401 x < 0)
    (h7 : form62 x < 0)
    (h8 : 0 < form41 x)
    (h9 : 0 < form36 x)
    (h10 : 0 < form33 x)
    (h11 : form1183 x ≤ 0)
    (h12 : 0 ≤ form1313 x)
    (h13 : 0 ≤ form1442 x)
    (h14 : 0 ≤ form1584 x)
    (h15 : form1644 x ≤ 0)
    : False := by
  unfold form1013 form939 form689 form524 form522 form515 form401 form62 form41 form36 form33 form1183 form1313 form1442 form1584 form1644 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 8 * h0 + 2 * h1 + 2 * h2 + 4 * h3 + 6 * h4 + 1 * h5 + 4 * h6 + 4 * h7 + 4 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 2 * h12 + 2 * h13 + 2 * h14 + 2 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1032 would falsify these necessary sign disjuncts. -/
theorem conflict1032 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : form939 x < 0)
    (h2 : 0 < form522 x)
    (h3 : form401 x < 0)
    (h4 : 0 < form375 x)
    (h5 : 0 < form238 x)
    (h6 : form112 x < 0)
    (h7 : 0 < form41 x)
    (h8 : form1028 x ≤ 0)
    (h9 : 0 ≤ form1124 x)
    (h10 : form1154 x ≤ 0)
    (h11 : 0 ≤ form1212 x)
    (h12 : form1234 x ≤ 0)
    (h13 : form1271 x ≤ 0)
    (h14 : 0 ≤ form1313 x)
    (h15 : 0 ≤ form1442 x)
    : False := by
  unfold form1013 form939 form522 form401 form375 form238 form112 form41 form1028 form1124 form1154 form1212 form1234 form1271 form1313 form1442 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 4 * h1 + 3 * h2 + 2 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 2 * h13 + 1 * h14 + 2 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1033 would falsify these necessary sign disjuncts. -/
theorem conflict1033 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : form939 x < 0)
    (h2 : 0 < form522 x)
    (h3 : form401 x < 0)
    (h4 : 0 < form375 x)
    (h5 : 0 < form238 x)
    (h6 : form112 x < 0)
    (h7 : 0 < form41 x)
    (h8 : form1028 x ≤ 0)
    (h9 : 0 ≤ form1124 x)
    (h10 : form1167 x ≤ 0)
    (h11 : 0 ≤ form1212 x)
    (h12 : form1271 x ≤ 0)
    (h13 : 0 ≤ form1313 x)
    (h14 : 0 ≤ form1442 x)
    (h15 : 0 ≤ form1752 x)
    : False := by
  unfold form1013 form939 form522 form401 form375 form238 form112 form41 form1028 form1124 form1167 form1212 form1271 form1313 form1442 form1752 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 4 * h1 + 2 * h2 + 2 * h3 + 2 * h4 + 1 * h5 + 2 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1034 would falsify these necessary sign disjuncts. -/
theorem conflict1034 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : form807 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form689 x)
    (h6 : 0 < form687 x)
    (h7 : 0 < form524 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form515 x)
    (h10 : 0 < form238 x)
    (h11 : form62 x < 0)
    (h12 : 0 < form41 x)
    (h13 : 0 ≤ form1584 x)
    (h14 : form1644 x ≤ 0)
    (h15 : form1713 x ≤ 0)
    : False := by
  unfold form1013 form807 form731 form729 form717 form689 form687 form524 form522 form515 form238 form62 form41 form1584 form1644 form1713 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 3 * h5 + 1 * h6 + 1 * h7 + 4 * h8 + 3 * h9 + 3 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 3 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1035 would falsify these necessary sign disjuncts. -/
theorem conflict1035 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form689 x)
    (h6 : 0 < form687 x)
    (h7 : 0 < form524 x)
    (h8 : 0 < form522 x)
    (h9 : form401 x < 0)
    (h10 : form62 x < 0)
    (h11 : form60 x < 0)
    (h12 : 0 < form41 x)
    (h13 : form1028 x ≤ 0)
    (h14 : 0 ≤ form1313 x)
    (h15 : form1636 x ≤ 0)
    : False := by
  unfold form1013 form731 form729 form719 form717 form689 form687 form524 form522 form401 form62 form60 form41 form1028 form1313 form1636 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 3 * h8 + 1 * h9 + 2 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1036 would falsify these necessary sign disjuncts. -/
theorem conflict1036 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form463 x)
    (h8 : form401 x < 0)
    (h9 : 0 < form41 x)
    (h10 : form1060 x ≤ 0)
    (h11 : form1068 x ≤ 0)
    (h12 : 0 ≤ form1116 x)
    (h13 : form1212 x ≤ 0)
    (h14 : 0 ≤ form1313 x)
    (h15 : 0 ≤ form1765 x)
    : False := by
  unfold form1013 form731 form729 form719 form717 form524 form522 form463 form401 form41 form1060 form1068 form1116 form1212 form1313 form1765 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 4 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 2 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1037 would falsify these necessary sign disjuncts. -/
theorem conflict1037 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : 0 < form689 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form515 x)
    (h5 : 0 < form463 x)
    (h6 : form401 x < 0)
    (h7 : 0 < form238 x)
    (h8 : 0 < form41 x)
    (h9 : form1028 x ≤ 0)
    (h10 : form1084 x ≤ 0)
    (h11 : 0 ≤ form1124 x)
    (h12 : form1263 x ≤ 0)
    (h13 : 0 ≤ form1313 x)
    (h14 : 0 ≤ form1418 x)
    (h15 : form1644 x ≤ 0)
    : False := by
  unfold form1013 form689 form524 form522 form515 form463 form401 form238 form41 form1028 form1084 form1124 form1263 form1313 form1418 form1644 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 1 * h1 + 1 * h2 + 3 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1038 would falsify these necessary sign disjuncts. -/
theorem conflict1038 (x : Fin 35 → ℝ)
    (h0 : form944 x < 0)
    (h1 : 0 < form881 x)
    (h2 : form866 x < 0)
    (h3 : 0 < form717 x)
    (h4 : 0 < form680 x)
    (h5 : 0 < form620 x)
    (h6 : 0 < form463 x)
    (h7 : form61 x < 0)
    (h8 : 0 < form41 x)
    (h9 : 0 < form39 x)
    (h10 : 0 < form20 x)
    (h11 : 0 < form18 x)
    (h12 : form1167 x ≤ 0)
    (h13 : 0 ≤ form1497 x)
    (h14 : form1713 x ≤ 0)
    (h15 : 0 ≤ form1764 x)
    : False := by
  unfold form944 form881 form866 form717 form680 form620 form463 form61 form41 form39 form20 form18 form1167 form1497 form1713 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1039 would falsify these necessary sign disjuncts. -/
theorem conflict1039 (x : Fin 35 → ℝ)
    (h0 : form939 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form689 x)
    (h6 : 0 < form687 x)
    (h7 : 0 < form524 x)
    (h8 : 0 < form522 x)
    (h9 : form401 x < 0)
    (h10 : form112 x < 0)
    (h11 : form62 x < 0)
    (h12 : form60 x < 0)
    (h13 : 0 < form41 x)
    (h14 : 0 < form39 x)
    (h15 : 0 ≤ form1666 x)
    : False := by
  unfold form939 form731 form729 form719 form717 form689 form687 form524 form522 form401 form112 form62 form60 form41 form39 form1666 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 3 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 1 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1040 would falsify these necessary sign disjuncts. -/
theorem conflict1040 (x : Fin 35 → ℝ)
    (h0 : form939 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form689 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form519 x)
    (h6 : 0 < form515 x)
    (h7 : form401 x < 0)
    (h8 : 0 < form238 x)
    (h9 : form112 x < 0)
    (h10 : 0 < form41 x)
    (h11 : form1060 x ≤ 0)
    (h12 : form1084 x ≤ 0)
    (h13 : 0 ≤ form1124 x)
    (h14 : 0 ≤ form1442 x)
    (h15 : 0 ≤ form1733 x)
    : False := by
  unfold form939 form719 form689 form524 form522 form519 form515 form401 form238 form112 form41 form1060 form1084 form1124 form1442 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 2 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 2 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1041 would falsify these necessary sign disjuncts. -/
theorem conflict1041 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form689 x)
    (h5 : 0 < form687 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form519 x)
    (h9 : 0 < form515 x)
    (h10 : 0 < form463 x)
    (h11 : 0 < form238 x)
    (h12 : form112 x < 0)
    (h13 : form62 x < 0)
    (h14 : form60 x < 0)
    (h15 : form1121 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form689 form687 form524 form522 form519 form515 form463 form238 form112 form62 form60 form1121 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1042 would falsify these necessary sign disjuncts. -/
theorem conflict1042 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form689 x)
    (h5 : 0 < form687 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form519 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form463 x)
    (h10 : 0 < form238 x)
    (h11 : 0 < form129 x)
    (h12 : form112 x < 0)
    (h13 : form60 x < 0)
    (h14 : 0 < form41 x)
    (h15 : form1572 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form689 form687 form522 form519 form515 form463 form238 form129 form112 form60 form41 form1572 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1043 would falsify these necessary sign disjuncts. -/
theorem conflict1043 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form689 x)
    (h5 : 0 < form687 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form519 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form463 x)
    (h10 : 0 < form129 x)
    (h11 : form112 x < 0)
    (h12 : form60 x < 0)
    (h13 : 0 < form41 x)
    (h14 : 0 < form39 x)
    (h15 : form1268 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form689 form687 form522 form519 form515 form463 form129 form112 form60 form41 form39 form1268 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1044 would falsify these necessary sign disjuncts. -/
theorem conflict1044 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form293 x)
    (h8 : form279 x < 0)
    (h9 : 0 < form169 x)
    (h10 : form112 x < 0)
    (h11 : form80 x < 0)
    (h12 : form78 x < 0)
    (h13 : 0 < form41 x)
    (h14 : form1068 x ≤ 0)
    (h15 : 0 ≤ form1376 x)
    : False := by
  unfold form731 form729 form719 form717 form524 form522 form515 form293 form279 form169 form112 form80 form78 form41 form1068 form1376 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1045 would falsify these necessary sign disjuncts. -/
theorem conflict1045 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form689 x)
    (h2 : 0 < form687 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form519 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form463 x)
    (h8 : 0 < form375 x)
    (h9 : 0 < form238 x)
    (h10 : form112 x < 0)
    (h11 : form62 x < 0)
    (h12 : form60 x < 0)
    (h13 : 0 < form41 x)
    (h14 : 0 < form39 x)
    (h15 : form1112 x ≤ 0)
    : False := by
  unfold form719 form689 form687 form524 form522 form519 form515 form463 form375 form238 form112 form62 form60 form41 form39 form1112 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 2 * h12 + 1 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1046 would falsify these necessary sign disjuncts. -/
theorem conflict1046 (x : Fin 35 → ℝ)
    (h0 : form1765 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form689 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form463 x)
    (h7 : form401 x < 0)
    (h8 : 0 < form238 x)
    (h9 : form112 x < 0)
    (h10 : 0 ≤ form1068 x)
    (h11 : form1108 x ≤ 0)
    (h12 : 0 ≤ form1313 x)
    (h13 : form1444 x ≤ 0)
    (h14 : 0 ≤ form1497 x)
    (h15 : form1644 x ≤ 0)
    (h16 : 0 ≤ form1764 x)
    : False := by
  unfold form1765 form1013 form689 form524 form522 form515 form463 form401 form238 form112 form1068 form1108 form1313 form1444 form1497 form1644 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 4 * h1 + 1 * h2 + 4 * h3 + 5 * h4 + 3 * h5 + 2 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 3 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1047 would falsify these necessary sign disjuncts. -/
theorem conflict1047 (x : Fin 35 → ℝ)
    (h0 : form1765 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form689 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form463 x)
    (h7 : form401 x < 0)
    (h8 : 0 < form238 x)
    (h9 : form112 x < 0)
    (h10 : 0 ≤ form1068 x)
    (h11 : form1108 x ≤ 0)
    (h12 : 0 ≤ form1313 x)
    (h13 : form1460 x ≤ 0)
    (h14 : 0 ≤ form1497 x)
    (h15 : form1644 x ≤ 0)
    (h16 : 0 ≤ form1764 x)
    : False := by
  unfold form1765 form1013 form689 form524 form522 form515 form463 form401 form238 form112 form1068 form1108 form1313 form1460 form1497 form1644 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 4 * h3 + 4 * h4 + 3 * h5 + 2 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 3 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1048 would falsify these necessary sign disjuncts. -/
theorem conflict1048 (x : Fin 35 → ℝ)
    (h0 : 0 < form1764 x)
    (h1 : 0 < form1440 x)
    (h2 : form1020 x < 0)
    (h3 : 0 < form1013 x)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form719 x)
    (h7 : 0 < form717 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form129 x)
    (h10 : form112 x < 0)
    (h11 : 0 < form41 x)
    (h12 : form1028 x ≤ 0)
    (h13 : form1065 x ≤ 0)
    (h14 : form1159 x ≤ 0)
    (h15 : 0 ≤ form1194 x)
    (h16 : form1765 x ≤ 0)
    : False := by
  unfold form1764 form1440 form1020 form1013 form731 form729 form719 form717 form515 form129 form112 form41 form1028 form1065 form1159 form1194 form1765 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 4 * h2 + 4 * h3 + 2 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 3 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1049 would falsify these necessary sign disjuncts. -/
theorem conflict1049 (x : Fin 35 → ℝ)
    (h0 : 0 < form1758 x)
    (h1 : form1046 x < 0)
    (h2 : form929 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form689 x)
    (h8 : 0 < form463 x)
    (h9 : 0 < form238 x)
    (h10 : 0 < form129 x)
    (h11 : form112 x < 0)
    (h12 : form890 x ≤ 0)
    (h13 : 0 ≤ form1044 x)
    (h14 : form1100 x ≤ 0)
    (h15 : form1191 x ≤ 0)
    (h16 : form1644 x ≤ 0)
    : False := by
  unfold form1758 form1046 form929 form731 form729 form719 form717 form689 form463 form238 form129 form112 form890 form1044 form1100 form1191 form1644 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 2 * h6 + 3 * h7 + 1 * h8 + 2 * h9 + 2 * h10 + 2 * h11 + 1 * h12 + 2 * h13 + 1 * h14 + 2 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1050 would falsify these necessary sign disjuncts. -/
theorem conflict1050 (x : Fin 35 → ℝ)
    (h0 : form1753 x < 0)
    (h1 : 0 < form1101 x)
    (h2 : form1020 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form238 x)
    (h8 : 0 < form41 x)
    (h9 : 0 < form39 x)
    (h10 : form890 x ≤ 0)
    (h11 : form1092 x ≤ 0)
    (h12 : 0 ≤ form1194 x)
    (h13 : 0 ≤ form1497 x)
    (h14 : form1630 x ≤ 0)
    (h15 : form1644 x ≤ 0)
    (h16 : 0 ≤ form1764 x)
    : False := by
  unfold form1753 form1101 form1020 form731 form729 form717 form515 form238 form41 form39 form890 form1092 form1194 form1497 form1630 form1644 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 2 * h7 + 3 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 2 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1051 would falsify these necessary sign disjuncts. -/
theorem conflict1051 (x : Fin 35 → ℝ)
    (h0 : form1753 x < 0)
    (h1 : form1024 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form689 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form463 x)
    (h7 : 0 < form238 x)
    (h8 : 0 < form129 x)
    (h9 : form112 x < 0)
    (h10 : form60 x < 0)
    (h11 : 0 < form41 x)
    (h12 : 0 ≤ form1052 x)
    (h13 : form1076 x ≤ 0)
    (h14 : 0 ≤ form1497 x)
    (h15 : form1630 x ≤ 0)
    (h16 : 0 ≤ form1764 x)
    : False := by
  unfold form1753 form1024 form731 form719 form689 form515 form463 form238 form129 form112 form60 form41 form1052 form1076 form1497 form1630 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 4 * h5 + 1 * h6 + 4 * h7 + 1 * h8 + 3 * h9 + 1 * h10 + 3 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 3 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1052 would falsify these necessary sign disjuncts. -/
theorem conflict1052 (x : Fin 35 → ℝ)
    (h0 : form1752 x < 0)
    (h1 : form1020 x < 0)
    (h2 : 0 < form719 x)
    (h3 : 0 < form689 x)
    (h4 : 0 < form620 x)
    (h5 : 0 < form615 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form463 x)
    (h8 : form401 x < 0)
    (h9 : 0 < form375 x)
    (h10 : 0 < form238 x)
    (h11 : form112 x < 0)
    (h12 : 0 < form41 x)
    (h13 : 0 < form39 x)
    (h14 : form890 x ≤ 0)
    (h15 : 0 ≤ form1607 x)
    (h16 : 0 ≤ form1764 x)
    : False := by
  unfold form1752 form1020 form719 form689 form620 form615 form515 form463 form401 form375 form238 form112 form41 form39 form890 form1607 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 3 * h10 + 2 * h11 + 3 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 2 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1053 would falsify these necessary sign disjuncts. -/
theorem conflict1053 (x : Fin 35 → ℝ)
    (h0 : form1740 x < 0)
    (h1 : form1644 x < 0)
    (h2 : form1109 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form689 x)
    (h8 : 0 < form687 x)
    (h9 : 0 < form522 x)
    (h10 : 0 < form515 x)
    (h11 : 0 < form504 x)
    (h12 : 0 < form463 x)
    (h13 : 0 < form238 x)
    (h14 : 0 < form129 x)
    (h15 : form890 x ≤ 0)
    (h16 : 0 ≤ form1068 x)
    : False := by
  unfold form1740 form1644 form1109 form731 form729 form719 form717 form689 form687 form522 form515 form504 form463 form238 form129 form890 form1068 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 2 * h13 + 1 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1054 would falsify these necessary sign disjuncts. -/
theorem conflict1054 (x : Fin 35 → ℝ)
    (h0 : form1740 x < 0)
    (h1 : form1060 x < 0)
    (h2 : form1020 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form129 x)
    (h10 : form112 x < 0)
    (h11 : form60 x < 0)
    (h12 : 0 < form41 x)
    (h13 : 0 < form39 x)
    (h14 : 0 ≤ form1044 x)
    (h15 : form1100 x ≤ 0)
    (h16 : 0 ≤ form1297 x)
    : False := by
  unfold form1740 form1060 form1020 form731 form729 form719 form717 form522 form515 form129 form112 form60 form41 form39 form1044 form1100 form1297 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 2 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 3 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1055 would falsify these necessary sign disjuncts. -/
theorem conflict1055 (x : Fin 35 → ℝ)
    (h0 : form1740 x < 0)
    (h1 : form1060 x < 0)
    (h2 : form1020 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form129 x)
    (h10 : form112 x < 0)
    (h11 : form60 x < 0)
    (h12 : 0 < form41 x)
    (h13 : 0 < form39 x)
    (h14 : 0 ≤ form1044 x)
    (h15 : form1100 x ≤ 0)
    (h16 : 0 ≤ form1733 x)
    : False := by
  unfold form1740 form1060 form1020 form731 form729 form719 form717 form522 form515 form129 form112 form60 form41 form39 form1044 form1100 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 2 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 4 * h11 + 1 * h12 + 1 * h13 + 2 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1056 would falsify these necessary sign disjuncts. -/
theorem conflict1056 (x : Fin 35 → ℝ)
    (h0 : form1740 x < 0)
    (h1 : form1060 x < 0)
    (h2 : form1020 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form463 x)
    (h9 : 0 < form129 x)
    (h10 : form112 x < 0)
    (h11 : form60 x < 0)
    (h12 : 0 < form41 x)
    (h13 : 0 < form39 x)
    (h14 : form1065 x ≤ 0)
    (h15 : 0 ≤ form1092 x)
    (h16 : form1100 x ≤ 0)
    : False := by
  unfold form1740 form1060 form1020 form731 form729 form719 form717 form515 form463 form129 form112 form60 form41 form39 form1065 form1092 form1100 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1057 would falsify these necessary sign disjuncts. -/
theorem conflict1057 (x : Fin 35 → ℝ)
    (h0 : form1740 x < 0)
    (h1 : 0 < form1029 x)
    (h2 : 0 < form1013 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form510 x)
    (h7 : 0 < form463 x)
    (h8 : form401 x < 0)
    (h9 : 0 < form238 x)
    (h10 : 0 < form41 x)
    (h11 : form1028 x ≤ 0)
    (h12 : form1065 x ≤ 0)
    (h13 : 0 ≤ form1313 x)
    (h14 : form1444 x ≤ 0)
    (h15 : 0 ≤ form1497 x)
    (h16 : form1644 x ≤ 0)
    : False := by
  unfold form1740 form1029 form1013 form524 form522 form515 form510 form463 form401 form238 form41 form1028 form1065 form1313 form1444 form1497 form1644 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 4 * h2 + 2 * h3 + 4 * h4 + 2 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1058 would falsify these necessary sign disjuncts. -/
theorem conflict1058 (x : Fin 35 → ℝ)
    (h0 : form1740 x < 0)
    (h1 : 0 < form1029 x)
    (h2 : 0 < form1013 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form510 x)
    (h7 : 0 < form463 x)
    (h8 : form401 x < 0)
    (h9 : 0 < form238 x)
    (h10 : 0 < form41 x)
    (h11 : form1028 x ≤ 0)
    (h12 : form1065 x ≤ 0)
    (h13 : 0 ≤ form1313 x)
    (h14 : form1460 x ≤ 0)
    (h15 : 0 ≤ form1497 x)
    (h16 : form1644 x ≤ 0)
    : False := by
  unfold form1740 form1029 form1013 form524 form522 form515 form510 form463 form401 form238 form41 form1028 form1065 form1313 form1460 form1497 form1644 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 2 * h3 + 3 * h4 + 2 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1059 would falsify these necessary sign disjuncts. -/
theorem conflict1059 (x : Fin 35 → ℝ)
    (h0 : form1740 x < 0)
    (h1 : form1020 x < 0)
    (h2 : form944 x < 0)
    (h3 : form866 x < 0)
    (h4 : 0 < form717 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form463 x)
    (h7 : 0 < form375 x)
    (h8 : 0 < form238 x)
    (h9 : 0 < form41 x)
    (h10 : 0 < form39 x)
    (h11 : form1167 x ≤ 0)
    (h12 : 0 ≤ form1316 x)
    (h13 : 0 ≤ form1497 x)
    (h14 : form1644 x ≤ 0)
    (h15 : form1658 x ≤ 0)
    (h16 : 0 ≤ form1764 x)
    : False := by
  unfold form1740 form1020 form944 form866 form717 form515 form463 form375 form238 form41 form39 form1167 form1316 form1497 form1644 form1658 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 2 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 3 * h8 + 3 * h9 + 3 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1060 would falsify these necessary sign disjuncts. -/
theorem conflict1060 (x : Fin 35 → ℝ)
    (h0 : form1740 x < 0)
    (h1 : form1020 x < 0)
    (h2 : form939 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form463 x)
    (h7 : 0 < form238 x)
    (h8 : form60 x < 0)
    (h9 : 0 < form39 x)
    (h10 : 0 ≤ form1092 x)
    (h11 : form1100 x ≤ 0)
    (h12 : form1191 x ≤ 0)
    (h13 : 0 ≤ form1313 x)
    (h14 : form1630 x ≤ 0)
    (h15 : 0 ≤ form1644 x)
    (h16 : 0 ≤ form1752 x)
    : False := by
  unfold form1740 form1020 form939 form731 form729 form717 form463 form238 form60 form39 form1092 form1100 form1191 form1313 form1630 form1644 form1752 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1061 would falsify these necessary sign disjuncts. -/
theorem conflict1061 (x : Fin 35 → ℝ)
    (h0 : form1714 x < 0)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : 0 < form734 x)
    (h4 : 0 < form731 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form689 x)
    (h7 : 0 < form522 x)
    (h8 : form401 x < 0)
    (h9 : form112 x < 0)
    (h10 : 0 < form41 x)
    (h11 : 0 ≤ form1044 x)
    (h12 : form1092 x ≤ 0)
    (h13 : form1212 x ≤ 0)
    (h14 : 0 ≤ form1234 x)
    (h15 : 0 ≤ form1497 x)
    (h16 : form1740 x ≤ 0)
    : False := by
  unfold form1714 form1020 form1013 form734 form731 form719 form689 form522 form401 form112 form41 form1044 form1092 form1212 form1234 form1497 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 6 * h1 + 8 * h2 + 1 * h3 + 1 * h4 + 3 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 4 * h10 + 1 * h11 + 1 * h12 + 2 * h13 + 3 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1062 would falsify these necessary sign disjuncts. -/
theorem conflict1062 (x : Fin 35 → ℝ)
    (h0 : form1700 x < 0)
    (h1 : 0 < form1065 x)
    (h2 : form1061 x < 0)
    (h3 : 0 < form1028 x)
    (h4 : form1020 x < 0)
    (h5 : 0 < form1013 x)
    (h6 : form892 x < 0)
    (h7 : 0 < form731 x)
    (h8 : 0 < form729 x)
    (h9 : 0 < form717 x)
    (h10 : 0 < form522 x)
    (h11 : 0 < form504 x)
    (h12 : form401 x < 0)
    (h13 : form60 x < 0)
    (h14 : 0 < form41 x)
    (h15 : form1060 x ≤ 0)
    (h16 : 0 ≤ form1351 x)
    : False := by
  unfold form1700 form1065 form1061 form1028 form1020 form1013 form892 form731 form729 form717 form522 form504 form401 form60 form41 form1060 form1351 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 3 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1063 would falsify these necessary sign disjuncts. -/
theorem conflict1063 (x : Fin 35 → ℝ)
    (h0 : form1700 x < 0)
    (h1 : form1060 x < 0)
    (h2 : form1020 x < 0)
    (h3 : 0 < form1013 x)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form719 x)
    (h7 : 0 < form717 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form519 x)
    (h10 : 0 < form515 x)
    (h11 : 0 < form463 x)
    (h12 : 0 < form129 x)
    (h13 : form112 x < 0)
    (h14 : 0 < form41 x)
    (h15 : form1036 x ≤ 0)
    (h16 : 0 ≤ form1084 x)
    : False := by
  unfold form1700 form1060 form1020 form1013 form731 form729 form719 form717 form522 form519 form515 form463 form129 form112 form41 form1036 form1084 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 4 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 3 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 2 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1064 would falsify these necessary sign disjuncts. -/
theorem conflict1064 (x : Fin 35 → ℝ)
    (h0 : form1700 x < 0)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : form807 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form687 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form515 x)
    (h10 : 0 < form238 x)
    (h11 : form60 x < 0)
    (h12 : form1100 x ≤ 0)
    (h13 : form1159 x ≤ 0)
    (h14 : form1226 x ≤ 0)
    (h15 : 0 ≤ form1313 x)
    (h16 : 0 ≤ form1584 x)
    : False := by
  unfold form1700 form1020 form1013 form807 form731 form729 form717 form687 form522 form515 form238 form60 form1100 form1159 form1226 form1313 form1584 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 8 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 2 * h6 + 2 * h7 + 6 * h8 + 1 * h9 + 1 * h10 + 4 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 2 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1065 would falsify these necessary sign disjuncts. -/
theorem conflict1065 (x : Fin 35 → ℝ)
    (h0 : form1700 x < 0)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form687 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form519 x)
    (h9 : 0 < form515 x)
    (h10 : 0 < form463 x)
    (h11 : 0 < form375 x)
    (h12 : 0 < form238 x)
    (h13 : form60 x < 0)
    (h14 : form1167 x ≤ 0)
    (h15 : form1226 x ≤ 0)
    (h16 : 0 ≤ form1313 x)
    : False := by
  unfold form1700 form1020 form1013 form731 form729 form717 form687 form522 form519 form515 form463 form375 form238 form60 form1167 form1226 form1313 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 6 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 1 * h6 + 5 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 2 * h13 + 1 * h14 + 2 * h15 + 2 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1066 would falsify these necessary sign disjuncts. -/
theorem conflict1066 (x : Fin 35 → ℝ)
    (h0 : 0 < form1644 x)
    (h1 : 0 < form1065 x)
    (h2 : form1062 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form463 x)
    (h7 : 0 < form375 x)
    (h8 : 0 < form238 x)
    (h9 : 0 < form129 x)
    (h10 : 0 < form41 x)
    (h11 : form890 x ≤ 0)
    (h12 : 0 ≤ form1060 x)
    (h13 : form1167 x ≤ 0)
    (h14 : form1228 x ≤ 0)
    (h15 : 0 ≤ form1752 x)
    (h16 : 0 ≤ form1764 x)
    : False := by
  unfold form1644 form1065 form1062 form731 form729 form717 form463 form375 form238 form129 form41 form890 form1060 form1167 form1228 form1752 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 2 * h12 + 2 * h13 + 1 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1067 would falsify these necessary sign disjuncts. -/
theorem conflict1067 (x : Fin 35 → ℝ)
    (h0 : 0 < form1644 x)
    (h1 : form944 x < 0)
    (h2 : 0 < form717 x)
    (h3 : 0 < form620 x)
    (h4 : 0 < form615 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form463 x)
    (h8 : 0 < form375 x)
    (h9 : 0 < form238 x)
    (h10 : form112 x < 0)
    (h11 : 0 < form41 x)
    (h12 : form890 x ≤ 0)
    (h13 : 0 ≤ form1060 x)
    (h14 : form1167 x ≤ 0)
    (h15 : 0 ≤ form1452 x)
    (h16 : 0 ≤ form1764 x)
    : False := by
  unfold form1644 form944 form717 form620 form615 form524 form515 form463 form375 form238 form112 form41 form890 form1060 form1167 form1452 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 4 * h8 + 4 * h9 + 3 * h10 + 4 * h11 + 1 * h12 + 1 * h13 + 3 * h14 + 1 * h15 + 4 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1068 would falsify these necessary sign disjuncts. -/
theorem conflict1068 (x : Fin 35 → ℝ)
    (h0 : form1644 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : form939 x < 0)
    (h3 : 0 < form689 x)
    (h4 : 0 < form687 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form515 x)
    (h8 : form401 x < 0)
    (h9 : 0 < form238 x)
    (h10 : 0 < form41 x)
    (h11 : form1084 x ≤ 0)
    (h12 : 0 ≤ form1124 x)
    (h13 : form1154 x ≤ 0)
    (h14 : 0 ≤ form1442 x)
    (h15 : 0 ≤ form1560 x)
    (h16 : form1713 x ≤ 0)
    : False := by
  unfold form1644 form1013 form939 form689 form687 form524 form522 form515 form401 form238 form41 form1084 form1124 form1154 form1442 form1560 form1713 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 4 * h2 + 3 * h3 + 2 * h4 + 2 * h5 + 3 * h6 + 3 * h7 + 2 * h8 + 3 * h9 + 2 * h10 + 2 * h11 + 2 * h12 + 1 * h13 + 2 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1069 would falsify these necessary sign disjuncts. -/
theorem conflict1069 (x : Fin 35 → ℝ)
    (h0 : form1637 x < 0)
    (h1 : 0 < form1066 x)
    (h2 : form1060 x < 0)
    (h3 : form1020 x < 0)
    (h4 : 0 < form1013 x)
    (h5 : 0 < form731 x)
    (h6 : 0 < form729 x)
    (h7 : 0 < form719 x)
    (h8 : 0 < form717 x)
    (h9 : 0 < form522 x)
    (h10 : 0 < form515 x)
    (h11 : 0 < form463 x)
    (h12 : form401 x < 0)
    (h13 : 0 < form41 x)
    (h14 : form1028 x ≤ 0)
    (h15 : form1292 x ≤ 0)
    (h16 : 0 ≤ form1313 x)
    : False := by
  unfold form1637 form1066 form1060 form1020 form1013 form731 form729 form719 form717 form522 form515 form463 form401 form41 form1028 form1292 form1313 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 4 * h3 + 8 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 5 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 3 * h13 + 1 * h14 + 2 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1070 would falsify these necessary sign disjuncts. -/
theorem conflict1070 (x : Fin 35 → ℝ)
    (h0 : form1584 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form689 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form515 x)
    (h7 : form401 x < 0)
    (h8 : 0 < form238 x)
    (h9 : form60 x < 0)
    (h10 : 0 < form41 x)
    (h11 : form1028 x ≤ 0)
    (h12 : form1084 x ≤ 0)
    (h13 : 0 ≤ form1124 x)
    (h14 : 0 ≤ form1313 x)
    (h15 : 0 ≤ form1442 x)
    (h16 : form1636 x ≤ 0)
    : False := by
  unfold form1584 form1013 form719 form689 form524 form522 form515 form401 form238 form60 form41 form1028 form1084 form1124 form1313 form1442 form1636 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 4 * h1 + 2 * h2 + 3 * h3 + 2 * h4 + 3 * h5 + 4 * h6 + 1 * h7 + 4 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 4 * h12 + 4 * h13 + 1 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1071 would falsify these necessary sign disjuncts. -/
theorem conflict1071 (x : Fin 35 → ℝ)
    (h0 : form1584 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form689 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form515 x)
    (h7 : form401 x < 0)
    (h8 : 0 < form238 x)
    (h9 : form60 x < 0)
    (h10 : 0 < form41 x)
    (h11 : form1028 x ≤ 0)
    (h12 : form1084 x ≤ 0)
    (h13 : 0 ≤ form1124 x)
    (h14 : 0 ≤ form1313 x)
    (h15 : 0 ≤ form1442 x)
    (h16 : form1692 x ≤ 0)
    : False := by
  unfold form1584 form1013 form719 form689 form524 form522 form515 form401 form238 form60 form41 form1028 form1084 form1124 form1313 form1442 form1692 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 4 * h1 + 1 * h2 + 2 * h3 + 2 * h4 + 3 * h5 + 3 * h6 + 1 * h7 + 3 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 3 * h12 + 3 * h13 + 1 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1072 would falsify these necessary sign disjuncts. -/
theorem conflict1072 (x : Fin 35 → ℝ)
    (h0 : form1449 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : form939 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form689 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form515 x)
    (h8 : form401 x < 0)
    (h9 : 0 < form238 x)
    (h10 : form62 x < 0)
    (h11 : 0 < form41 x)
    (h12 : 0 ≤ form1313 x)
    (h13 : 0 ≤ form1442 x)
    (h14 : form1444 x ≤ 0)
    (h15 : 0 ≤ form1584 x)
    (h16 : form1644 x ≤ 0)
    : False := by
  unfold form1449 form1013 form939 form731 form689 form524 form522 form515 form401 form238 form62 form41 form1313 form1442 form1444 form1584 form1644 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 4 * h1 + 2 * h2 + 1 * h3 + 2 * h4 + 3 * h5 + 3 * h6 + 1 * h7 + 3 * h8 + 1 * h9 + 3 * h10 + 3 * h11 + 2 * h12 + 1 * h13 + 1 * h14 + 2 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1073 would falsify these necessary sign disjuncts. -/
theorem conflict1073 (x : Fin 35 → ℝ)
    (h0 : form1344 x < 0)
    (h1 : form1109 x < 0)
    (h2 : form939 x < 0)
    (h3 : 0 < form866 x)
    (h4 : 0 < form515 x)
    (h5 : 0 < form510 x)
    (h6 : 0 < form504 x)
    (h7 : form401 x < 0)
    (h8 : form112 x < 0)
    (h9 : form62 x < 0)
    (h10 : form1060 x ≤ 0)
    (h11 : 0 ≤ form1108 x)
    (h12 : 0 ≤ form1313 x)
    (h13 : 0 ≤ form1418 x)
    (h14 : form1466 x ≤ 0)
    (h15 : 0 ≤ form1468 x)
    (h16 : 0 ≤ form1584 x)
    : False := by
  unfold form1344 form1109 form939 form866 form515 form510 form504 form401 form112 form62 form1060 form1108 form1313 form1418 form1466 form1468 form1584 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 4 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 2 * h6 + 2 * h7 + 2 * h8 + 1 * h9 + 2 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 2 * h15 + 2 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1074 would falsify these necessary sign disjuncts. -/
theorem conflict1074 (x : Fin 35 → ℝ)
    (h0 : form1226 x < 0)
    (h1 : form1209 x < 0)
    (h2 : form1020 x < 0)
    (h3 : 0 < form1013 x)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form719 x)
    (h7 : 0 < form717 x)
    (h8 : 0 < form689 x)
    (h9 : 0 < form687 x)
    (h10 : 0 < form522 x)
    (h11 : 0 < form515 x)
    (h12 : 0 < form238 x)
    (h13 : form1044 x ≤ 0)
    (h14 : 0 ≤ form1092 x)
    (h15 : 0 ≤ form1313 x)
    (h16 : form1740 x ≤ 0)
    : False := by
  unfold form1226 form1209 form1020 form1013 form731 form729 form719 form717 form689 form687 form522 form515 form238 form1044 form1092 form1313 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 2 * h2 + 6 * h3 + 3 * h4 + 2 * h5 + 1 * h6 + 2 * h7 + 5 * h8 + 2 * h9 + 4 * h10 + 6 * h11 + 6 * h12 + 4 * h13 + 4 * h14 + 3 * h15 + 2 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1075 would falsify these necessary sign disjuncts. -/
theorem conflict1075 (x : Fin 35 → ℝ)
    (h0 : form1191 x < 0)
    (h1 : form1068 x < 0)
    (h2 : form1024 x < 0)
    (h3 : form939 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form463 x)
    (h9 : form401 x < 0)
    (h10 : form295 x < 0)
    (h11 : 0 < form238 x)
    (h12 : 0 < form41 x)
    (h13 : 0 < form39 x)
    (h14 : 0 ≤ form1124 x)
    (h15 : 0 ≤ form1313 x)
    (h16 : 0 ≤ form1584 x)
    : False := by
  unfold form1191 form1068 form1024 form939 form731 form729 form717 form522 form463 form401 form295 form238 form41 form39 form1124 form1313 form1584 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 4 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 3 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1076 would falsify these necessary sign disjuncts. -/
theorem conflict1076 (x : Fin 35 → ℝ)
    (h0 : form1191 x < 0)
    (h1 : 0 < form1066 x)
    (h2 : form1024 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form519 x)
    (h9 : form62 x < 0)
    (h10 : form60 x < 0)
    (h11 : 0 < form41 x)
    (h12 : 0 < form39 x)
    (h13 : form1065 x ≤ 0)
    (h14 : form1226 x ≤ 0)
    (h15 : 0 ≤ form1313 x)
    (h16 : 0 ≤ form1384 x)
    : False := by
  unfold form1191 form1066 form1024 form731 form729 form719 form717 form522 form519 form62 form60 form41 form39 form1065 form1226 form1313 form1384 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 4 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1077 would falsify these necessary sign disjuncts. -/
theorem conflict1077 (x : Fin 35 → ℝ)
    (h0 : 0 < form1101 x)
    (h1 : form1060 x < 0)
    (h2 : form1020 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form463 x)
    (h8 : 0 < form129 x)
    (h9 : form112 x < 0)
    (h10 : 0 < form41 x)
    (h11 : 0 < form39 x)
    (h12 : form890 x ≤ 0)
    (h13 : form1065 x ≤ 0)
    (h14 : form1100 x ≤ 0)
    (h15 : form1645 x ≤ 0)
    (h16 : 0 ≤ form1764 x)
    : False := by
  unfold form1101 form1060 form1020 form731 form729 form719 form717 form463 form129 form112 form41 form39 form890 form1065 form1100 form1645 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1078 would falsify these necessary sign disjuncts. -/
theorem conflict1078 (x : Fin 35 → ℝ)
    (h0 : 0 < form1101 x)
    (h1 : form1060 x < 0)
    (h2 : form793 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form238 x)
    (h9 : 0 < form41 x)
    (h10 : form890 x ≤ 0)
    (h11 : form1044 x ≤ 0)
    (h12 : 0 ≤ form1065 x)
    (h13 : form1143 x ≤ 0)
    (h14 : 0 ≤ form1194 x)
    (h15 : 0 ≤ form1550 x)
    (h16 : 0 ≤ form1764 x)
    : False := by
  unfold form1101 form1060 form793 form731 form729 form717 form522 form515 form238 form41 form890 form1044 form1065 form1143 form1194 form1550 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 2 * h2 + 3 * h3 + 3 * h4 + 3 * h5 + 3 * h6 + 2 * h7 + 1 * h8 + 3 * h9 + 2 * h10 + 2 * h11 + 2 * h12 + 1 * h13 + 3 * h14 + 1 * h15 + 2 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1079 would falsify these necessary sign disjuncts. -/
theorem conflict1079 (x : Fin 35 → ℝ)
    (h0 : 0 < form1101 x)
    (h1 : form1024 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form689 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form129 x)
    (h9 : form112 x < 0)
    (h10 : 0 < form41 x)
    (h11 : form890 x ≤ 0)
    (h12 : form1060 x ≤ 0)
    (h13 : form1100 x ≤ 0)
    (h14 : form1188 x ≤ 0)
    (h15 : 0 ≤ form1234 x)
    (h16 : form1740 x ≤ 0)
    : False := by
  unfold form1101 form1024 form731 form729 form719 form717 form689 form515 form129 form112 form41 form890 form1060 form1100 form1188 form1234 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 3 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 2 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1080 would falsify these necessary sign disjuncts. -/
theorem conflict1080 (x : Fin 35 → ℝ)
    (h0 : 0 < form1101 x)
    (h1 : form1020 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form689 x)
    (h7 : 0 < form687 x)
    (h8 : 0 < form41 x)
    (h9 : 0 < form39 x)
    (h10 : form890 x ≤ 0)
    (h11 : form1044 x ≤ 0)
    (h12 : form1092 x ≤ 0)
    (h13 : form1204 x ≤ 0)
    (h14 : 0 ≤ form1234 x)
    (h15 : 0 ≤ form1313 x)
    (h16 : form1740 x ≤ 0)
    : False := by
  unfold form1101 form1020 form731 form729 form719 form717 form689 form687 form41 form39 form890 form1044 form1092 form1204 form1234 form1313 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 5 * h4 + 1 * h5 + 3 * h6 + 1 * h7 + 6 * h8 + 3 * h9 + 4 * h10 + 2 * h11 + 2 * h12 + 1 * h13 + 4 * h14 + 1 * h15 + 2 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1081 would falsify these necessary sign disjuncts. -/
theorem conflict1081 (x : Fin 35 → ℝ)
    (h0 : 0 < form1101 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form463 x)
    (h8 : 0 < form129 x)
    (h9 : form60 x < 0)
    (h10 : 0 < form41 x)
    (h11 : form890 x ≤ 0)
    (h12 : form1060 x ≤ 0)
    (h13 : form1084 x ≤ 0)
    (h14 : form1100 x ≤ 0)
    (h15 : 0 ≤ form1452 x)
    (h16 : 0 ≤ form1764 x)
    : False := by
  unfold form1101 form731 form729 form719 form717 form522 form515 form463 form129 form60 form41 form890 form1060 form1084 form1100 form1452 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 3 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 4 * h5 + 1 * h6 + 3 * h7 + 1 * h8 + 2 * h9 + 3 * h10 + 3 * h11 + 2 * h12 + 2 * h13 + 1 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1082 would falsify these necessary sign disjuncts. -/
theorem conflict1082 (x : Fin 35 → ℝ)
    (h0 : form1100 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form689 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form515 x)
    (h9 : form401 x < 0)
    (h10 : 0 < form238 x)
    (h11 : form112 x < 0)
    (h12 : form1060 x ≤ 0)
    (h13 : 0 ≤ form1116 x)
    (h14 : 0 ≤ form1313 x)
    (h15 : form1644 x ≤ 0)
    (h16 : 0 ≤ form1765 x)
    : False := by
  unfold form1100 form1013 form731 form729 form719 form717 form689 form522 form515 form401 form238 form112 form1060 form1116 form1313 form1644 form1765 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 2 * h7 + 2 * h8 + 1 * h9 + 2 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 2 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1083 would falsify these necessary sign disjuncts. -/
theorem conflict1083 (x : Fin 35 → ℝ)
    (h0 : form1100 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form689 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form515 x)
    (h9 : form401 x < 0)
    (h10 : 0 < form238 x)
    (h11 : form112 x < 0)
    (h12 : form1060 x ≤ 0)
    (h13 : 0 ≤ form1124 x)
    (h14 : 0 ≤ form1313 x)
    (h15 : form1644 x ≤ 0)
    (h16 : 0 ≤ form1765 x)
    : False := by
  unfold form1100 form1013 form731 form729 form719 form717 form689 form522 form515 form401 form238 form112 form1060 form1124 form1313 form1644 form1765 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 2 * h7 + 3 * h8 + 1 * h9 + 3 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 2 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1084 would falsify these necessary sign disjuncts. -/
theorem conflict1084 (x : Fin 35 → ℝ)
    (h0 : 0 < form1066 x)
    (h1 : 0 < form1065 x)
    (h2 : form1020 x < 0)
    (h3 : 0 < form1013 x)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form719 x)
    (h7 : 0 < form717 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form129 x)
    (h10 : form60 x < 0)
    (h11 : 0 < form41 x)
    (h12 : form1060 x ≤ 0)
    (h13 : form1076 x ≤ 0)
    (h14 : 0 ≤ form1116 x)
    (h15 : 0 ≤ form1194 x)
    (h16 : form1212 x ≤ 0)
    : False := by
  unfold form1066 form1065 form1020 form1013 form731 form729 form719 form717 form522 form129 form60 form41 form1060 form1076 form1116 form1194 form1212 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 4 * h2 + 4 * h3 + 2 * h4 + 2 * h5 + 1 * h6 + 2 * h7 + 3 * h8 + 1 * h9 + 1 * h10 + 3 * h11 + 2 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1085 would falsify these necessary sign disjuncts. -/
theorem conflict1085 (x : Fin 35 → ℝ)
    (h0 : 0 < form1066 x)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form519 x)
    (h9 : 0 < form515 x)
    (h10 : 0 < form41 x)
    (h11 : form1060 x ≤ 0)
    (h12 : form1100 x ≤ 0)
    (h13 : form1159 x ≤ 0)
    (h14 : 0 ≤ form1194 x)
    (h15 : form1292 x ≤ 0)
    (h16 : 0 ≤ form1466 x)
    : False := by
  unfold form1066 form1020 form1013 form731 form729 form719 form717 form522 form519 form515 form41 form1060 form1100 form1159 form1194 form1292 form1466 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 6 * h1 + 6 * h2 + 2 * h3 + 2 * h4 + 1 * h5 + 2 * h6 + 4 * h7 + 2 * h8 + 2 * h9 + 4 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 2 * h14 + 2 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1086 would falsify these necessary sign disjuncts. -/
theorem conflict1086 (x : Fin 35 → ℝ)
    (h0 : 0 < form1066 x)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form519 x)
    (h9 : 0 < form515 x)
    (h10 : 0 < form41 x)
    (h11 : form1060 x ≤ 0)
    (h12 : form1100 x ≤ 0)
    (h13 : form1159 x ≤ 0)
    (h14 : 0 ≤ form1194 x)
    (h15 : form1292 x ≤ 0)
    (h16 : 0 ≤ form1524 x)
    : False := by
  unfold form1066 form1020 form1013 form731 form729 form719 form717 form522 form519 form515 form41 form1060 form1100 form1159 form1194 form1292 form1524 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 6 * h1 + 4 * h2 + 2 * h3 + 2 * h4 + 1 * h5 + 2 * h6 + 3 * h7 + 2 * h8 + 2 * h9 + 3 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 2 * h14 + 2 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1087 would falsify these necessary sign disjuncts. -/
theorem conflict1087 (x : Fin 35 → ℝ)
    (h0 : 0 < form1065 x)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form129 x)
    (h9 : form61 x < 0)
    (h10 : 0 < form41 x)
    (h11 : form1060 x ≤ 0)
    (h12 : form1076 x ≤ 0)
    (h13 : 0 ≤ form1124 x)
    (h14 : 0 ≤ form1194 x)
    (h15 : form1212 x ≤ 0)
    (h16 : 0 ≤ form1380 x)
    : False := by
  unfold form1065 form1020 form1013 form731 form729 form719 form717 form522 form129 form61 form41 form1060 form1076 form1124 form1194 form1212 form1380 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 4 * h1 + 4 * h2 + 2 * h3 + 2 * h4 + 1 * h5 + 2 * h6 + 3 * h7 + 1 * h8 + 1 * h9 + 3 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1088 would falsify these necessary sign disjuncts. -/
theorem conflict1088 (x : Fin 35 → ℝ)
    (h0 : 0 < form1065 x)
    (h1 : 0 < form1013 x)
    (h2 : form939 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : form401 x < 0)
    (h9 : form62 x < 0)
    (h10 : form60 x < 0)
    (h11 : 0 < form41 x)
    (h12 : form1060 x ≤ 0)
    (h13 : form1068 x ≤ 0)
    (h14 : 0 ≤ form1313 x)
    (h15 : form1422 x ≤ 0)
    (h16 : 0 ≤ form1584 x)
    : False := by
  unfold form1065 form1013 form939 form731 form729 form717 form524 form522 form401 form62 form60 form41 form1060 form1068 form1313 form1422 form1584 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 4 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 2 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1089 would falsify these necessary sign disjuncts. -/
theorem conflict1089 (x : Fin 35 → ℝ)
    (h0 : 0 < form1065 x)
    (h1 : 0 < form1013 x)
    (h2 : form939 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : form401 x < 0)
    (h9 : form62 x < 0)
    (h10 : form60 x < 0)
    (h11 : 0 < form41 x)
    (h12 : form1060 x ≤ 0)
    (h13 : form1068 x ≤ 0)
    (h14 : 0 ≤ form1313 x)
    (h15 : 0 ≤ form1584 x)
    (h16 : form1636 x ≤ 0)
    : False := by
  unfold form1065 form1013 form939 form731 form729 form717 form524 form522 form401 form62 form60 form41 form1060 form1068 form1313 form1584 form1636 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 4 * h7 + 2 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 2 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1090 would falsify these necessary sign disjuncts. -/
theorem conflict1090 (x : Fin 35 → ℝ)
    (h0 : 0 < form1065 x)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form689 x)
    (h7 : 0 < form524 x)
    (h8 : 0 < form522 x)
    (h9 : form401 x < 0)
    (h10 : form62 x < 0)
    (h11 : form60 x < 0)
    (h12 : 0 < form41 x)
    (h13 : form1060 x ≤ 0)
    (h14 : form1068 x ≤ 0)
    (h15 : 0 ≤ form1313 x)
    (h16 : form1636 x ≤ 0)
    : False := by
  unfold form1065 form1013 form731 form729 form719 form717 form689 form524 form522 form401 form62 form60 form41 form1060 form1068 form1313 form1636 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 3 * h8 + 1 * h9 + 2 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1091 would falsify these necessary sign disjuncts. -/
theorem conflict1091 (x : Fin 35 → ℝ)
    (h0 : 0 < form1065 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form689 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form519 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form463 x)
    (h10 : 0 < form129 x)
    (h11 : form60 x < 0)
    (h12 : 0 < form41 x)
    (h13 : form1060 x ≤ 0)
    (h14 : form1068 x ≤ 0)
    (h15 : form1380 x ≤ 0)
    (h16 : form1636 x ≤ 0)
    : False := by
  unfold form1065 form731 form729 form719 form717 form689 form522 form519 form515 form463 form129 form60 form41 form1060 form1068 form1380 form1636 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1092 would falsify these necessary sign disjuncts. -/
theorem conflict1092 (x : Fin 35 → ℝ)
    (h0 : form1065 x < 0)
    (h1 : form1024 x < 0)
    (h2 : form1020 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form687 x)
    (h8 : form401 x < 0)
    (h9 : form62 x < 0)
    (h10 : form60 x < 0)
    (h11 : 0 < form41 x)
    (h12 : 0 < form39 x)
    (h13 : 0 ≤ form1066 x)
    (h14 : form1068 x ≤ 0)
    (h15 : 0 ≤ form1313 x)
    (h16 : form1636 x ≤ 0)
    : False := by
  unfold form1065 form1024 form1020 form731 form729 form719 form717 form687 form401 form62 form60 form41 form39 form1066 form1068 form1313 form1636 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 2 * h10 + 3 * h11 + 2 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1093 would falsify these necessary sign disjuncts. -/
theorem conflict1093 (x : Fin 35 → ℝ)
    (h0 : form1064 x < 0)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : form822 x < 0)
    (h4 : 0 < form719 x)
    (h5 : form401 x < 0)
    (h6 : 0 < form375 x)
    (h7 : 0 < form221 x)
    (h8 : form112 x < 0)
    (h9 : 0 < form41 x)
    (h10 : 0 ≤ form1060 x)
    (h11 : form1068 x ≤ 0)
    (h12 : 0 ≤ form1124 x)
    (h13 : form1212 x ≤ 0)
    (h14 : 0 ≤ form1234 x)
    (h15 : 0 ≤ form1313 x)
    (h16 : 0 ≤ form1497 x)
    : False := by
  unfold form1064 form1020 form1013 form822 form719 form401 form375 form221 form112 form41 form1060 form1068 form1124 form1212 form1234 form1313 form1497 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 4 * h2 + 1 * h3 + 2 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 2 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1094 would falsify these necessary sign disjuncts. -/
theorem conflict1094 (x : Fin 35 → ℝ)
    (h0 : form1062 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form620 x)
    (h6 : 0 < form615 x)
    (h7 : 0 < form375 x)
    (h8 : 0 < form129 x)
    (h9 : form112 x < 0)
    (h10 : 0 < form41 x)
    (h11 : form890 x ≤ 0)
    (h12 : 0 ≤ form1060 x)
    (h13 : form1167 x ≤ 0)
    (h14 : 0 ≤ form1234 x)
    (h15 : 0 ≤ form1752 x)
    (h16 : 0 ≤ form1764 x)
    : False := by
  unfold form1062 form731 form729 form719 form717 form620 form615 form375 form129 form112 form41 form890 form1060 form1167 form1234 form1752 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1095 would falsify these necessary sign disjuncts. -/
theorem conflict1095 (x : Fin 35 → ℝ)
    (h0 : form1062 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form463 x)
    (h6 : 0 < form375 x)
    (h7 : 0 < form129 x)
    (h8 : form112 x < 0)
    (h9 : 0 < form41 x)
    (h10 : form890 x ≤ 0)
    (h11 : 0 ≤ form1060 x)
    (h12 : form1100 x ≤ 0)
    (h13 : 0 ≤ form1116 x)
    (h14 : form1167 x ≤ 0)
    (h15 : 0 ≤ form1752 x)
    (h16 : 0 ≤ form1764 x)
    : False := by
  unfold form1062 form731 form729 form719 form717 form463 form375 form129 form112 form41 form890 form1060 form1100 form1116 form1167 form1752 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 2 * h6 + 2 * h7 + 2 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 2 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1096 would falsify these necessary sign disjuncts. -/
theorem conflict1096 (x : Fin 35 → ℝ)
    (h0 : form1061 x < 0)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : form892 x < 0)
    (h4 : 0 < form719 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form519 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form504 x)
    (h9 : form401 x < 0)
    (h10 : 0 < form41 x)
    (h11 : 0 ≤ form1060 x)
    (h12 : form1292 x ≤ 0)
    (h13 : 0 ≤ form1313 x)
    (h14 : 0 ≤ form1384 x)
    (h15 : 0 ≤ form1497 x)
    (h16 : form1740 x ≤ 0)
    : False := by
  unfold form1061 form1020 form1013 form892 form719 form522 form519 form515 form504 form401 form41 form1060 form1292 form1313 form1384 form1497 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 4 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 2 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1097 would falsify these necessary sign disjuncts. -/
theorem conflict1097 (x : Fin 35 → ℝ)
    (h0 : form1061 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form620 x)
    (h6 : 0 < form615 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form504 x)
    (h9 : 0 < form375 x)
    (h10 : 0 < form129 x)
    (h11 : 0 < form41 x)
    (h12 : form890 x ≤ 0)
    (h13 : 0 ≤ form1384 x)
    (h14 : form1644 x ≤ 0)
    (h15 : 0 ≤ form1752 x)
    (h16 : 0 ≤ form1764 x)
    : False := by
  unfold form1061 form731 form729 form719 form717 form620 form615 form522 form504 form375 form129 form41 form890 form1384 form1644 form1752 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1098 would falsify these necessary sign disjuncts. -/
theorem conflict1098 (x : Fin 35 → ℝ)
    (h0 : form1060 x < 0)
    (h1 : 0 < form1029 x)
    (h2 : form1020 x < 0)
    (h3 : 0 < form1013 x)
    (h4 : form892 x < 0)
    (h5 : 0 < form731 x)
    (h6 : 0 < form729 x)
    (h7 : 0 < form717 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form515 x)
    (h10 : 0 < form129 x)
    (h11 : form60 x < 0)
    (h12 : 0 < form41 x)
    (h13 : form1028 x ≤ 0)
    (h14 : 0 ≤ form1065 x)
    (h15 : 0 ≤ form1194 x)
    (h16 : form1644 x ≤ 0)
    : False := by
  unfold form1060 form1029 form1020 form1013 form892 form731 form729 form717 form522 form515 form129 form60 form41 form1028 form1065 form1194 form1644 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 3 * h0 + 1 * h1 + 4 * h2 + 4 * h3 + 1 * h4 + 3 * h5 + 3 * h6 + 3 * h7 + 5 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 1 * h13 + 1 * h14 + 2 * h15 + 2 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1099 would falsify these necessary sign disjuncts. -/
theorem conflict1099 (x : Fin 35 → ℝ)
    (h0 : form1060 x < 0)
    (h1 : form1020 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form463 x)
    (h9 : 0 < form129 x)
    (h10 : form112 x < 0)
    (h11 : form60 x < 0)
    (h12 : 0 < form41 x)
    (h13 : 0 < form39 x)
    (h14 : 0 ≤ form1052 x)
    (h15 : form1100 x ≤ 0)
    (h16 : 0 ≤ form1764 x)
    : False := by
  unfold form1060 form1020 form731 form729 form719 form717 form522 form515 form463 form129 form112 form60 form41 form39 form1052 form1100 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

#print axioms conflict1099
end E827Upper.Hard34352390144
