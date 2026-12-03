module

public import Proof.HardForms34352390144
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace E827Upper.Hard34352390144
set_option maxHeartbeats 0
set_option maxRecDepth 20000

/-- Falsifying clause 900 would falsify these necessary sign disjuncts. -/
theorem conflict900 (x : Fin 35 → ℝ)
    (h0 : 0 < form1066 x)
    (h1 : form1060 x < 0)
    (h2 : form1024 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form522 x)
    (h8 : form401 x < 0)
    (h9 : form62 x < 0)
    (h10 : form60 x < 0)
    (h11 : 0 < form19 x)
    (h12 : form1100 x ≤ 0)
    (h13 : 0 ≤ form1313 x)
    (h14 : form1636 x ≤ 0)
    : False := by
  unfold form1066 form1060 form1024 form731 form729 form719 form717 form522 form401 form62 form60 form19 form1100 form1313 form1636 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 2 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 901 would falsify these necessary sign disjuncts. -/
theorem conflict901 (x : Fin 35 → ℝ)
    (h0 : 0 < form1066 x)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form129 x)
    (h9 : form112 x < 0)
    (h10 : form60 x < 0)
    (h11 : 0 < form41 x)
    (h12 : form1060 x ≤ 0)
    (h13 : form1076 x ≤ 0)
    (h14 : 0 ≤ form1116 x)
    : False := by
  unfold form1066 form1020 form1013 form731 form729 form719 form717 form522 form129 form112 form60 form41 form1060 form1076 form1116 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 902 would falsify these necessary sign disjuncts. -/
theorem conflict902 (x : Fin 35 → ℝ)
    (h0 : 0 < form1066 x)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form522 x)
    (h5 : form401 x < 0)
    (h6 : form112 x < 0)
    (h7 : form62 x < 0)
    (h8 : 0 < form41 x)
    (h9 : form1065 x ≤ 0)
    (h10 : form1212 x ≤ 0)
    (h11 : 0 ≤ form1234 x)
    (h12 : 0 ≤ form1313 x)
    (h13 : form1444 x ≤ 0)
    (h14 : 0 ≤ form1497 x)
    : False := by
  unfold form1066 form1020 form1013 form719 form522 form401 form112 form62 form41 form1065 form1212 form1234 form1313 form1444 form1497 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 8 * h1 + 12 * h2 + 2 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 5 * h8 + 2 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 903 would falsify these necessary sign disjuncts. -/
theorem conflict903 (x : Fin 35 → ℝ)
    (h0 : 0 < form1066 x)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form522 x)
    (h5 : form401 x < 0)
    (h6 : form112 x < 0)
    (h7 : form62 x < 0)
    (h8 : 0 < form41 x)
    (h9 : form1065 x ≤ 0)
    (h10 : form1212 x ≤ 0)
    (h11 : 0 ≤ form1234 x)
    (h12 : 0 ≤ form1313 x)
    (h13 : form1460 x ≤ 0)
    (h14 : 0 ≤ form1497 x)
    : False := by
  unfold form1066 form1020 form1013 form719 form522 form401 form112 form62 form41 form1065 form1212 form1234 form1313 form1460 form1497 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 8 * h1 + 10 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 5 * h8 + 2 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 904 would falsify these necessary sign disjuncts. -/
theorem conflict904 (x : Fin 35 → ℝ)
    (h0 : 0 < form1065 x)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form519 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form375 x)
    (h10 : 0 < form41 x)
    (h11 : form1060 x ≤ 0)
    (h12 : form1167 x ≤ 0)
    (h13 : 0 ≤ form1194 x)
    (h14 : form1292 x ≤ 0)
    : False := by
  unfold form1065 form1020 form1013 form731 form729 form717 form522 form519 form515 form375 form41 form1060 form1167 form1194 form1292 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 3 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 2 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 905 would falsify these necessary sign disjuncts. -/
theorem conflict905 (x : Fin 35 → ℝ)
    (h0 : 0 < form1065 x)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form522 x)
    (h7 : form401 x < 0)
    (h8 : form60 x < 0)
    (h9 : 0 < form41 x)
    (h10 : form1060 x ≤ 0)
    (h11 : 0 ≤ form1194 x)
    (h12 : form1228 x ≤ 0)
    (h13 : 0 ≤ form1292 x)
    (h14 : 0 ≤ form1606 x)
    : False := by
  unfold form1065 form1020 form1013 form731 form729 form717 form522 form401 form60 form41 form1060 form1194 form1228 form1292 form1606 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 906 would falsify these necessary sign disjuncts. -/
theorem conflict906 (x : Fin 35 → ℝ)
    (h0 : 0 < form1065 x)
    (h1 : 0 < form1013 x)
    (h2 : form939 x < 0)
    (h3 : form807 x < 0)
    (h4 : 0 < form689 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form519 x)
    (h8 : 0 < form515 x)
    (h9 : form60 x < 0)
    (h10 : 0 < form41 x)
    (h11 : form1060 x ≤ 0)
    (h12 : 0 ≤ form1194 x)
    (h13 : form1380 x ≤ 0)
    (h14 : 0 ≤ form1442 x)
    : False := by
  unfold form1065 form1013 form939 form807 form689 form524 form522 form519 form515 form60 form41 form1060 form1194 form1380 form1442 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 4 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 907 would falsify these necessary sign disjuncts. -/
theorem conflict907 (x : Fin 35 → ℝ)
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
    (h12 : 0 ≤ form1313 x)
    (h13 : form1444 x ≤ 0)
    (h14 : 0 ≤ form1584 x)
    : False := by
  unfold form1065 form1013 form731 form729 form717 form524 form522 form401 form62 form60 form41 form1060 form1313 form1444 form1584 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 4 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 4 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 908 would falsify these necessary sign disjuncts. -/
theorem conflict908 (x : Fin 35 → ℝ)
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
    (h12 : 0 ≤ form1313 x)
    (h13 : form1460 x ≤ 0)
    (h14 : 0 ≤ form1584 x)
    : False := by
  unfold form1065 form1013 form731 form729 form717 form524 form522 form401 form62 form60 form41 form1060 form1313 form1460 form1584 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 3 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 909 would falsify these necessary sign disjuncts. -/
theorem conflict909 (x : Fin 35 → ℝ)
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
    (h10 : form1060 x ≤ 0)
    (h11 : form1100 x ≤ 0)
    (h12 : form1159 x ≤ 0)
    (h13 : 0 ≤ form1313 x)
    (h14 : 0 ≤ form1584 x)
    : False := by
  unfold form1065 form1013 form731 form729 form717 form524 form522 form401 form62 form60 form1060 form1100 form1159 form1313 form1584 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 3 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 910 would falsify these necessary sign disjuncts. -/
theorem conflict910 (x : Fin 35 → ℝ)
    (h0 : form1062 x < 0)
    (h1 : form807 x < 0)
    (h2 : 0 < form522 x)
    (h3 : 0 < form515 x)
    (h4 : form62 x < 0)
    (h5 : form60 x < 0)
    (h6 : 0 < form57 x)
    (h7 : 0 < form41 x)
    (h8 : 0 < form39 x)
    (h9 : form890 x ≤ 0)
    (h10 : 0 ≤ form1065 x)
    (h11 : 0 ≤ form1313 x)
    (h12 : 0 ≤ form1452 x)
    (h13 : 0 ≤ form1497 x)
    (h14 : form1636 x ≤ 0)
    : False := by
  unfold form1062 form807 form522 form515 form62 form60 form57 form41 form39 form890 form1065 form1313 form1452 form1497 form1636 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 4 * h1 + 3 * h2 + 1 * h3 + 1 * h4 + 3 * h5 + 1 * h6 + 1 * h7 + 3 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 911 would falsify these necessary sign disjuncts. -/
theorem conflict911 (x : Fin 35 → ℝ)
    (h0 : form1061 x < 0)
    (h1 : form1044 x < 0)
    (h2 : form1020 x < 0)
    (h3 : 0 < form1013 x)
    (h4 : form892 x < 0)
    (h5 : 0 < form522 x)
    (h6 : 0 < form504 x)
    (h7 : form401 x < 0)
    (h8 : form112 x < 0)
    (h9 : 0 < form41 x)
    (h10 : 0 ≤ form1060 x)
    (h11 : 0 ≤ form1092 x)
    (h12 : 0 ≤ form1210 x)
    (h13 : 0 ≤ form1234 x)
    (h14 : 0 ≤ form1497 x)
    : False := by
  unfold form1061 form1044 form1020 form1013 form892 form522 form504 form401 form112 form41 form1060 form1092 form1210 form1234 form1497 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 4 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 912 would falsify these necessary sign disjuncts. -/
theorem conflict912 (x : Fin 35 → ℝ)
    (h0 : form1061 x < 0)
    (h1 : form1024 x < 0)
    (h2 : 0 < form522 x)
    (h3 : 0 < form504 x)
    (h4 : 0 < form463 x)
    (h5 : form401 x < 0)
    (h6 : form62 x < 0)
    (h7 : 0 < form41 x)
    (h8 : 0 < form39 x)
    (h9 : form890 x ≤ 0)
    (h10 : 0 ≤ form1060 x)
    (h11 : form1212 x ≤ 0)
    (h12 : 0 ≤ form1313 x)
    (h13 : 0 ≤ form1468 x)
    (h14 : 0 ≤ form1497 x)
    : False := by
  unfold form1061 form1024 form522 form504 form463 form401 form62 form41 form39 form890 form1060 form1212 form1313 form1468 form1497 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 913 would falsify these necessary sign disjuncts. -/
theorem conflict913 (x : Fin 35 → ℝ)
    (h0 : form1061 x < 0)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : form892 x < 0)
    (h4 : 0 < form522 x)
    (h5 : 0 < form504 x)
    (h6 : form401 x < 0)
    (h7 : form112 x < 0)
    (h8 : 0 < form41 x)
    (h9 : form1044 x ≤ 0)
    (h10 : 0 ≤ form1060 x)
    (h11 : 0 ≤ form1092 x)
    (h12 : 0 ≤ form1210 x)
    (h13 : 0 ≤ form1234 x)
    (h14 : 0 ≤ form1497 x)
    : False := by
  unfold form1061 form1020 form1013 form892 form522 form504 form401 form112 form41 form1044 form1060 form1092 form1210 form1234 form1497 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 4 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 914 would falsify these necessary sign disjuncts. -/
theorem conflict914 (x : Fin 35 → ℝ)
    (h0 : 0 < form1060 x)
    (h1 : form1046 x < 0)
    (h2 : form1024 x < 0)
    (h3 : 0 < form719 x)
    (h4 : 0 < form689 x)
    (h5 : form401 x < 0)
    (h6 : 0 < form238 x)
    (h7 : form62 x < 0)
    (h8 : 0 < form41 x)
    (h9 : 0 < form39 x)
    (h10 : form890 x ≤ 0)
    (h11 : 0 ≤ form1100 x)
    (h12 : 0 ≤ form1210 x)
    (h13 : 0 ≤ form1263 x)
    (h14 : form1375 x ≤ 0)
    : False := by
  unfold form1060 form1046 form1024 form719 form689 form401 form238 form62 form41 form39 form890 form1100 form1210 form1263 form1375 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 4 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 915 would falsify these necessary sign disjuncts. -/
theorem conflict915 (x : Fin 35 → ℝ)
    (h0 : 0 < form1029 x)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : form892 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form463 x)
    (h9 : 0 < form375 x)
    (h10 : 0 < form129 x)
    (h11 : 0 < form41 x)
    (h12 : form1028 x ≤ 0)
    (h13 : form1167 x ≤ 0)
    (h14 : form1380 x ≤ 0)
    : False := by
  unfold form1029 form1020 form1013 form892 form731 form729 form717 form522 form463 form375 form129 form41 form1028 form1167 form1380 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 916 would falsify these necessary sign disjuncts. -/
theorem conflict916 (x : Fin 35 → ℝ)
    (h0 : 0 < form1029 x)
    (h1 : form1020 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form689 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form463 x)
    (h9 : 0 < form129 x)
    (h10 : form78 x < 0)
    (h11 : form62 x < 0)
    (h12 : 0 < form41 x)
    (h13 : form890 x ≤ 0)
    (h14 : form1108 x ≤ 0)
    : False := by
  unfold form1029 form1020 form731 form729 form719 form717 form689 form522 form463 form129 form78 form62 form41 form890 form1108 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 917 would falsify these necessary sign disjuncts. -/
theorem conflict917 (x : Fin 35 → ℝ)
    (h0 : form1024 x < 0)
    (h1 : form832 x < 0)
    (h2 : 0 < form717 x)
    (h3 : 0 < form620 x)
    (h4 : 0 < form615 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form463 x)
    (h7 : 0 < form375 x)
    (h8 : 0 < form238 x)
    (h9 : 0 < form41 x)
    (h10 : 0 < form39 x)
    (h11 : form890 x ≤ 0)
    (h12 : form1167 x ≤ 0)
    (h13 : 0 ≤ form1630 x)
    (h14 : 0 ≤ form1764 x)
    : False := by
  unfold form1024 form832 form717 form620 form615 form522 form463 form375 form238 form41 form39 form890 form1167 form1630 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 3 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 918 would falsify these necessary sign disjuncts. -/
theorem conflict918 (x : Fin 35 → ℝ)
    (h0 : form1024 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form689 x)
    (h6 : 0 < form687 x)
    (h7 : 0 < form522 x)
    (h8 : form62 x < 0)
    (h9 : 0 < form41 x)
    (h10 : 0 ≤ form1044 x)
    (h11 : form1092 x ≤ 0)
    (h12 : form1212 x ≤ 0)
    (h13 : 0 ≤ form1234 x)
    (h14 : 0 ≤ form1537 x)
    : False := by
  unfold form1024 form731 form729 form719 form717 form689 form687 form522 form62 form41 form1044 form1092 form1212 form1234 form1537 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 919 would falsify these necessary sign disjuncts. -/
theorem conflict919 (x : Fin 35 → ℝ)
    (h0 : form1024 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form689 x)
    (h6 : 0 < form687 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form41 x)
    (h9 : 0 < form39 x)
    (h10 : form1100 x ≤ 0)
    (h11 : 0 ≤ form1210 x)
    (h12 : form1212 x ≤ 0)
    (h13 : 0 ≤ form1234 x)
    (h14 : form1502 x ≤ 0)
    : False := by
  unfold form1024 form731 form729 form719 form717 form689 form687 form522 form41 form39 form1100 form1210 form1212 form1234 form1502 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 2 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 920 would falsify these necessary sign disjuncts. -/
theorem conflict920 (x : Fin 35 → ℝ)
    (h0 : form1024 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form689 x)
    (h6 : 0 < form687 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form41 x)
    (h9 : 0 < form39 x)
    (h10 : form1100 x ≤ 0)
    (h11 : form1212 x ≤ 0)
    (h12 : 0 ≤ form1234 x)
    (h13 : form1263 x ≤ 0)
    (h14 : 0 ≤ form1450 x)
    : False := by
  unfold form1024 form731 form729 form719 form717 form689 form687 form522 form41 form39 form1100 form1212 form1234 form1263 form1450 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 2 * h5 + 2 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 2 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 921 would falsify these necessary sign disjuncts. -/
theorem conflict921 (x : Fin 35 → ℝ)
    (h0 : form1024 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form689 x)
    (h6 : 0 < form687 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form41 x)
    (h9 : 0 < form39 x)
    (h10 : form1100 x ≤ 0)
    (h11 : form1212 x ≤ 0)
    (h12 : 0 ≤ form1234 x)
    (h13 : form1263 x ≤ 0)
    (h14 : 0 ≤ form1529 x)
    : False := by
  unfold form1024 form731 form729 form719 form717 form689 form687 form522 form41 form39 form1100 form1212 form1234 form1263 form1529 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 2 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 2 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 922 would falsify these necessary sign disjuncts. -/
theorem conflict922 (x : Fin 35 → ℝ)
    (h0 : form1024 x < 0)
    (h1 : 0 < form717 x)
    (h2 : 0 < form620 x)
    (h3 : 0 < form615 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form463 x)
    (h6 : 0 < form375 x)
    (h7 : 0 < form238 x)
    (h8 : 0 < form41 x)
    (h9 : 0 < form39 x)
    (h10 : form832 x ≤ 0)
    (h11 : form890 x ≤ 0)
    (h12 : form1167 x ≤ 0)
    (h13 : 0 ≤ form1630 x)
    (h14 : 0 ≤ form1764 x)
    : False := by
  unfold form1024 form717 form620 form615 form522 form463 form375 form238 form41 form39 form832 form890 form1167 form1630 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 3 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 923 would falsify these necessary sign disjuncts. -/
theorem conflict923 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : form939 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form687 x)
    (h7 : 0 < form522 x)
    (h8 : form401 x < 0)
    (h9 : 0 < form238 x)
    (h10 : 0 < form41 x)
    (h11 : 0 ≤ form1194 x)
    (h12 : form1212 x ≤ 0)
    (h13 : 0 ≤ form1380 x)
    (h14 : 0 ≤ form1607 x)
    : False := by
  unfold form1020 form1013 form939 form731 form729 form717 form687 form522 form401 form238 form41 form1194 form1212 form1380 form1607 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 924 would falsify these necessary sign disjuncts. -/
theorem conflict924 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : form807 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form687 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form463 x)
    (h9 : form62 x < 0)
    (h10 : form60 x < 0)
    (h11 : form1226 x ≤ 0)
    (h12 : 0 ≤ form1313 x)
    (h13 : form1460 x ≤ 0)
    (h14 : 0 ≤ form1497 x)
    : False := by
  unfold form1020 form1013 form807 form731 form729 form717 form687 form522 form463 form62 form60 form1226 form1313 form1460 form1497 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 10 * h1 + 2 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 2 * h6 + 8 * h7 + 1 * h8 + 1 * h9 + 6 * h10 + 2 * h11 + 3 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 925 would falsify these necessary sign disjuncts. -/
theorem conflict925 (x : Fin 35 → ℝ)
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
    (h11 : form62 x < 0)
    (h12 : 0 < form41 x)
    (h13 : form1212 x ≤ 0)
    (h14 : 0 ≤ form1537 x)
    : False := by
  unfold form1020 form1013 form731 form729 form719 form717 form689 form687 form522 form515 form238 form62 form41 form1212 form1537 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 926 would falsify these necessary sign disjuncts. -/
theorem conflict926 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form519 x)
    (h8 : 0 < form515 x)
    (h9 : form60 x < 0)
    (h10 : 0 < form41 x)
    (h11 : form1060 x ≤ 0)
    (h12 : 0 ≤ form1194 x)
    (h13 : form1228 x ≤ 0)
    (h14 : 0 ≤ form1474 x)
    : False := by
  unfold form1020 form1013 form731 form729 form719 form717 form522 form519 form515 form60 form41 form1060 form1194 form1228 form1474 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 4 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 927 would falsify these necessary sign disjuncts. -/
theorem conflict927 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form519 x)
    (h8 : 0 < form515 x)
    (h9 : form60 x < 0)
    (h10 : form1060 x ≤ 0)
    (h11 : form1226 x ≤ 0)
    (h12 : 0 ≤ form1313 x)
    (h13 : 0 ≤ form1384 x)
    (h14 : form1740 x ≤ 0)
    : False := by
  unfold form1020 form1013 form731 form729 form719 form717 form522 form519 form515 form60 form1060 form1226 form1313 form1384 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 4 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 3 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 928 would falsify these necessary sign disjuncts. -/
theorem conflict928 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form687 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form519 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form375 x)
    (h10 : form60 x < 0)
    (h11 : 0 < form41 x)
    (h12 : form1167 x ≤ 0)
    (h13 : 0 ≤ form1194 x)
    (h14 : form1380 x ≤ 0)
    : False := by
  unfold form1020 form1013 form731 form729 form717 form687 form522 form519 form515 form375 form60 form41 form1167 form1194 form1380 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 2 * h2 + 2 * h3 + 2 * h4 + 1 * h5 + 2 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 2 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 929 would falsify these necessary sign disjuncts. -/
theorem conflict929 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form519 x)
    (h7 : 0 < form463 x)
    (h8 : 0 < form375 x)
    (h9 : form62 x < 0)
    (h10 : form60 x < 0)
    (h11 : 0 < form41 x)
    (h12 : form1167 x ≤ 0)
    (h13 : form1226 x ≤ 0)
    (h14 : 0 ≤ form1313 x)
    : False := by
  unfold form1020 form1013 form731 form729 form717 form522 form519 form463 form375 form62 form60 form41 form1167 form1226 form1313 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 4 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 3 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 930 would falsify these necessary sign disjuncts. -/
theorem conflict930 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form463 x)
    (h7 : form401 x < 0)
    (h8 : form78 x < 0)
    (h9 : form61 x < 0)
    (h10 : 0 < form41 x)
    (h11 : form1068 x ≤ 0)
    (h12 : form1159 x ≤ 0)
    (h13 : 0 ≤ form1313 x)
    (h14 : 0 ≤ form1560 x)
    : False := by
  unfold form1020 form1013 form731 form729 form717 form522 form463 form401 form78 form61 form41 form1068 form1159 form1313 form1560 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 4 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 3 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 931 would falsify these necessary sign disjuncts. -/
theorem conflict931 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form689 x)
    (h4 : 0 < form522 x)
    (h5 : form401 x < 0)
    (h6 : form112 x < 0)
    (h7 : 0 < form41 x)
    (h8 : 0 ≤ form1044 x)
    (h9 : form1092 x ≤ 0)
    (h10 : form1212 x ≤ 0)
    (h11 : 0 ≤ form1234 x)
    (h12 : 0 ≤ form1497 x)
    (h13 : form1713 x ≤ 0)
    (h14 : 0 ≤ form1764 x)
    : False := by
  unfold form1020 form1013 form719 form689 form522 form401 form112 form41 form1044 form1092 form1212 form1234 form1497 form1713 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 6 * h0 + 8 * h1 + 3 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 4 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 3 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 932 would falsify these necessary sign disjuncts. -/
theorem conflict932 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form689 x)
    (h6 : 0 < form687 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form238 x)
    (h9 : 0 < form41 x)
    (h10 : 0 < form39 x)
    (h11 : 0 ≤ form1092 x)
    (h12 : form1212 x ≤ 0)
    (h13 : 0 ≤ form1733 x)
    (h14 : form1740 x ≤ 0)
    : False := by
  unfold form1020 form731 form729 form719 form717 form689 form687 form515 form238 form41 form39 form1092 form1212 form1733 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 2 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 933 would falsify these necessary sign disjuncts. -/
theorem conflict933 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form689 x)
    (h6 : 0 < form687 x)
    (h7 : form401 x < 0)
    (h8 : form62 x < 0)
    (h9 : form60 x < 0)
    (h10 : 0 < form41 x)
    (h11 : 0 < form39 x)
    (h12 : form1068 x ≤ 0)
    (h13 : 0 ≤ form1313 x)
    (h14 : form1636 x ≤ 0)
    : False := by
  unfold form1020 form731 form729 form719 form717 form689 form687 form401 form62 form60 form41 form39 form1068 form1313 form1636 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 2 * h9 + 2 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 934 would falsify these necessary sign disjuncts. -/
theorem conflict934 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form689 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form463 x)
    (h7 : 0 < form238 x)
    (h8 : 0 < form39 x)
    (h9 : 0 ≤ form943 x)
    (h10 : form1044 x ≤ 0)
    (h11 : 0 ≤ form1092 x)
    (h12 : form1226 x ≤ 0)
    (h13 : 0 ≤ form1313 x)
    (h14 : form1637 x ≤ 0)
    : False := by
  unfold form1020 form731 form729 form689 form522 form515 form463 form238 form39 form943 form1044 form1092 form1226 form1313 form1637 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 935 would falsify these necessary sign disjuncts. -/
theorem conflict935 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form620 x)
    (h2 : 0 < form615 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form515 x)
    (h5 : 0 < form463 x)
    (h6 : 0 < form375 x)
    (h7 : 0 < form238 x)
    (h8 : 0 < form41 x)
    (h9 : 0 < form39 x)
    (h10 : form890 x ≤ 0)
    (h11 : form1159 x ≤ 0)
    (h12 : 0 ≤ form1497 x)
    (h13 : 0 ≤ form1733 x)
    (h14 : 0 ≤ form1764 x)
    : False := by
  unfold form1020 form620 form615 form522 form515 form463 form375 form238 form41 form39 form890 form1159 form1497 form1733 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 2 * h7 + 3 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 2 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 936 would falsify these necessary sign disjuncts. -/
theorem conflict936 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : form939 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form689 x)
    (h6 : 0 < form687 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form238 x)
    (h10 : form1044 x ≤ 0)
    (h11 : 0 ≤ form1092 x)
    (h12 : 0 ≤ form1100 x)
    (h13 : form1226 x ≤ 0)
    (h14 : 0 ≤ form1351 x)
    : False := by
  unfold form1013 form939 form731 form729 form717 form689 form687 form522 form515 form238 form1044 form1092 form1100 form1226 form1351 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 3 * h5 + 3 * h6 + 2 * h7 + 2 * h8 + 2 * h9 + 2 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 937 would falsify these necessary sign disjuncts. -/
theorem conflict937 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : form939 x < 0)
    (h2 : 0 < form689 x)
    (h3 : 0 < form687 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form515 x)
    (h7 : form401 x < 0)
    (h8 : 0 < form238 x)
    (h9 : form1084 x ≤ 0)
    (h10 : 0 ≤ form1124 x)
    (h11 : form1226 x ≤ 0)
    (h12 : 0 ≤ form1313 x)
    (h13 : 0 ≤ form1442 x)
    (h14 : form1644 x ≤ 0)
    : False := by
  unfold form1013 form939 form689 form687 form524 form522 form515 form401 form238 form1084 form1124 form1226 form1313 form1442 form1644 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 2 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 938 would falsify these necessary sign disjuncts. -/
theorem conflict938 (x : Fin 35 → ℝ)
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
    (h12 : form1100 x ≤ 0)
    (h13 : 0 ≤ form1313 x)
    (h14 : form1636 x ≤ 0)
    : False := by
  unfold form1013 form731 form729 form719 form717 form689 form687 form524 form522 form401 form62 form60 form1100 form1313 form1636 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 2 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 939 would falsify these necessary sign disjuncts. -/
theorem conflict939 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : 0 < form719 x)
    (h2 : 0 < form689 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form515 x)
    (h6 : form401 x < 0)
    (h7 : 0 < form238 x)
    (h8 : 0 < form41 x)
    (h9 : form1084 x ≤ 0)
    (h10 : 0 ≤ form1124 x)
    (h11 : 0 ≤ form1313 x)
    (h12 : 0 ≤ form1442 x)
    (h13 : form1444 x ≤ 0)
    (h14 : form1644 x ≤ 0)
    : False := by
  unfold form1013 form719 form689 form524 form522 form515 form401 form238 form41 form1084 form1124 form1313 form1442 form1444 form1644 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 1 * h1 + 3 * h2 + 2 * h3 + 3 * h4 + 4 * h5 + 1 * h6 + 4 * h7 + 2 * h8 + 3 * h9 + 3 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 940 would falsify these necessary sign disjuncts. -/
theorem conflict940 (x : Fin 35 → ℝ)
    (h0 : form944 x < 0)
    (h1 : 0 < form881 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form689 x)
    (h5 : 0 < form680 x)
    (h6 : 0 < form620 x)
    (h7 : 0 < form524 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form238 x)
    (h10 : form112 x < 0)
    (h11 : 0 < form41 x)
    (h12 : form1167 x ≤ 0)
    (h13 : 0 ≤ form1316 x)
    (h14 : 0 ≤ form1764 x)
    : False := by
  unfold form944 form881 form719 form717 form689 form680 form620 form524 form515 form238 form112 form41 form1167 form1316 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 2 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 941 would falsify these necessary sign disjuncts. -/
theorem conflict941 (x : Fin 35 → ℝ)
    (h0 : form944 x < 0)
    (h1 : form866 x < 0)
    (h2 : 0 < form717 x)
    (h3 : 0 < form620 x)
    (h4 : 0 < form615 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form463 x)
    (h7 : 0 < form375 x)
    (h8 : 0 < form238 x)
    (h9 : 0 < form41 x)
    (h10 : 0 < form39 x)
    (h11 : form890 x ≤ 0)
    (h12 : form1167 x ≤ 0)
    (h13 : 0 ≤ form1606 x)
    (h14 : 0 ≤ form1764 x)
    : False := by
  unfold form944 form866 form717 form620 form615 form522 form463 form375 form238 form41 form39 form890 form1167 form1606 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 942 would falsify these necessary sign disjuncts. -/
theorem conflict942 (x : Fin 35 → ℝ)
    (h0 : form944 x < 0)
    (h1 : form866 x < 0)
    (h2 : 0 < form717 x)
    (h3 : 0 < form620 x)
    (h4 : 0 < form615 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form463 x)
    (h7 : 0 < form375 x)
    (h8 : 0 < form238 x)
    (h9 : 0 < form41 x)
    (h10 : 0 < form39 x)
    (h11 : form890 x ≤ 0)
    (h12 : form1167 x ≤ 0)
    (h13 : 0 ≤ form1764 x)
    (h14 : 0 ≤ form1766 x)
    : False := by
  unfold form944 form866 form717 form620 form615 form522 form463 form375 form238 form41 form39 form890 form1167 form1764 form1766 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 3 * h7 + 2 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 943 would falsify these necessary sign disjuncts. -/
theorem conflict943 (x : Fin 35 → ℝ)
    (h0 : form939 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form689 x)
    (h6 : 0 < form687 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form129 x)
    (h9 : form112 x < 0)
    (h10 : form60 x < 0)
    (h11 : 0 < form41 x)
    (h12 : 0 ≤ form1218 x)
    (h13 : form1220 x ≤ 0)
    (h14 : 0 ≤ form1560 x)
    : False := by
  unfold form939 form731 form729 form719 form717 form689 form687 form522 form129 form112 form60 form41 form1218 form1220 form1560 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 3 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 944 would falsify these necessary sign disjuncts. -/
theorem conflict944 (x : Fin 35 → ℝ)
    (h0 : form939 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form689 x)
    (h3 : 0 < form687 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form519 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form463 x)
    (h9 : form401 x < 0)
    (h10 : form112 x < 0)
    (h11 : form62 x < 0)
    (h12 : form60 x < 0)
    (h13 : 0 < form41 x)
    (h14 : 0 ≤ form1804 x)
    : False := by
  unfold form939 form719 form689 form687 form524 form522 form519 form515 form463 form401 form112 form62 form60 form41 form1804 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 2 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 945 would falsify these necessary sign disjuncts. -/
theorem conflict945 (x : Fin 35 → ℝ)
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
    (h11 : form112 x < 0)
    (h12 : form62 x < 0)
    (h13 : form60 x < 0)
    (h14 : form1129 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form689 form687 form524 form522 form519 form515 form463 form112 form62 form60 form1129 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 946 would falsify these necessary sign disjuncts. -/
theorem conflict946 (x : Fin 35 → ℝ)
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
    (h10 : 0 < form375 x)
    (h11 : 0 < form238 x)
    (h12 : form112 x < 0)
    (h13 : form60 x < 0)
    (h14 : form1082 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form689 form687 form522 form519 form515 form463 form375 form238 form112 form60 form1082 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 947 would falsify these necessary sign disjuncts. -/
theorem conflict947 (x : Fin 35 → ℝ)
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
    (h14 : form1356 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form689 form687 form522 form519 form515 form463 form129 form112 form60 form41 form1356 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 948 would falsify these necessary sign disjuncts. -/
theorem conflict948 (x : Fin 35 → ℝ)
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
    (h11 : form60 x < 0)
    (h12 : form1100 x ≤ 0)
    (h13 : form1380 x ≤ 0)
    (h14 : form1636 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form689 form687 form522 form519 form515 form463 form129 form60 form1100 form1380 form1636 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 949 would falsify these necessary sign disjuncts. -/
theorem conflict949 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form689 x)
    (h5 : 0 < form687 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form238 x)
    (h8 : 0 < form129 x)
    (h9 : form112 x < 0)
    (h10 : form62 x < 0)
    (h11 : form60 x < 0)
    (h12 : 0 < form41 x)
    (h13 : 0 < form39 x)
    (h14 : form1404 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form689 form687 form515 form238 form129 form112 form62 form60 form41 form39 form1404 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 950 would falsify these necessary sign disjuncts. -/
theorem conflict950 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form689 x)
    (h5 : 0 < form687 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form238 x)
    (h8 : 0 < form129 x)
    (h9 : form112 x < 0)
    (h10 : 0 < form41 x)
    (h11 : 0 < form39 x)
    (h12 : form1036 x ≤ 0)
    (h13 : 0 ≤ form1116 x)
    (h14 : form1644 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form689 form687 form515 form238 form129 form112 form41 form39 form1036 form1116 form1644 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 951 would falsify these necessary sign disjuncts. -/
theorem conflict951 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form689 x)
    (h5 : 0 < form687 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form238 x)
    (h8 : 0 < form129 x)
    (h9 : form112 x < 0)
    (h10 : 0 < form41 x)
    (h11 : 0 ≤ form1044 x)
    (h12 : form1076 x ≤ 0)
    (h13 : form1644 x ≤ 0)
    (h14 : 0 ≤ form1764 x)
    : False := by
  unfold form731 form729 form719 form717 form689 form687 form515 form238 form129 form112 form41 form1044 form1076 form1644 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 3 * h4 + 1 * h5 + 3 * h6 + 3 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 2 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 952 would falsify these necessary sign disjuncts. -/
theorem conflict952 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form689 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form510 x)
    (h8 : form112 x < 0)
    (h9 : form62 x < 0)
    (h10 : 0 ≤ form907 x)
    (h11 : form1060 x ≤ 0)
    (h12 : 0 ≤ form1084 x)
    (h13 : form1100 x ≤ 0)
    (h14 : form1644 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form689 form522 form515 form510 form112 form62 form907 form1060 form1084 form1100 form1644 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 953 would falsify these necessary sign disjuncts. -/
theorem conflict953 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form175 x)
    (h6 : form112 x < 0)
    (h7 : form62 x < 0)
    (h8 : 0 < form41 x)
    (h9 : form1065 x ≤ 0)
    (h10 : 0 ≤ form1124 x)
    (h11 : form1191 x ≤ 0)
    (h12 : 0 ≤ form1442 x)
    (h13 : form1497 x ≤ 0)
    (h14 : 0 ≤ form1732 x)
    : False := by
  unfold form731 form729 form719 form717 form524 form175 form112 form62 form41 form1065 form1124 form1191 form1442 form1497 form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 4 * h4 + 2 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 3 * h9 + 3 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 954 would falsify these necessary sign disjuncts. -/
theorem conflict954 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : form112 x < 0)
    (h5 : form78 x < 0)
    (h6 : form61 x < 0)
    (h7 : form60 x < 0)
    (h8 : 0 < form20 x)
    (h9 : 0 < form18 x)
    (h10 : 0 < form11 x)
    (h11 : 0 ≤ form1044 x)
    (h12 : 0 ≤ form1327 x)
    (h13 : form1630 x ≤ 0)
    (h14 : 0 ≤ form1764 x)
    : False := by
  unfold form731 form729 form719 form717 form112 form78 form61 form60 form20 form18 form11 form1044 form1327 form1630 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 2 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 2 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 955 would falsify these necessary sign disjuncts. -/
theorem conflict955 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form717 x)
    (h3 : 0 < form689 x)
    (h4 : 0 < form687 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form238 x)
    (h8 : 0 < form39 x)
    (h9 : 0 ≤ form1297 x)
    (h10 : 0 ≤ form1497 x)
    (h11 : form1630 x ≤ 0)
    (h12 : form1644 x ≤ 0)
    (h13 : form1658 x ≤ 0)
    (h14 : 0 ≤ form1764 x)
    : False := by
  unfold form731 form729 form717 form689 form687 form522 form515 form238 form39 form1297 form1497 form1630 form1644 form1658 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 3 * h6 + 3 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 956 would falsify these necessary sign disjuncts. -/
theorem conflict956 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form515 x)
    (h5 : form401 x < 0)
    (h6 : 0 < form238 x)
    (h7 : form112 x < 0)
    (h8 : 0 ≤ form894 x)
    (h9 : form1028 x ≤ 0)
    (h10 : 0 ≤ form1084 x)
    (h11 : 0 ≤ form1313 x)
    (h12 : form1418 x ≤ 0)
    (h13 : 0 ≤ form1584 x)
    (h14 : form1644 x ≤ 0)
    : False := by
  unfold form731 form729 form524 form522 form515 form401 form238 form112 form894 form1028 form1084 form1313 form1418 form1584 form1644 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 3 * h5 + 1 * h6 + 3 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 957 would falsify these necessary sign disjuncts. -/
theorem conflict957 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form689 x)
    (h2 : 0 < form687 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form519 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form463 x)
    (h8 : form401 x < 0)
    (h9 : 0 < form238 x)
    (h10 : form112 x < 0)
    (h11 : form62 x < 0)
    (h12 : form60 x < 0)
    (h13 : 0 < form41 x)
    (h14 : 0 ≤ form1812 x)
    : False := by
  unfold form719 form689 form687 form524 form522 form519 form515 form463 form401 form238 form112 form62 form60 form41 form1812 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 2 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 958 would falsify these necessary sign disjuncts. -/
theorem conflict958 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form689 x)
    (h2 : 0 < form687 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form519 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form375 x)
    (h8 : 0 < form238 x)
    (h9 : form112 x < 0)
    (h10 : form62 x < 0)
    (h11 : form60 x < 0)
    (h12 : 0 < form41 x)
    (h13 : 0 < form39 x)
    (h14 : form1104 x ≤ 0)
    : False := by
  unfold form719 form689 form687 form524 form522 form519 form515 form375 form238 form112 form62 form60 form41 form39 form1104 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 959 would falsify these necessary sign disjuncts. -/
theorem conflict959 (x : Fin 35 → ℝ)
    (h0 : 0 < form689 x)
    (h1 : 0 < form687 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form519 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form463 x)
    (h7 : 0 < form375 x)
    (h8 : 0 < form238 x)
    (h9 : form112 x < 0)
    (h10 : form62 x < 0)
    (h11 : form60 x < 0)
    (h12 : 0 < form41 x)
    (h13 : 0 < form39 x)
    (h14 : form1080 x ≤ 0)
    : False := by
  unfold form689 form687 form524 form522 form519 form515 form463 form375 form238 form112 form62 form60 form41 form39 form1080 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 960 would falsify these necessary sign disjuncts. -/
theorem conflict960 (x : Fin 35 → ℝ)
    (h0 : form1753 x < 0)
    (h1 : 0 < form1101 x)
    (h2 : form1044 x < 0)
    (h3 : form1020 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form238 x)
    (h9 : 0 < form41 x)
    (h10 : 0 < form39 x)
    (h11 : form890 x ≤ 0)
    (h12 : 0 ≤ form1194 x)
    (h13 : 0 ≤ form1497 x)
    (h14 : form1630 x ≤ 0)
    (h15 : 0 ≤ form1764 x)
    : False := by
  unfold form1753 form1101 form1044 form1020 form731 form729 form717 form515 form238 form41 form39 form890 form1194 form1497 form1630 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 2 * h8 + 3 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 1 * h13 + 1 * h14 + 2 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 961 would falsify these necessary sign disjuncts. -/
theorem conflict961 (x : Fin 35 → ℝ)
    (h0 : form1740 x < 0)
    (h1 : 0 < form1657 x)
    (h2 : 0 < form1656 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form238 x)
    (h9 : 0 < form39 x)
    (h10 : 0 ≤ form1044 x)
    (h11 : 0 ≤ form1497 x)
    (h12 : form1630 x ≤ 0)
    (h13 : form1644 x ≤ 0)
    (h14 : form1658 x ≤ 0)
    (h15 : 0 ≤ form1733 x)
    : False := by
  unfold form1740 form1657 form1656 form731 form729 form717 form522 form515 form238 form39 form1044 form1497 form1630 form1644 form1658 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 3 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 4 * h7 + 4 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 3 * h13 + 3 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 962 would falsify these necessary sign disjuncts. -/
theorem conflict962 (x : Fin 35 → ℝ)
    (h0 : form1740 x < 0)
    (h1 : 0 < form1154 x)
    (h2 : 0 < form1101 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form689 x)
    (h5 : 0 < form687 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form463 x)
    (h8 : 0 < form238 x)
    (h9 : 0 < form129 x)
    (h10 : 0 < form41 x)
    (h11 : 0 < form39 x)
    (h12 : form890 x ≤ 0)
    (h13 : form1044 x ≤ 0)
    (h14 : form1204 x ≤ 0)
    (h15 : 0 ≤ form1452 x)
    : False := by
  unfold form1740 form1154 form1101 form719 form689 form687 form515 form463 form238 form129 form41 form39 form890 form1044 form1204 form1452 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 3 * h6 + 1 * h7 + 3 * h8 + 1 * h9 + 3 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 963 would falsify these necessary sign disjuncts. -/
theorem conflict963 (x : Fin 35 → ℝ)
    (h0 : form1740 x < 0)
    (h1 : form1065 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form155 x)
    (h9 : form112 x < 0)
    (h10 : 0 < form41 x)
    (h11 : form1028 x ≤ 0)
    (h12 : form1066 x ≤ 0)
    (h13 : 0 ≤ form1084 x)
    (h14 : form1167 x ≤ 0)
    (h15 : 0 ≤ form1313 x)
    : False := by
  unfold form1740 form1065 form1013 form731 form729 form719 form717 form522 form155 form112 form41 form1028 form1066 form1084 form1167 form1313 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 4 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 2 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 964 would falsify these necessary sign disjuncts. -/
theorem conflict964 (x : Fin 35 → ℝ)
    (h0 : form1740 x < 0)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form689 x)
    (h8 : 0 < form687 x)
    (h9 : 0 < form522 x)
    (h10 : 0 < form515 x)
    (h11 : 0 < form238 x)
    (h12 : 0 < form41 x)
    (h13 : 0 ≤ form1092 x)
    (h14 : form1212 x ≤ 0)
    (h15 : 0 ≤ form1733 x)
    : False := by
  unfold form1740 form1020 form1013 form731 form729 form719 form717 form689 form687 form522 form515 form238 form41 form1092 form1212 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 965 would falsify these necessary sign disjuncts. -/
theorem conflict965 (x : Fin 35 → ℝ)
    (h0 : form1714 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form734 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form689 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form515 x)
    (h9 : form401 x < 0)
    (h10 : 0 < form238 x)
    (h11 : form60 x < 0)
    (h12 : 0 < form41 x)
    (h13 : form1084 x ≤ 0)
    (h14 : 0 ≤ form1124 x)
    (h15 : 0 ≤ form1442 x)
    : False := by
  unfold form1714 form1013 form734 form731 form719 form689 form524 form522 form515 form401 form238 form60 form41 form1084 form1124 form1442 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 2 * h7 + 3 * h8 + 1 * h9 + 3 * h10 + 1 * h11 + 2 * h12 + 3 * h13 + 3 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 966 would falsify these necessary sign disjuncts. -/
theorem conflict966 (x : Fin 35 → ℝ)
    (h0 : form1714 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form734 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form689 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form515 x)
    (h9 : form401 x < 0)
    (h10 : 0 < form238 x)
    (h11 : 0 < form41 x)
    (h12 : form1084 x ≤ 0)
    (h13 : 0 ≤ form1124 x)
    (h14 : 0 ≤ form1442 x)
    (h15 : form1644 x ≤ 0)
    : False := by
  unfold form1714 form1013 form734 form731 form719 form689 form524 form522 form515 form401 form238 form41 form1084 form1124 form1442 form1644 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 2 * h6 + 2 * h7 + 4 * h8 + 1 * h9 + 4 * h10 + 2 * h11 + 3 * h12 + 3 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 967 would falsify these necessary sign disjuncts. -/
theorem conflict967 (x : Fin 35 → ℝ)
    (h0 : form1700 x < 0)
    (h1 : 0 < form1520 x)
    (h2 : form1020 x < 0)
    (h3 : 0 < form1013 x)
    (h4 : form807 x < 0)
    (h5 : 0 < form731 x)
    (h6 : 0 < form729 x)
    (h7 : 0 < form717 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form515 x)
    (h10 : 0 < form238 x)
    (h11 : form60 x < 0)
    (h12 : form1100 x ≤ 0)
    (h13 : form1159 x ≤ 0)
    (h14 : form1226 x ≤ 0)
    (h15 : 0 ≤ form1313 x)
    : False := by
  unfold form1700 form1520 form1020 form1013 form807 form731 form729 form717 form522 form515 form238 form60 form1100 form1159 form1226 form1313 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 6 * h3 + 2 * h4 + 2 * h5 + 2 * h6 + 1 * h7 + 4 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 2 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 968 would falsify these necessary sign disjuncts. -/
theorem conflict968 (x : Fin 35 → ℝ)
    (h0 : form1700 x < 0)
    (h1 : 0 < form1316 x)
    (h2 : 0 < form1084 x)
    (h3 : form1060 x < 0)
    (h4 : form1020 x < 0)
    (h5 : 0 < form1013 x)
    (h6 : 0 < form731 x)
    (h7 : 0 < form729 x)
    (h8 : 0 < form719 x)
    (h9 : 0 < form717 x)
    (h10 : 0 < form515 x)
    (h11 : 0 < form129 x)
    (h12 : form112 x < 0)
    (h13 : 0 < form41 x)
    (h14 : form1065 x ≤ 0)
    (h15 : form1100 x ≤ 0)
    : False := by
  unfold form1700 form1316 form1084 form1060 form1020 form1013 form731 form729 form719 form717 form515 form129 form112 form41 form1065 form1100 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 1 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 969 would falsify these necessary sign disjuncts. -/
theorem conflict969 (x : Fin 35 → ℝ)
    (h0 : form1700 x < 0)
    (h1 : form1100 x < 0)
    (h2 : 0 < form1084 x)
    (h3 : form1020 x < 0)
    (h4 : 0 < form1013 x)
    (h5 : 0 < form731 x)
    (h6 : 0 < form729 x)
    (h7 : 0 < form719 x)
    (h8 : 0 < form717 x)
    (h9 : 0 < form522 x)
    (h10 : 0 < form515 x)
    (h11 : 0 < form129 x)
    (h12 : form112 x < 0)
    (h13 : 0 < form41 x)
    (h14 : form1060 x ≤ 0)
    (h15 : 0 ≤ form1321 x)
    : False := by
  unfold form1700 form1100 form1084 form1020 form1013 form731 form729 form719 form717 form522 form515 form129 form112 form41 form1060 form1321 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 2 * h6 + 2 * h7 + 2 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 1 * h13 + 2 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 970 would falsify these necessary sign disjuncts. -/
theorem conflict970 (x : Fin 35 → ℝ)
    (h0 : form1700 x < 0)
    (h1 : 0 < form1065 x)
    (h2 : form1061 x < 0)
    (h3 : form1020 x < 0)
    (h4 : 0 < form1013 x)
    (h5 : form892 x < 0)
    (h6 : 0 < form731 x)
    (h7 : 0 < form729 x)
    (h8 : 0 < form717 x)
    (h9 : 0 < form522 x)
    (h10 : 0 < form504 x)
    (h11 : form401 x < 0)
    (h12 : form60 x < 0)
    (h13 : 0 < form41 x)
    (h14 : form1060 x ≤ 0)
    (h15 : 0 ≤ form1450 x)
    : False := by
  unfold form1700 form1065 form1061 form1020 form1013 form892 form731 form729 form717 form522 form504 form401 form60 form41 form1060 form1450 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 2 * h3 + 4 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 4 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 2 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 971 would falsify these necessary sign disjuncts. -/
theorem conflict971 (x : Fin 35 → ℝ)
    (h0 : form1700 x < 0)
    (h1 : 0 < form1065 x)
    (h2 : form1061 x < 0)
    (h3 : form1020 x < 0)
    (h4 : 0 < form1013 x)
    (h5 : form892 x < 0)
    (h6 : 0 < form731 x)
    (h7 : 0 < form729 x)
    (h8 : 0 < form717 x)
    (h9 : 0 < form522 x)
    (h10 : 0 < form504 x)
    (h11 : form401 x < 0)
    (h12 : form60 x < 0)
    (h13 : 0 < form41 x)
    (h14 : form1060 x ≤ 0)
    (h15 : 0 ≤ form1529 x)
    : False := by
  unfold form1700 form1065 form1061 form1020 form1013 form892 form731 form729 form717 form522 form504 form401 form60 form41 form1060 form1529 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 2 * h3 + 4 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 4 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 972 would falsify these necessary sign disjuncts. -/
theorem conflict972 (x : Fin 35 → ℝ)
    (h0 : form1700 x < 0)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form129 x)
    (h10 : form112 x < 0)
    (h11 : 0 < form41 x)
    (h12 : form1028 x ≤ 0)
    (h13 : form1060 x ≤ 0)
    (h14 : 0 ≤ form1084 x)
    (h15 : 0 ≤ form1321 x)
    : False := by
  unfold form1700 form1020 form1013 form731 form729 form719 form717 form522 form515 form129 form112 form41 form1028 form1060 form1084 form1321 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 4 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 2 * h6 + 3 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 2 * h11 + 1 * h12 + 2 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 973 would falsify these necessary sign disjuncts. -/
theorem conflict973 (x : Fin 35 → ℝ)
    (h0 : form1700 x < 0)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form687 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form463 x)
    (h10 : form401 x < 0)
    (h11 : 0 < form238 x)
    (h12 : form60 x < 0)
    (h13 : 0 ≤ form1154 x)
    (h14 : form1226 x ≤ 0)
    (h15 : 0 ≤ form1313 x)
    : False := by
  unfold form1700 form1020 form1013 form731 form729 form717 form687 form522 form515 form463 form401 form238 form60 form1154 form1226 form1313 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 6 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 4 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 1 * h13 + 2 * h14 + 2 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 974 would falsify these necessary sign disjuncts. -/
theorem conflict974 (x : Fin 35 → ℝ)
    (h0 : 0 < form1656 x)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form41 x)
    (h9 : form1100 x ≤ 0)
    (h10 : 0 ≤ form1210 x)
    (h11 : form1212 x ≤ 0)
    (h12 : 0 ≤ form1234 x)
    (h13 : form1257 x ≤ 0)
    (h14 : form1263 x ≤ 0)
    (h15 : 0 ≤ form1497 x)
    : False := by
  unfold form1656 form1020 form1013 form731 form729 form719 form717 form522 form41 form1100 form1210 form1212 form1234 form1257 form1263 form1497 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 4 * h1 + 6 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 1 * h6 + 2 * h7 + 2 * h8 + 2 * h9 + 2 * h10 + 2 * h11 + 2 * h12 + 1 * h13 + 2 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 975 would falsify these necessary sign disjuncts. -/
theorem conflict975 (x : Fin 35 → ℝ)
    (h0 : form1630 x < 0)
    (h1 : 0 < form1101 x)
    (h2 : form1061 x < 0)
    (h3 : 0 < form719 x)
    (h4 : 0 < form515 x)
    (h5 : 0 < form504 x)
    (h6 : 0 < form463 x)
    (h7 : 0 < form238 x)
    (h8 : 0 < form129 x)
    (h9 : 0 < form41 x)
    (h10 : form890 x ≤ 0)
    (h11 : 0 ≤ form1060 x)
    (h12 : form1084 x ≤ 0)
    (h13 : 0 ≤ form1384 x)
    (h14 : 0 ≤ form1497 x)
    (h15 : 0 ≤ form1764 x)
    : False := by
  unfold form1630 form1101 form1061 form719 form515 form504 form463 form238 form129 form41 form890 form1060 form1084 form1384 form1497 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 2 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 976 would falsify these necessary sign disjuncts. -/
theorem conflict976 (x : Fin 35 → ℝ)
    (h0 : form1497 x < 0)
    (h1 : 0 < form1029 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form687 x)
    (h7 : 0 < form524 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form515 x)
    (h10 : 0 < form510 x)
    (h11 : 0 < form463 x)
    (h12 : form1028 x ≤ 0)
    (h13 : form1065 x ≤ 0)
    (h14 : form1212 x ≤ 0)
    (h15 : 0 ≤ form1631 x)
    : False := by
  unfold form1497 form1029 form731 form729 form719 form717 form687 form524 form522 form515 form510 form463 form1028 form1065 form1212 form1631 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 977 would falsify these necessary sign disjuncts. -/
theorem conflict977 (x : Fin 35 → ℝ)
    (h0 : 0 < form1496 x)
    (h1 : form943 x < 0)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form687 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form463 x)
    (h7 : 0 < form238 x)
    (h8 : 0 < form41 x)
    (h9 : 0 ≤ form1292 x)
    (h10 : form1368 x ≤ 0)
    (h11 : 0 ≤ form1497 x)
    (h12 : form1658 x ≤ 0)
    (h13 : form1752 x ≤ 0)
    (h14 : 0 ≤ form1757 x)
    (h15 : 0 ≤ form1764 x)
    : False := by
  unfold form1496 form943 form719 form717 form687 form515 form463 form238 form41 form1292 form1368 form1497 form1658 form1752 form1757 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 3 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 2 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 978 would falsify these necessary sign disjuncts. -/
theorem conflict978 (x : Fin 35 → ℝ)
    (h0 : 0 < form1473 x)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form463 x)
    (h6 : 0 < form357 x)
    (h7 : 0 < form129 x)
    (h8 : form62 x < 0)
    (h9 : 0 < form41 x)
    (h10 : 0 ≤ form1044 x)
    (h11 : form1065 x ≤ 0)
    (h12 : form1100 x ≤ 0)
    (h13 : form1167 x ≤ 0)
    (h14 : form1212 x ≤ 0)
    (h15 : form1234 x ≤ 0)
    : False := by
  unfold form1473 form1020 form1013 form731 form729 form463 form357 form129 form62 form41 form1044 form1065 form1100 form1167 form1212 form1234 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 979 would falsify these necessary sign disjuncts. -/
theorem conflict979 (x : Fin 35 → ℝ)
    (h0 : form1344 x < 0)
    (h1 : form1061 x < 0)
    (h2 : form1020 x < 0)
    (h3 : 0 < form1013 x)
    (h4 : form892 x < 0)
    (h5 : 0 < form719 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form519 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form504 x)
    (h10 : 0 < form41 x)
    (h11 : 0 ≤ form1060 x)
    (h12 : form1292 x ≤ 0)
    (h13 : 0 ≤ form1313 x)
    (h14 : 0 ≤ form1497 x)
    (h15 : form1740 x ≤ 0)
    : False := by
  unfold form1344 form1061 form1020 form1013 form892 form719 form522 form519 form515 form504 form41 form1060 form1292 form1313 form1497 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 2 * h2 + 4 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 980 would falsify these necessary sign disjuncts. -/
theorem conflict980 (x : Fin 35 → ℝ)
    (h0 : form1344 x < 0)
    (h1 : form1061 x < 0)
    (h2 : form1020 x < 0)
    (h3 : 0 < form1013 x)
    (h4 : form892 x < 0)
    (h5 : 0 < form719 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form504 x)
    (h8 : 0 < form41 x)
    (h9 : 0 ≤ form1060 x)
    (h10 : form1212 x ≤ 0)
    (h11 : 0 ≤ form1234 x)
    (h12 : 0 ≤ form1313 x)
    (h13 : form1384 x ≤ 0)
    (h14 : 0 ≤ form1497 x)
    (h15 : form1740 x ≤ 0)
    : False := by
  unfold form1344 form1061 form1020 form1013 form892 form719 form522 form504 form41 form1060 form1212 form1234 form1313 form1384 form1497 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 4 * h2 + 6 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 981 would falsify these necessary sign disjuncts. -/
theorem conflict981 (x : Fin 35 → ℝ)
    (h0 : form1344 x < 0)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form689 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form41 x)
    (h7 : 0 ≤ form1044 x)
    (h8 : form1092 x ≤ 0)
    (h9 : form1100 x ≤ 0)
    (h10 : 0 ≤ form1154 x)
    (h11 : form1212 x ≤ 0)
    (h12 : 0 ≤ form1234 x)
    (h13 : 0 ≤ form1313 x)
    (h14 : form1502 x ≤ 0)
    (h15 : form1740 x ≤ 0)
    : False := by
  unfold form1344 form1020 form1013 form719 form689 form522 form41 form1044 form1092 form1100 form1154 form1212 form1234 form1313 form1502 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 8 * h1 + 10 * h2 + 4 * h3 + 2 * h4 + 1 * h5 + 4 * h6 + 2 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 3 * h11 + 3 * h12 + 1 * h13 + 1 * h14 + 2 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 982 would falsify these necessary sign disjuncts. -/
theorem conflict982 (x : Fin 35 → ℝ)
    (h0 : 0 < form1296 x)
    (h1 : form1020 x < 0)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form620 x)
    (h5 : 0 < form615 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form375 x)
    (h8 : 0 < form238 x)
    (h9 : form112 x < 0)
    (h10 : form60 x < 0)
    (h11 : 0 < form41 x)
    (h12 : 0 < form39 x)
    (h13 : form890 x ≤ 0)
    (h14 : form1060 x ≤ 0)
    (h15 : 0 ≤ form1764 x)
    : False := by
  unfold form1296 form1020 form719 form717 form620 form615 form515 form375 form238 form112 form60 form41 form39 form890 form1060 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 2 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 983 would falsify these necessary sign disjuncts. -/
theorem conflict983 (x : Fin 35 → ℝ)
    (h0 : form1226 x < 0)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form689 x)
    (h8 : 0 < form687 x)
    (h9 : 0 < form522 x)
    (h10 : 0 < form515 x)
    (h11 : 0 < form238 x)
    (h12 : form60 x < 0)
    (h13 : form1204 x ≤ 0)
    (h14 : 0 ≤ form1313 x)
    (h15 : form1740 x ≤ 0)
    : False := by
  unfold form1226 form1020 form1013 form731 form729 form719 form717 form689 form687 form522 form515 form238 form60 form1204 form1313 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 10 * h2 + 3 * h3 + 3 * h4 + 1 * h5 + 3 * h6 + 1 * h7 + 3 * h8 + 7 * h9 + 2 * h10 + 2 * h11 + 6 * h12 + 1 * h13 + 3 * h14 + 2 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 984 would falsify these necessary sign disjuncts. -/
theorem conflict984 (x : Fin 35 → ℝ)
    (h0 : form1226 x < 0)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form689 x)
    (h8 : 0 < form687 x)
    (h9 : 0 < form522 x)
    (h10 : 0 < form515 x)
    (h11 : 0 < form238 x)
    (h12 : form60 x < 0)
    (h13 : form1220 x ≤ 0)
    (h14 : 0 ≤ form1313 x)
    (h15 : form1740 x ≤ 0)
    : False := by
  unfold form1226 form1020 form1013 form731 form729 form719 form717 form689 form687 form522 form515 form238 form60 form1220 form1313 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 8 * h2 + 3 * h3 + 3 * h4 + 1 * h5 + 3 * h6 + 1 * h7 + 3 * h8 + 6 * h9 + 2 * h10 + 2 * h11 + 6 * h12 + 1 * h13 + 3 * h14 + 2 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 985 would falsify these necessary sign disjuncts. -/
theorem conflict985 (x : Fin 35 → ℝ)
    (h0 : form1226 x < 0)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form687 x)
    (h8 : 0 < form522 x)
    (h9 : form61 x < 0)
    (h10 : form60 x < 0)
    (h11 : 0 ≤ form1044 x)
    (h12 : form1092 x ≤ 0)
    (h13 : form1220 x ≤ 0)
    (h14 : 0 ≤ form1313 x)
    (h15 : form1740 x ≤ 0)
    : False := by
  unfold form1226 form1020 form1013 form731 form729 form719 form717 form687 form522 form61 form60 form1044 form1092 form1220 form1313 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 8 * h2 + 3 * h3 + 3 * h4 + 1 * h5 + 3 * h6 + 3 * h7 + 6 * h8 + 1 * h9 + 6 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 3 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 986 would falsify these necessary sign disjuncts. -/
theorem conflict986 (x : Fin 35 → ℝ)
    (h0 : form1212 x < 0)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : form807 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form719 x)
    (h7 : 0 < form717 x)
    (h8 : 0 < form689 x)
    (h9 : 0 < form687 x)
    (h10 : 0 < form522 x)
    (h11 : form60 x < 0)
    (h12 : form1226 x ≤ 0)
    (h13 : 0 ≤ form1313 x)
    (h14 : 0 ≤ form1384 x)
    (h15 : 0 ≤ form1630 x)
    : False := by
  unfold form1212 form1020 form1013 form807 form731 form729 form719 form717 form689 form687 form522 form60 form1226 form1313 form1384 form1630 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 6 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 4 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 987 would falsify these necessary sign disjuncts. -/
theorem conflict987 (x : Fin 35 → ℝ)
    (h0 : form1191 x < 0)
    (h1 : 0 < form1029 x)
    (h2 : form1020 x < 0)
    (h3 : 0 < form1013 x)
    (h4 : form892 x < 0)
    (h5 : 0 < form731 x)
    (h6 : 0 < form729 x)
    (h7 : 0 < form717 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form463 x)
    (h10 : form401 x < 0)
    (h11 : form62 x < 0)
    (h12 : 0 < form41 x)
    (h13 : form1028 x ≤ 0)
    (h14 : form1188 x ≤ 0)
    (h15 : 0 ≤ form1313 x)
    : False := by
  unfold form1191 form1029 form1020 form1013 form892 form731 form729 form717 form522 form463 form401 form62 form41 form1028 form1188 form1313 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 6 * h2 + 8 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 4 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 3 * h12 + 1 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 988 would falsify these necessary sign disjuncts. -/
theorem conflict988 (x : Fin 35 → ℝ)
    (h0 : form1191 x < 0)
    (h1 : form1024 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form689 x)
    (h7 : 0 < form463 x)
    (h8 : 0 < form129 x)
    (h9 : form112 x < 0)
    (h10 : form62 x < 0)
    (h11 : 0 < form41 x)
    (h12 : 0 ≤ form1092 x)
    (h13 : form1100 x ≤ 0)
    (h14 : form1188 x ≤ 0)
    (h15 : 0 ≤ form1644 x)
    : False := by
  unfold form1191 form1024 form731 form729 form719 form717 form689 form463 form129 form112 form62 form41 form1092 form1100 form1188 form1644 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 989 would falsify these necessary sign disjuncts. -/
theorem conflict989 (x : Fin 35 → ℝ)
    (h0 : 0 < form1185 x)
    (h1 : form1064 x < 0)
    (h2 : 0 < form729 x)
    (h3 : 0 < form680 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form519 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form463 x)
    (h9 : form401 x < 0)
    (h10 : 0 < form249 x)
    (h11 : form112 x < 0)
    (h12 : form97 x < 0)
    (h13 : 0 < form39 x)
    (h14 : form1068 x ≤ 0)
    (h15 : form1212 x ≤ 0)
    : False := by
  unfold form1185 form1064 form729 form680 form524 form522 form519 form515 form463 form401 form249 form112 form97 form39 form1068 form1212 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 2 * h2 + 2 * h3 + 5 * h4 + 8 * h5 + 4 * h6 + 2 * h7 + 5 * h8 + 3 * h9 + 2 * h10 + 3 * h11 + 2 * h12 + 1 * h13 + 2 * h14 + 3 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 990 would falsify these necessary sign disjuncts. -/
theorem conflict990 (x : Fin 35 → ℝ)
    (h0 : 0 < form1184 x)
    (h1 : form1062 x < 0)
    (h2 : form1020 x < 0)
    (h3 : 0 < form1013 x)
    (h4 : form892 x < 0)
    (h5 : 0 < form731 x)
    (h6 : 0 < form729 x)
    (h7 : form401 x < 0)
    (h8 : 0 < form375 x)
    (h9 : 0 < form129 x)
    (h10 : form112 x < 0)
    (h11 : form93 x < 0)
    (h12 : form62 x < 0)
    (h13 : 0 < form41 x)
    (h14 : form1068 x ≤ 0)
    (h15 : 0 ≤ form1380 x)
    : False := by
  unfold form1184 form1062 form1020 form1013 form892 form731 form729 form401 form375 form129 form112 form93 form62 form41 form1068 form1380 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 4 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 3 * h12 + 3 * h13 + 1 * h14 + 2 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 991 would falsify these necessary sign disjuncts. -/
theorem conflict991 (x : Fin 35 → ℝ)
    (h0 : form1112 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form689 x)
    (h3 : 0 < form687 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form519 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form463 x)
    (h9 : 0 < form375 x)
    (h10 : 0 < form238 x)
    (h11 : form112 x < 0)
    (h12 : form62 x < 0)
    (h13 : form60 x < 0)
    (h14 : 0 < form41 x)
    (h15 : 0 < form39 x)
    : False := by
  unfold form1112 form719 form689 form687 form524 form522 form519 form515 form463 form375 form238 form112 form62 form60 form41 form39 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 2 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 992 would falsify these necessary sign disjuncts. -/
theorem conflict992 (x : Fin 35 → ℝ)
    (h0 : form1109 x < 0)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : form892 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form504 x)
    (h9 : 0 < form463 x)
    (h10 : form401 x < 0)
    (h11 : form78 x < 0)
    (h12 : form62 x < 0)
    (h13 : form60 x < 0)
    (h14 : 0 ≤ form1028 x)
    (h15 : 0 ≤ form1313 x)
    : False := by
  unfold form1109 form1020 form1013 form892 form731 form729 form717 form522 form504 form463 form401 form78 form62 form60 form1028 form1313 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 993 would falsify these necessary sign disjuncts. -/
theorem conflict993 (x : Fin 35 → ℝ)
    (h0 : 0 < form1101 x)
    (h1 : form1060 x < 0)
    (h2 : form793 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form515 x)
    (h8 : form60 x < 0)
    (h9 : 0 < form41 x)
    (h10 : form890 x ≤ 0)
    (h11 : form1044 x ≤ 0)
    (h12 : 0 ≤ form1065 x)
    (h13 : 0 ≤ form1194 x)
    (h14 : 0 ≤ form1383 x)
    (h15 : 0 ≤ form1764 x)
    : False := by
  unfold form1101 form1060 form793 form731 form729 form717 form522 form515 form60 form41 form890 form1044 form1065 form1194 form1383 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 3 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 2 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 994 would falsify these necessary sign disjuncts. -/
theorem conflict994 (x : Fin 35 → ℝ)
    (h0 : 0 < form1101 x)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : form892 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form719 x)
    (h7 : 0 < form717 x)
    (h8 : 0 < form689 x)
    (h9 : 0 < form687 x)
    (h10 : 0 < form522 x)
    (h11 : 0 < form41 x)
    (h12 : form1044 x ≤ 0)
    (h13 : form1204 x ≤ 0)
    (h14 : 0 ≤ form1218 x)
    (h15 : 0 ≤ form1308 x)
    : False := by
  unfold form1101 form1020 form1013 form892 form731 form729 form719 form717 form689 form687 form522 form41 form1044 form1204 form1218 form1308 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 2 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 2 * h9 + 2 * h10 + 2 * h11 + 2 * h12 + 1 * h13 + 2 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 995 would falsify these necessary sign disjuncts. -/
theorem conflict995 (x : Fin 35 → ℝ)
    (h0 : 0 < form1101 x)
    (h1 : form807 x < 0)
    (h2 : 0 < form719 x)
    (h3 : 0 < form689 x)
    (h4 : 0 < form522 x)
    (h5 : form112 x < 0)
    (h6 : 0 < form39 x)
    (h7 : form890 x ≤ 0)
    (h8 : form1044 x ≤ 0)
    (h9 : 0 ≤ form1092 x)
    (h10 : form1100 x ≤ 0)
    (h11 : 0 ≤ form1234 x)
    (h12 : form1263 x ≤ 0)
    (h13 : 0 ≤ form1313 x)
    (h14 : 0 ≤ form1497 x)
    (h15 : 0 ≤ form1740 x)
    : False := by
  unfold form1101 form807 form719 form689 form522 form112 form39 form890 form1044 form1092 form1100 form1234 form1263 form1313 form1497 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 996 would falsify these necessary sign disjuncts. -/
theorem conflict996 (x : Fin 35 → ℝ)
    (h0 : 0 < form1101 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form689 x)
    (h6 : 0 < form687 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form41 x)
    (h9 : 0 < form39 x)
    (h10 : form890 x ≤ 0)
    (h11 : form1044 x ≤ 0)
    (h12 : form1100 x ≤ 0)
    (h13 : 0 ≤ form1234 x)
    (h14 : 0 ≤ form1313 x)
    (h15 : form1502 x ≤ 0)
    : False := by
  unfold form1101 form731 form729 form719 form717 form689 form687 form522 form41 form39 form890 form1044 form1100 form1234 form1313 form1502 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 2 * h11 + 1 * h12 + 2 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 997 would falsify these necessary sign disjuncts. -/
theorem conflict997 (x : Fin 35 → ℝ)
    (h0 : 0 < form1101 x)
    (h1 : 0 < form719 x)
    (h2 : 0 < form689 x)
    (h3 : 0 < form515 x)
    (h4 : 0 < form238 x)
    (h5 : form112 x < 0)
    (h6 : 0 < form41 x)
    (h7 : 0 < form39 x)
    (h8 : form890 x ≤ 0)
    (h9 : 0 ≤ form1468 x)
    (h10 : 0 ≤ form1497 x)
    (h11 : 0 ≤ form1542 x)
    (h12 : form1630 x ≤ 0)
    (h13 : form1644 x ≤ 0)
    (h14 : form1752 x ≤ 0)
    (h15 : 0 ≤ form1764 x)
    : False := by
  unfold form1101 form719 form689 form515 form238 form112 form41 form39 form890 form1468 form1497 form1542 form1630 form1644 form1752 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 4 * h2 + 8 * h3 + 8 * h4 + 5 * h5 + 3 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 1 * h13 + 1 * h14 + 5 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 998 would falsify these necessary sign disjuncts. -/
theorem conflict998 (x : Fin 35 → ℝ)
    (h0 : form1100 x < 0)
    (h1 : form1065 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form687 x)
    (h8 : 0 < form524 x)
    (h9 : 0 < form522 x)
    (h10 : form401 x < 0)
    (h11 : form62 x < 0)
    (h12 : form60 x < 0)
    (h13 : 0 ≤ form1066 x)
    (h14 : 0 ≤ form1313 x)
    (h15 : form1636 x ≤ 0)
    : False := by
  unfold form1100 form1065 form1013 form731 form729 form719 form717 form687 form524 form522 form401 form62 form60 form1066 form1313 form1636 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 2 * h9 + 1 * h10 + 2 * h11 + 2 * h12 + 1 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 999 would falsify these necessary sign disjuncts. -/
theorem conflict999 (x : Fin 35 → ℝ)
    (h0 : 0 < form1069 x)
    (h1 : 0 < form1065 x)
    (h2 : form892 x < 0)
    (h3 : form793 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form129 x)
    (h10 : form60 x < 0)
    (h11 : form1060 x ≤ 0)
    (h12 : form1068 x ≤ 0)
    (h13 : 0 ≤ form1194 x)
    (h14 : 0 ≤ form1550 x)
    (h15 : form1574 x ≤ 0)
    : False := by
  unfold form1069 form1065 form892 form793 form731 form729 form717 form522 form515 form129 form60 form1060 form1068 form1194 form1550 form1574 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 5 * h1 + 1 * h2 + 4 * h3 + 5 * h4 + 5 * h5 + 5 * h6 + 6 * h7 + 1 * h8 + 1 * h9 + 5 * h10 + 5 * h11 + 1 * h12 + 4 * h13 + 2 * h14 + 2 * h15
  exact (lt_irrefl _ impossible)

#print axioms conflict999
end E827Upper.Hard34352390144
