module

public import Proof.HardForms34352390144
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace E827Upper.Hard34352390144
set_option maxHeartbeats 0
set_option maxRecDepth 20000

/-- Falsifying clause 1100 would falsify these necessary sign disjuncts. -/
theorem conflict1100 (x : Fin 35 → ℝ)
    (h0 : 0 < form1029 x)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : form892 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form719 x)
    (h7 : 0 < form717 x)
    (h8 : 0 < form689 x)
    (h9 : 0 < form522 x)
    (h10 : 0 < form515 x)
    (h11 : 0 < form110 x)
    (h12 : form1028 x ≤ 0)
    (h13 : form1060 x ≤ 0)
    (h14 : form1292 x ≤ 0)
    (h15 : 0 ≤ form1384 x)
    (h16 : form1740 x ≤ 0)
    : False := by
  unfold form1029 form1020 form1013 form892 form731 form729 form719 form717 form689 form522 form515 form110 form1028 form1060 form1292 form1384 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 2 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1101 would falsify these necessary sign disjuncts. -/
theorem conflict1101 (x : Fin 35 → ℝ)
    (h0 : 0 < form1029 x)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : form892 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form687 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form515 x)
    (h10 : 0 < form463 x)
    (h11 : form401 x < 0)
    (h12 : 0 < form238 x)
    (h13 : form60 x < 0)
    (h14 : 0 < form41 x)
    (h15 : 0 ≤ form1542 x)
    (h16 : form1740 x ≤ 0)
    : False := by
  unfold form1029 form1020 form1013 form892 form731 form729 form717 form687 form522 form515 form463 form401 form238 form60 form41 form1542 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 4 * h1 + 4 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 3 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 2 * h13 + 2 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1102 would falsify these necessary sign disjuncts. -/
theorem conflict1102 (x : Fin 35 → ℝ)
    (h0 : 0 < form1029 x)
    (h1 : 0 < form1013 x)
    (h2 : form892 x < 0)
    (h3 : form807 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form687 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form515 x)
    (h10 : form60 x < 0)
    (h11 : form1028 x ≤ 0)
    (h12 : 0 ≤ form1194 x)
    (h13 : 0 ≤ form1228 x)
    (h14 : form1292 x ≤ 0)
    (h15 : 0 ≤ form1313 x)
    (h16 : form1756 x ≤ 0)
    : False := by
  unfold form1029 form1013 form892 form807 form731 form729 form717 form687 form522 form515 form60 form1028 form1194 form1228 form1292 form1313 form1756 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 4 * h1 + 1 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 2 * h6 + 2 * h7 + 5 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 2 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1103 would falsify these necessary sign disjuncts. -/
theorem conflict1103 (x : Fin 35 → ℝ)
    (h0 : form1024 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form689 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form463 x)
    (h5 : form401 x < 0)
    (h6 : 0 < form375 x)
    (h7 : form62 x < 0)
    (h8 : form60 x < 0)
    (h9 : 0 < form41 x)
    (h10 : 0 < form39 x)
    (h11 : form1100 x ≤ 0)
    (h12 : form1212 x ≤ 0)
    (h13 : form1287 x ≤ 0)
    (h14 : 0 ≤ form1313 x)
    (h15 : 0 ≤ form1442 x)
    (h16 : form1752 x ≤ 0)
    : False := by
  unfold form1024 form719 form689 form522 form463 form401 form375 form62 form60 form41 form39 form1100 form1212 form1287 form1313 form1442 form1752 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 12 * h0 + 2 * h1 + 3 * h2 + 4 * h3 + 2 * h4 + 4 * h5 + 1 * h6 + 7 * h7 + 2 * h8 + 10 * h9 + 3 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 2 * h14 + 2 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1104 would falsify these necessary sign disjuncts. -/
theorem conflict1104 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : form1005 x < 0)
    (h3 : form822 x < 0)
    (h4 : 0 < form719 x)
    (h5 : 0 < form689 x)
    (h6 : form401 x < 0)
    (h7 : 0 < form375 x)
    (h8 : 0 < form238 x)
    (h9 : form112 x < 0)
    (h10 : 0 < form41 x)
    (h11 : 0 ≤ form1060 x)
    (h12 : form1068 x ≤ 0)
    (h13 : form1212 x ≤ 0)
    (h14 : 0 ≤ form1234 x)
    (h15 : 0 ≤ form1313 x)
    (h16 : 0 ≤ form1497 x)
    : False := by
  unfold form1020 form1013 form1005 form822 form719 form689 form401 form375 form238 form112 form41 form1060 form1068 form1212 form1234 form1313 form1497 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 4 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 2 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1105 would falsify these necessary sign disjuncts. -/
theorem conflict1105 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : form939 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form689 x)
    (h7 : 0 < form687 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form519 x)
    (h10 : 0 < form515 x)
    (h11 : form401 x < 0)
    (h12 : form60 x < 0)
    (h13 : 0 < form41 x)
    (h14 : 0 ≤ form1194 x)
    (h15 : form1380 x ≤ 0)
    (h16 : 0 ≤ form1418 x)
    : False := by
  unfold form1020 form1013 form939 form731 form729 form717 form689 form687 form522 form519 form515 form401 form60 form41 form1194 form1380 form1418 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 2 * h13 + 2 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1106 would falsify these necessary sign disjuncts. -/
theorem conflict1106 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : form807 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form687 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form238 x)
    (h10 : form60 x < 0)
    (h11 : 0 < form41 x)
    (h12 : form1100 x ≤ 0)
    (h13 : form1159 x ≤ 0)
    (h14 : 0 ≤ form1313 x)
    (h15 : 0 ≤ form1584 x)
    (h16 : form1740 x ≤ 0)
    : False := by
  unfold form1020 form1013 form807 form731 form729 form717 form687 form522 form515 form238 form60 form41 form1100 form1159 form1313 form1584 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 6 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 4 * h7 + 1 * h8 + 1 * h9 + 3 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1107 would falsify these necessary sign disjuncts. -/
theorem conflict1107 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form734 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form515 x)
    (h9 : form131 x < 0)
    (h10 : form60 x < 0)
    (h11 : 0 < form41 x)
    (h12 : 0 ≤ form851 x)
    (h13 : form1060 x ≤ 0)
    (h14 : form1068 x ≤ 0)
    (h15 : 0 ≤ form1124 x)
    (h16 : form1380 x ≤ 0)
    : False := by
  unfold form1020 form1013 form734 form731 form729 form719 form717 form522 form515 form131 form60 form41 form851 form1060 form1068 form1124 form1380 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1108 would falsify these necessary sign disjuncts. -/
theorem conflict1108 (x : Fin 35 → ℝ)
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
    (h13 : form1100 x ≤ 0)
    (h14 : 0 ≤ form1313 x)
    (h15 : form1422 x ≤ 0)
    (h16 : form1740 x ≤ 0)
    : False := by
  unfold form1020 form1013 form731 form729 form719 form717 form689 form687 form522 form515 form238 form60 form41 form1100 form1313 form1422 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 4 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 2 * h9 + 2 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 2 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1109 would falsify these necessary sign disjuncts. -/
theorem conflict1109 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form689 x)
    (h6 : 0 < form687 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form515 x)
    (h9 : form401 x < 0)
    (h10 : 0 < form238 x)
    (h11 : form1044 x ≤ 0)
    (h12 : 0 ≤ form1092 x)
    (h13 : 0 ≤ form1178 x)
    (h14 : form1226 x ≤ 0)
    (h15 : 0 ≤ form1313 x)
    (h16 : form1740 x ≤ 0)
    : False := by
  unfold form1020 form1013 form731 form729 form717 form689 form687 form522 form515 form401 form238 form1044 form1092 form1178 form1226 form1313 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 6 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 3 * h5 + 1 * h6 + 4 * h7 + 4 * h8 + 1 * h9 + 4 * h10 + 3 * h11 + 3 * h12 + 1 * h13 + 2 * h14 + 2 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1110 would falsify these necessary sign disjuncts. -/
theorem conflict1110 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form689 x)
    (h6 : 0 < form687 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form463 x)
    (h9 : form401 x < 0)
    (h10 : form1044 x ≤ 0)
    (h11 : 0 ≤ form1092 x)
    (h12 : form1212 x ≤ 0)
    (h13 : form1226 x ≤ 0)
    (h14 : 0 ≤ form1313 x)
    (h15 : 0 ≤ form1630 x)
    (h16 : 0 ≤ form1740 x)
    : False := by
  unfold form1020 form1013 form731 form729 form717 form689 form687 form522 form463 form401 form1044 form1092 form1212 form1226 form1313 form1630 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 4 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 3 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1111 would falsify these necessary sign disjuncts. -/
theorem conflict1111 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : form943 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form463 x)
    (h9 : 0 < form129 x)
    (h10 : form60 x < 0)
    (h11 : 0 < form41 x)
    (h12 : 0 < form39 x)
    (h13 : form1060 x ≤ 0)
    (h14 : 0 ≤ form1092 x)
    (h15 : form1100 x ≤ 0)
    (h16 : form1740 x ≤ 0)
    : False := by
  unfold form1020 form943 form731 form729 form719 form717 form522 form515 form463 form129 form60 form41 form39 form1060 form1092 form1100 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 2 * h13 + 1 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1112 would falsify these necessary sign disjuncts. -/
theorem conflict1112 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form689 x)
    (h6 : 0 < form687 x)
    (h7 : 0 < form515 x)
    (h8 : form401 x < 0)
    (h9 : 0 < form238 x)
    (h10 : form112 x < 0)
    (h11 : form62 x < 0)
    (h12 : form60 x < 0)
    (h13 : 0 < form41 x)
    (h14 : 0 < form39 x)
    (h15 : 0 ≤ form1092 x)
    (h16 : 0 ≤ form1542 x)
    : False := by
  unfold form1020 form731 form729 form719 form717 form689 form687 form515 form401 form238 form112 form62 form60 form41 form39 form1092 form1542 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 2 * h12 + 2 * h13 + 2 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1113 would falsify these necessary sign disjuncts. -/
theorem conflict1113 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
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
    (h11 : 0 < form39 x)
    (h12 : form943 x ≤ 0)
    (h13 : form1060 x ≤ 0)
    (h14 : 0 ≤ form1092 x)
    (h15 : form1100 x ≤ 0)
    (h16 : form1740 x ≤ 0)
    : False := by
  unfold form1020 form731 form729 form719 form717 form522 form515 form463 form129 form60 form41 form39 form943 form1060 form1092 form1100 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 2 * h13 + 1 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1114 would falsify these necessary sign disjuncts. -/
theorem conflict1114 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form689 x)
    (h5 : 0 < form687 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form515 x)
    (h8 : form401 x < 0)
    (h9 : 0 < form238 x)
    (h10 : 0 < form39 x)
    (h11 : form1044 x ≤ 0)
    (h12 : 0 ≤ form1092 x)
    (h13 : 0 ≤ form1178 x)
    (h14 : form1226 x ≤ 0)
    (h15 : 0 ≤ form1313 x)
    (h16 : form1740 x ≤ 0)
    : False := by
  unfold form1020 form731 form729 form717 form689 form687 form522 form515 form401 form238 form39 form1044 form1092 form1178 form1226 form1313 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 3 * h4 + 1 * h5 + 1 * h6 + 4 * h7 + 1 * h8 + 4 * h9 + 3 * h10 + 3 * h11 + 3 * h12 + 1 * h13 + 2 * h14 + 2 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1115 would falsify these necessary sign disjuncts. -/
theorem conflict1115 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : form939 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form463 x)
    (h8 : form401 x < 0)
    (h9 : 0 < form238 x)
    (h10 : form112 x < 0)
    (h11 : 0 < form41 x)
    (h12 : form1068 x ≤ 0)
    (h13 : 0 ≤ form1124 x)
    (h14 : form1191 x ≤ 0)
    (h15 : 0 ≤ form1313 x)
    (h16 : 0 ≤ form1584 x)
    : False := by
  unfold form1013 form939 form731 form729 form717 form524 form522 form463 form401 form238 form112 form41 form1068 form1124 form1191 form1313 form1584 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 2 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 2 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1116 would falsify these necessary sign disjuncts. -/
theorem conflict1116 (x : Fin 35 → ℝ)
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
    (h10 : 0 < form41 x)
    (h11 : form1100 x ≤ 0)
    (h12 : form1212 x ≤ 0)
    (h13 : 0 ≤ form1313 x)
    (h14 : 0 ≤ form1442 x)
    (h15 : 0 ≤ form1468 x)
    (h16 : form1692 x ≤ 0)
    : False := by
  unfold form1013 form939 form689 form687 form524 form522 form515 form401 form238 form62 form41 form1100 form1212 form1313 form1442 form1468 form1692 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 2 * h4 + 2 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1117 would falsify these necessary sign disjuncts. -/
theorem conflict1117 (x : Fin 35 → ℝ)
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
    (h10 : 0 ≤ form1212 x)
    (h11 : form1234 x ≤ 0)
    (h12 : form1271 x ≤ 0)
    (h13 : 0 ≤ form1313 x)
    (h14 : 0 ≤ form1442 x)
    (h15 : form1497 x ≤ 0)
    (h16 : 0 ≤ form1752 x)
    : False := by
  unfold form1013 form939 form522 form401 form375 form238 form112 form41 form1028 form1124 form1212 form1234 form1271 form1313 form1442 form1497 form1752 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 4 * h1 + 3 * h2 + 2 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 1 * h13 + 2 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1118 would falsify these necessary sign disjuncts. -/
theorem conflict1118 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form689 x)
    (h6 : 0 < form687 x)
    (h7 : 0 < form524 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form463 x)
    (h10 : form401 x < 0)
    (h11 : form62 x < 0)
    (h12 : form60 x < 0)
    (h13 : 0 < form41 x)
    (h14 : 0 ≤ form1084 x)
    (h15 : form1212 x ≤ 0)
    (h16 : 0 ≤ form1542 x)
    : False := by
  unfold form1013 form731 form729 form719 form717 form689 form687 form524 form522 form463 form401 form62 form60 form41 form1084 form1212 form1542 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 3 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1119 would falsify these necessary sign disjuncts. -/
theorem conflict1119 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form687 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form463 x)
    (h8 : form401 x < 0)
    (h9 : 0 < form238 x)
    (h10 : form112 x < 0)
    (h11 : form60 x < 0)
    (h12 : 0 < form41 x)
    (h13 : 0 ≤ form1092 x)
    (h14 : form1100 x ≤ 0)
    (h15 : 0 ≤ form1210 x)
    (h16 : form1383 x ≤ 0)
    : False := by
  unfold form1013 form731 form729 form719 form717 form687 form522 form463 form401 form238 form112 form60 form41 form1092 form1100 form1210 form1383 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 2 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1120 would falsify these necessary sign disjuncts. -/
theorem conflict1120 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : form279 x < 0)
    (h8 : 0 < form175 x)
    (h9 : form62 x < 0)
    (h10 : 0 < form41 x)
    (h11 : form1065 x ≤ 0)
    (h12 : 0 ≤ form1124 x)
    (h13 : form1191 x ≤ 0)
    (h14 : 0 ≤ form1442 x)
    (h15 : form1497 x ≤ 0)
    (h16 : 0 ≤ form1566 x)
    : False := by
  unfold form1013 form731 form729 form719 form717 form524 form522 form279 form175 form62 form41 form1065 form1124 form1191 form1442 form1497 form1566 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 5 * h5 + 2 * h6 + 1 * h7 + 2 * h8 + 3 * h9 + 2 * h10 + 3 * h11 + 3 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1121 would falsify these necessary sign disjuncts. -/
theorem conflict1121 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form689 x)
    (h5 : 0 < form687 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form515 x)
    (h9 : form401 x < 0)
    (h10 : 0 < form238 x)
    (h11 : form62 x < 0)
    (h12 : 0 < form41 x)
    (h13 : 0 ≤ form1313 x)
    (h14 : form1444 x ≤ 0)
    (h15 : 0 ≤ form1584 x)
    (h16 : form1644 x ≤ 0)
    : False := by
  unfold form1013 form731 form729 form717 form689 form687 form524 form522 form515 form401 form238 form62 form41 form1313 form1444 form1584 form1644 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 3 * h7 + 2 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 2 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1122 would falsify these necessary sign disjuncts. -/
theorem conflict1122 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form689 x)
    (h5 : 0 < form687 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form515 x)
    (h9 : form401 x < 0)
    (h10 : 0 < form238 x)
    (h11 : form62 x < 0)
    (h12 : 0 < form41 x)
    (h13 : 0 ≤ form1313 x)
    (h14 : form1460 x ≤ 0)
    (h15 : 0 ≤ form1584 x)
    (h16 : form1644 x ≤ 0)
    : False := by
  unfold form1013 form731 form729 form717 form689 form687 form524 form522 form515 form401 form238 form62 form41 form1313 form1460 form1584 form1644 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 2 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 2 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1123 would falsify these necessary sign disjuncts. -/
theorem conflict1123 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form689 x)
    (h5 : 0 < form687 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form515 x)
    (h9 : form401 x < 0)
    (h10 : 0 < form238 x)
    (h11 : 0 < form41 x)
    (h12 : form1084 x ≤ 0)
    (h13 : 0 ≤ form1124 x)
    (h14 : 0 ≤ form1584 x)
    (h15 : form1644 x ≤ 0)
    (h16 : form1713 x ≤ 0)
    : False := by
  unfold form1013 form731 form729 form717 form689 form687 form524 form522 form515 form401 form238 form41 form1084 form1124 form1584 form1644 form1713 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 3 * h8 + 1 * h9 + 3 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 2 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1124 would falsify these necessary sign disjuncts. -/
theorem conflict1124 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form687 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form515 x)
    (h8 : form401 x < 0)
    (h9 : 0 < form238 x)
    (h10 : form60 x < 0)
    (h11 : 0 < form41 x)
    (h12 : form1084 x ≤ 0)
    (h13 : 0 ≤ form1124 x)
    (h14 : 0 ≤ form1313 x)
    (h15 : form1444 x ≤ 0)
    (h16 : 0 ≤ form1584 x)
    : False := by
  unfold form1013 form731 form729 form717 form687 form524 form522 form515 form401 form238 form60 form41 form1084 form1124 form1313 form1444 form1584 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 3 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1125 would falsify these necessary sign disjuncts. -/
theorem conflict1125 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form687 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form515 x)
    (h8 : form401 x < 0)
    (h9 : 0 < form238 x)
    (h10 : form60 x < 0)
    (h11 : 0 < form41 x)
    (h12 : form1084 x ≤ 0)
    (h13 : 0 ≤ form1124 x)
    (h14 : 0 ≤ form1313 x)
    (h15 : form1460 x ≤ 0)
    (h16 : 0 ≤ form1584 x)
    : False := by
  unfold form1013 form731 form729 form717 form687 form524 form522 form515 form401 form238 form60 form41 form1084 form1124 form1313 form1460 form1584 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1126 would falsify these necessary sign disjuncts. -/
theorem conflict1126 (x : Fin 35 → ℝ)
    (h0 : form939 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form375 x)
    (h6 : form279 x < 0)
    (h7 : 0 < form276 x)
    (h8 : 0 < form205 x)
    (h9 : form112 x < 0)
    (h10 : form99 x < 0)
    (h11 : 0 < form92 x)
    (h12 : form78 x < 0)
    (h13 : form62 x < 0)
    (h14 : 0 < form41 x)
    (h15 : form1100 x ≤ 0)
    (h16 : 0 ≤ form1376 x)
    : False := by
  unfold form939 form731 form729 form717 form524 form375 form279 form276 form205 form112 form99 form92 form78 form62 form41 form1100 form1376 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1127 would falsify these necessary sign disjuncts. -/
theorem conflict1127 (x : Fin 35 → ℝ)
    (h0 : form939 x < 0)
    (h1 : 0 < form689 x)
    (h2 : 0 < form524 x)
    (h3 : form401 x < 0)
    (h4 : 0 < form375 x)
    (h5 : form94 x < 0)
    (h6 : form62 x < 0)
    (h7 : form60 x < 0)
    (h8 : 0 < form41 x)
    (h9 : 0 < form39 x)
    (h10 : 0 < form18 x)
    (h11 : 0 < form11 x)
    (h12 : form1100 x ≤ 0)
    (h13 : form1183 x ≤ 0)
    (h14 : 0 ≤ form1313 x)
    (h15 : 0 ≤ form1442 x)
    (h16 : 0 ≤ form1468 x)
    : False := by
  unfold form939 form689 form524 form401 form375 form94 form62 form60 form41 form39 form18 form11 form1100 form1183 form1313 form1442 form1468 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 4 * h2 + 4 * h3 + 1 * h4 + 2 * h5 + 5 * h6 + 1 * h7 + 4 * h8 + 1 * h9 + 4 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 2 * h14 + 2 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1128 would falsify these necessary sign disjuncts. -/
theorem conflict1128 (x : Fin 35 → ℝ)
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
    (h10 : 0 < form375 x)
    (h11 : 0 < form238 x)
    (h12 : form112 x < 0)
    (h13 : form62 x < 0)
    (h14 : form60 x < 0)
    (h15 : 0 < form41 x)
    (h16 : form1105 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form689 form687 form524 form522 form519 form515 form375 form238 form112 form62 form60 form41 form1105 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 2 * h13 + 1 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1129 would falsify these necessary sign disjuncts. -/
theorem conflict1129 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form689 x)
    (h5 : 0 < form687 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form515 x)
    (h9 : form401 x < 0)
    (h10 : 0 < form238 x)
    (h11 : form112 x < 0)
    (h12 : form62 x < 0)
    (h13 : form60 x < 0)
    (h14 : 0 < form41 x)
    (h15 : 0 < form39 x)
    (h16 : 0 ≤ form1729 x)
    : False := by
  unfold form731 form729 form719 form717 form689 form687 form524 form522 form515 form401 form238 form112 form62 form60 form41 form39 form1729 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 2 * h13 + 1 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1130 would falsify these necessary sign disjuncts. -/
theorem conflict1130 (x : Fin 35 → ℝ)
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
    (h15 : 0 < form39 x)
    (h16 : form1508 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form689 form687 form522 form519 form515 form463 form238 form129 form112 form60 form41 form39 form1508 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1131 would falsify these necessary sign disjuncts. -/
theorem conflict1131 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form717 x)
    (h3 : 0 < form687 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form519 x)
    (h7 : 0 < form463 x)
    (h8 : form401 x < 0)
    (h9 : 0 < form375 x)
    (h10 : 0 < form175 x)
    (h11 : 0 < form129 x)
    (h12 : form62 x < 0)
    (h13 : form60 x < 0)
    (h14 : 0 < form41 x)
    (h15 : 0 < form39 x)
    (h16 : form1476 x ≤ 0)
    : False := by
  unfold form731 form729 form717 form687 form524 form522 form519 form463 form401 form375 form175 form129 form62 form60 form41 form39 form1476 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 2 * h13 + 2 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1132 would falsify these necessary sign disjuncts. -/
theorem conflict1132 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form717 x)
    (h3 : 0 < form687 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form519 x)
    (h7 : 0 < form463 x)
    (h8 : form401 x < 0)
    (h9 : 0 < form375 x)
    (h10 : 0 < form175 x)
    (h11 : 0 < form129 x)
    (h12 : form62 x < 0)
    (h13 : form60 x < 0)
    (h14 : 0 < form41 x)
    (h15 : 0 < form39 x)
    (h16 : form1500 x ≤ 0)
    : False := by
  unfold form731 form729 form717 form687 form524 form522 form519 form463 form401 form375 form175 form129 form62 form60 form41 form39 form1500 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 3 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 2 * h13 + 2 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1133 would falsify these necessary sign disjuncts. -/
theorem conflict1133 (x : Fin 35 → ℝ)
    (h0 : 0 < form689 x)
    (h1 : 0 < form687 x)
    (h2 : 0 < form684 x)
    (h3 : 0 < form680 x)
    (h4 : 0 < form620 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form519 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form463 x)
    (h10 : 0 < form375 x)
    (h11 : 0 < form238 x)
    (h12 : 0 < form175 x)
    (h13 : 0 < form129 x)
    (h14 : form62 x < 0)
    (h15 : 0 < form41 x)
    (h16 : form1372 x ≤ 0)
    : False := by
  unfold form689 form687 form684 form680 form620 form524 form522 form519 form515 form463 form375 form238 form175 form129 form62 form41 form1372 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1134 would falsify these necessary sign disjuncts. -/
theorem conflict1134 (x : Fin 35 → ℝ)
    (h0 : form1764 x < 0)
    (h1 : form1217 x < 0)
    (h2 : 0 < form1101 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form689 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form463 x)
    (h8 : form401 x < 0)
    (h9 : 0 < form41 x)
    (h10 : 0 < form39 x)
    (h11 : form890 x ≤ 0)
    (h12 : form1100 x ≤ 0)
    (h13 : form1212 x ≤ 0)
    (h14 : 0 ≤ form1234 x)
    (h15 : 0 ≤ form1313 x)
    (h16 : form1740 x ≤ 0)
    (h17 : 0 ≤ form1757 x)
    : False := by
  unfold form1764 form1217 form1101 form731 form719 form689 form515 form463 form401 form41 form39 form890 form1100 form1212 form1234 form1313 form1740 form1757 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 2 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1135 would falsify these necessary sign disjuncts. -/
theorem conflict1135 (x : Fin 35 → ℝ)
    (h0 : 0 < form1757 x)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form689 x)
    (h7 : 0 < form687 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form515 x)
    (h10 : 0 < form463 x)
    (h11 : form401 x < 0)
    (h12 : form112 x < 0)
    (h13 : 0 < form41 x)
    (h14 : form1028 x ≤ 0)
    (h15 : 0 ≤ form1084 x)
    (h16 : form1212 x ≤ 0)
    (h17 : 0 ≤ form1313 x)
    : False := by
  unfold form1757 form1013 form731 form729 form719 form717 form689 form687 form522 form515 form463 form401 form112 form41 form1028 form1084 form1212 form1313 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 4 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 3 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 2 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1136 would falsify these necessary sign disjuncts. -/
theorem conflict1136 (x : Fin 35 → ℝ)
    (h0 : form1753 x < 0)
    (h1 : form1024 x < 0)
    (h2 : form1020 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form463 x)
    (h7 : 0 < form238 x)
    (h8 : form112 x < 0)
    (h9 : form60 x < 0)
    (h10 : 0 < form41 x)
    (h11 : 0 < form39 x)
    (h12 : 0 < form11 x)
    (h13 : form1159 x ≤ 0)
    (h14 : 0 ≤ form1351 x)
    (h15 : 0 ≤ form1497 x)
    (h16 : form1630 x ≤ 0)
    (h17 : 0 ≤ form1764 x)
    : False := by
  unfold form1753 form1024 form1020 form731 form719 form515 form463 form238 form112 form60 form41 form39 form11 form1159 form1351 form1497 form1630 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 6 * h2 + 1 * h3 + 1 * h4 + 4 * h5 + 3 * h6 + 4 * h7 + 5 * h8 + 3 * h9 + 8 * h10 + 6 * h11 + 4 * h12 + 3 * h13 + 3 * h14 + 3 * h15 + 3 * h16 + 8 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1137 would falsify these necessary sign disjuncts. -/
theorem conflict1137 (x : Fin 35 → ℝ)
    (h0 : form1740 x < 0)
    (h1 : 0 < form1657 x)
    (h2 : 0 < form1656 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form463 x)
    (h9 : 0 < form238 x)
    (h10 : 0 < form129 x)
    (h11 : 0 < form39 x)
    (h12 : 0 ≤ form1044 x)
    (h13 : form1108 x ≤ 0)
    (h14 : 0 ≤ form1497 x)
    (h15 : form1630 x ≤ 0)
    (h16 : form1644 x ≤ 0)
    (h17 : form1658 x ≤ 0)
    : False := by
  unfold form1740 form1657 form1656 form731 form729 form717 form522 form515 form463 form238 form129 form39 form1044 form1108 form1497 form1630 form1644 form1658 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 3 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 4 * h7 + 1 * h8 + 4 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 3 * h16 + 3 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1138 would falsify these necessary sign disjuncts. -/
theorem conflict1138 (x : Fin 35 → ℝ)
    (h0 : form1740 x < 0)
    (h1 : 0 < form1532 x)
    (h2 : form1060 x < 0)
    (h3 : form1020 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form719 x)
    (h7 : 0 < form717 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form463 x)
    (h10 : 0 < form129 x)
    (h11 : form112 x < 0)
    (h12 : form60 x < 0)
    (h13 : 0 < form41 x)
    (h14 : 0 < form39 x)
    (h15 : 0 ≤ form1044 x)
    (h16 : form1065 x ≤ 0)
    (h17 : form1100 x ≤ 0)
    : False := by
  unfold form1740 form1532 form1060 form1020 form731 form729 form719 form717 form515 form463 form129 form112 form60 form41 form39 form1044 form1065 form1100 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 3 * h0 + 1 * h1 + 3 * h2 + 4 * h3 + 2 * h4 + 2 * h5 + 3 * h6 + 2 * h7 + 2 * h8 + 1 * h9 + 2 * h10 + 3 * h11 + 5 * h12 + 2 * h13 + 2 * h14 + 2 * h15 + 1 * h16 + 2 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1139 would falsify these necessary sign disjuncts. -/
theorem conflict1139 (x : Fin 35 → ℝ)
    (h0 : form1740 x < 0)
    (h1 : form1497 x < 0)
    (h2 : form1060 x < 0)
    (h3 : form1020 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form719 x)
    (h7 : 0 < form717 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form515 x)
    (h10 : 0 < form129 x)
    (h11 : form112 x < 0)
    (h12 : form60 x < 0)
    (h13 : 0 < form41 x)
    (h14 : 0 < form39 x)
    (h15 : 0 ≤ form1044 x)
    (h16 : form1100 x ≤ 0)
    (h17 : 0 ≤ form1135 x)
    : False := by
  unfold form1740 form1497 form1060 form1020 form731 form729 form719 form717 form522 form515 form129 form112 form60 form41 form39 form1044 form1100 form1135 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 2 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 2 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 4 * h12 + 1 * h13 + 1 * h14 + 2 * h15 + 1 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1140 would falsify these necessary sign disjuncts. -/
theorem conflict1140 (x : Fin 35 → ℝ)
    (h0 : form1740 x < 0)
    (h1 : form1344 x < 0)
    (h2 : form1109 x < 0)
    (h3 : 0 < form1069 x)
    (h4 : 0 < form1013 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form689 x)
    (h7 : 0 < form524 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form510 x)
    (h10 : 0 < form504 x)
    (h11 : 0 < form238 x)
    (h12 : form1212 x ≤ 0)
    (h13 : 0 ≤ form1313 x)
    (h14 : 0 ≤ form1384 x)
    (h15 : 0 ≤ form1418 x)
    (h16 : form1444 x ≤ 0)
    (h17 : 0 ≤ form1764 x)
    : False := by
  unfold form1740 form1344 form1109 form1069 form1013 form719 form689 form524 form515 form510 form504 form238 form1212 form1313 form1384 form1418 form1444 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 6 * h0 + 1 * h1 + 2 * h2 + 2 * h3 + 4 * h4 + 5 * h5 + 6 * h6 + 3 * h7 + 9 * h8 + 4 * h9 + 2 * h10 + 7 * h11 + 1 * h12 + 1 * h13 + 3 * h14 + 1 * h15 + 1 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1141 would falsify these necessary sign disjuncts. -/
theorem conflict1141 (x : Fin 35 → ℝ)
    (h0 : form1740 x < 0)
    (h1 : form1344 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : form939 x < 0)
    (h4 : 0 < form719 x)
    (h5 : 0 < form689 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form238 x)
    (h10 : form1060 x ≤ 0)
    (h11 : 0 ≤ form1084 x)
    (h12 : form1100 x ≤ 0)
    (h13 : form1212 x ≤ 0)
    (h14 : 0 ≤ form1313 x)
    (h15 : 0 ≤ form1384 x)
    (h16 : 0 ≤ form1418 x)
    (h17 : 0 ≤ form1752 x)
    : False := by
  unfold form1740 form1344 form1013 form939 form719 form689 form524 form522 form515 form238 form1060 form1084 form1100 form1212 form1313 form1384 form1418 form1752 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 2 * h1 + 2 * h2 + 4 * h3 + 3 * h4 + 2 * h5 + 3 * h6 + 2 * h7 + 3 * h8 + 2 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1142 would falsify these necessary sign disjuncts. -/
theorem conflict1142 (x : Fin 35 → ℝ)
    (h0 : form1740 x < 0)
    (h1 : form1109 x < 0)
    (h2 : form1060 x < 0)
    (h3 : form1020 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form719 x)
    (h7 : 0 < form717 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form515 x)
    (h10 : 0 < form504 x)
    (h11 : 0 < form463 x)
    (h12 : 0 < form129 x)
    (h13 : form60 x < 0)
    (h14 : 0 < form41 x)
    (h15 : form890 x ≤ 0)
    (h16 : 0 ≤ form1028 x)
    (h17 : 0 ≤ form1108 x)
    : False := by
  unfold form1740 form1109 form1060 form1020 form731 form729 form719 form717 form522 form515 form504 form463 form129 form60 form41 form890 form1028 form1108 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 2 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 2 * h6 + 2 * h7 + 3 * h8 + 1 * h9 + 2 * h10 + 3 * h11 + 2 * h12 + 2 * h13 + 2 * h14 + 2 * h15 + 1 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1143 would falsify these necessary sign disjuncts. -/
theorem conflict1143 (x : Fin 35 → ℝ)
    (h0 : form1740 x < 0)
    (h1 : 0 < form1101 x)
    (h2 : form1020 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form687 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form463 x)
    (h10 : 0 < form129 x)
    (h11 : 0 < form41 x)
    (h12 : 0 < form39 x)
    (h13 : form890 x ≤ 0)
    (h14 : 0 ≤ form1044 x)
    (h15 : form1092 x ≤ 0)
    (h16 : form1100 x ≤ 0)
    (h17 : form1188 x ≤ 0)
    : False := by
  unfold form1740 form1101 form1020 form731 form729 form719 form717 form687 form515 form463 form129 form41 form39 form890 form1044 form1092 form1100 form1188 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 2 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1144 would falsify these necessary sign disjuncts. -/
theorem conflict1144 (x : Fin 35 → ℝ)
    (h0 : form1740 x < 0)
    (h1 : form1060 x < 0)
    (h2 : form1020 x < 0)
    (h3 : 0 < form734 x)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form719 x)
    (h7 : 0 < form717 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form463 x)
    (h10 : form112 x < 0)
    (h11 : form60 x < 0)
    (h12 : 0 < form41 x)
    (h13 : 0 < form39 x)
    (h14 : 0 ≤ form913 x)
    (h15 : 0 ≤ form1044 x)
    (h16 : form1065 x ≤ 0)
    (h17 : form1100 x ≤ 0)
    : False := by
  unfold form1740 form1060 form1020 form734 form731 form729 form719 form717 form515 form463 form112 form60 form41 form39 form913 form1044 form1065 form1100 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1145 would falsify these necessary sign disjuncts. -/
theorem conflict1145 (x : Fin 35 → ℝ)
    (h0 : form1740 x < 0)
    (h1 : form1024 x < 0)
    (h2 : form939 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form689 x)
    (h8 : 0 < form463 x)
    (h9 : 0 < form238 x)
    (h10 : 0 < form129 x)
    (h11 : form112 x < 0)
    (h12 : 0 ≤ form1092 x)
    (h13 : form1100 x ≤ 0)
    (h14 : form1191 x ≤ 0)
    (h15 : 0 ≤ form1321 x)
    (h16 : 0 ≤ form1644 x)
    (h17 : 0 ≤ form1752 x)
    : False := by
  unfold form1740 form1024 form939 form731 form729 form719 form717 form689 form463 form238 form129 form112 form1092 form1100 form1191 form1321 form1644 form1752 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 3 * h3 + 3 * h4 + 2 * h5 + 3 * h6 + 3 * h7 + 1 * h8 + 2 * h9 + 2 * h10 + 3 * h11 + 2 * h12 + 2 * h13 + 4 * h14 + 1 * h15 + 1 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1146 would falsify these necessary sign disjuncts. -/
theorem conflict1146 (x : Fin 35 → ℝ)
    (h0 : form1700 x < 0)
    (h1 : 0 < form1101 x)
    (h2 : form1020 x < 0)
    (h3 : 0 < form1013 x)
    (h4 : form892 x < 0)
    (h5 : 0 < form731 x)
    (h6 : 0 < form729 x)
    (h7 : 0 < form717 x)
    (h8 : 0 < form687 x)
    (h9 : 0 < form522 x)
    (h10 : 0 < form515 x)
    (h11 : 0 < form463 x)
    (h12 : form401 x < 0)
    (h13 : 0 < form238 x)
    (h14 : form60 x < 0)
    (h15 : 0 < form41 x)
    (h16 : form1036 x ≤ 0)
    (h17 : 0 ≤ form1313 x)
    : False := by
  unfold form1700 form1101 form1020 form1013 form892 form731 form729 form717 form687 form522 form515 form463 form401 form238 form60 form41 form1036 form1313 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 6 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 4 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 2 * h15 + 1 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1147 would falsify these necessary sign disjuncts. -/
theorem conflict1147 (x : Fin 35 → ℝ)
    (h0 : form1700 x < 0)
    (h1 : form1100 x < 0)
    (h2 : 0 < form1084 x)
    (h3 : form1020 x < 0)
    (h4 : 0 < form1013 x)
    (h5 : 0 < form913 x)
    (h6 : 0 < form734 x)
    (h7 : 0 < form731 x)
    (h8 : 0 < form729 x)
    (h9 : 0 < form719 x)
    (h10 : 0 < form717 x)
    (h11 : 0 < form689 x)
    (h12 : 0 < form522 x)
    (h13 : 0 < form515 x)
    (h14 : form112 x < 0)
    (h15 : 0 < form41 x)
    (h16 : form1060 x ≤ 0)
    (h17 : 0 ≤ form1218 x)
    : False := by
  unfold form1700 form1100 form1084 form1020 form1013 form913 form734 form731 form729 form719 form717 form689 form522 form515 form112 form41 form1060 form1218 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 3 * h7 + 2 * h8 + 3 * h9 + 2 * h10 + 1 * h11 + 2 * h12 + 1 * h13 + 2 * h14 + 1 * h15 + 2 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1148 would falsify these necessary sign disjuncts. -/
theorem conflict1148 (x : Fin 35 → ℝ)
    (h0 : form1700 x < 0)
    (h1 : 0 < form1084 x)
    (h2 : form1060 x < 0)
    (h3 : form1020 x < 0)
    (h4 : 0 < form1013 x)
    (h5 : 0 < form734 x)
    (h6 : 0 < form731 x)
    (h7 : 0 < form729 x)
    (h8 : 0 < form719 x)
    (h9 : 0 < form717 x)
    (h10 : 0 < form522 x)
    (h11 : 0 < form515 x)
    (h12 : form112 x < 0)
    (h13 : 0 < form41 x)
    (h14 : 0 ≤ form851 x)
    (h15 : form1065 x ≤ 0)
    (h16 : form1100 x ≤ 0)
    (h17 : form1740 x ≤ 0)
    : False := by
  unfold form1700 form1084 form1060 form1020 form1013 form734 form731 form729 form719 form717 form522 form515 form112 form41 form851 form1065 form1100 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 4 * h3 + 4 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 2 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1149 would falsify these necessary sign disjuncts. -/
theorem conflict1149 (x : Fin 35 → ℝ)
    (h0 : form1700 x < 0)
    (h1 : form1060 x < 0)
    (h2 : 0 < form1029 x)
    (h3 : form1020 x < 0)
    (h4 : 0 < form1013 x)
    (h5 : form892 x < 0)
    (h6 : 0 < form731 x)
    (h7 : 0 < form729 x)
    (h8 : 0 < form719 x)
    (h9 : 0 < form717 x)
    (h10 : 0 < form522 x)
    (h11 : 0 < form515 x)
    (h12 : 0 < form129 x)
    (h13 : form60 x < 0)
    (h14 : 0 < form41 x)
    (h15 : form1028 x ≤ 0)
    (h16 : 0 ≤ form1065 x)
    (h17 : 0 ≤ form1297 x)
    : False := by
  unfold form1700 form1060 form1029 form1020 form1013 form892 form731 form729 form719 form717 form522 form515 form129 form60 form41 form1028 form1065 form1297 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 3 * h1 + 1 * h2 + 4 * h3 + 4 * h4 + 1 * h5 + 3 * h6 + 3 * h7 + 2 * h8 + 3 * h9 + 5 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 2 * h14 + 1 * h15 + 1 * h16 + 2 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1150 would falsify these necessary sign disjuncts. -/
theorem conflict1150 (x : Fin 35 → ℝ)
    (h0 : form1700 x < 0)
    (h1 : form1060 x < 0)
    (h2 : 0 < form1029 x)
    (h3 : form1020 x < 0)
    (h4 : 0 < form1013 x)
    (h5 : form892 x < 0)
    (h6 : 0 < form731 x)
    (h7 : 0 < form729 x)
    (h8 : 0 < form717 x)
    (h9 : 0 < form522 x)
    (h10 : 0 < form515 x)
    (h11 : 0 < form463 x)
    (h12 : form401 x < 0)
    (h13 : 0 < form238 x)
    (h14 : form60 x < 0)
    (h15 : 0 < form41 x)
    (h16 : 0 ≤ form1065 x)
    (h17 : 0 ≤ form1542 x)
    : False := by
  unfold form1700 form1060 form1029 form1020 form1013 form892 form731 form729 form717 form522 form515 form463 form401 form238 form60 form41 form1065 form1542 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 4 * h3 + 4 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 4 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 2 * h15 + 1 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1151 would falsify these necessary sign disjuncts. -/
theorem conflict1151 (x : Fin 35 → ℝ)
    (h0 : form1700 x < 0)
    (h1 : form1060 x < 0)
    (h2 : form1020 x < 0)
    (h3 : 0 < form1013 x)
    (h4 : 0 < form734 x)
    (h5 : 0 < form731 x)
    (h6 : 0 < form729 x)
    (h7 : 0 < form719 x)
    (h8 : 0 < form717 x)
    (h9 : 0 < form689 x)
    (h10 : 0 < form522 x)
    (h11 : 0 < form515 x)
    (h12 : form112 x < 0)
    (h13 : 0 < form41 x)
    (h14 : 0 ≤ form913 x)
    (h15 : form1028 x ≤ 0)
    (h16 : 0 ≤ form1084 x)
    (h17 : 0 ≤ form1218 x)
    : False := by
  unfold form1700 form1060 form1020 form1013 form734 form731 form729 form719 form717 form689 form522 form515 form112 form41 form913 form1028 form1084 form1218 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 2 * h2 + 4 * h3 + 1 * h4 + 3 * h5 + 2 * h6 + 3 * h7 + 2 * h8 + 1 * h9 + 3 * h10 + 1 * h11 + 2 * h12 + 2 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1152 would falsify these necessary sign disjuncts. -/
theorem conflict1152 (x : Fin 35 → ℝ)
    (h0 : form1700 x < 0)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : form939 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form687 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form519 x)
    (h10 : 0 < form515 x)
    (h11 : 0 < form463 x)
    (h12 : form401 x < 0)
    (h13 : form60 x < 0)
    (h14 : form1060 x ≤ 0)
    (h15 : form1226 x ≤ 0)
    (h16 : 0 ≤ form1313 x)
    (h17 : 0 ≤ form1418 x)
    : False := by
  unfold form1700 form1020 form1013 form939 form731 form729 form717 form687 form522 form519 form515 form463 form401 form60 form1060 form1226 form1313 form1418 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 4 * h1 + 10 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 2 * h6 + 2 * h7 + 8 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 4 * h13 + 1 * h14 + 3 * h15 + 3 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1153 would falsify these necessary sign disjuncts. -/
theorem conflict1153 (x : Fin 35 → ℝ)
    (h0 : form1700 x < 0)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : form939 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form687 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form519 x)
    (h10 : 0 < form515 x)
    (h11 : 0 < form463 x)
    (h12 : form401 x < 0)
    (h13 : form60 x < 0)
    (h14 : form1060 x ≤ 0)
    (h15 : form1226 x ≤ 0)
    (h16 : 0 ≤ form1313 x)
    (h17 : 0 ≤ form1442 x)
    : False := by
  unfold form1700 form1020 form1013 form939 form731 form729 form717 form687 form522 form519 form515 form463 form401 form60 form1060 form1226 form1313 form1442 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 4 * h1 + 10 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 2 * h6 + 2 * h7 + 8 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 4 * h13 + 1 * h14 + 3 * h15 + 3 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1154 would falsify these necessary sign disjuncts. -/
theorem conflict1154 (x : Fin 35 → ℝ)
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
    (h14 : 0 ≤ form1194 x)
    (h15 : form1226 x ≤ 0)
    (h16 : 0 ≤ form1313 x)
    (h17 : 0 ≤ form1560 x)
    : False := by
  unfold form1700 form1020 form1013 form807 form731 form729 form717 form687 form522 form515 form238 form60 form1100 form1159 form1194 form1226 form1313 form1560 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 8 * h2 + 2 * h3 + 3 * h4 + 3 * h5 + 3 * h6 + 3 * h7 + 7 * h8 + 1 * h9 + 1 * h10 + 5 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 2 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1155 would falsify these necessary sign disjuncts. -/
theorem conflict1155 (x : Fin 35 → ℝ)
    (h0 : form1700 x < 0)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : 0 < form734 x)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form719 x)
    (h7 : 0 < form717 x)
    (h8 : 0 < form689 x)
    (h9 : 0 < form522 x)
    (h10 : 0 < form515 x)
    (h11 : form112 x < 0)
    (h12 : 0 < form41 x)
    (h13 : 0 ≤ form913 x)
    (h14 : form1028 x ≤ 0)
    (h15 : form1060 x ≤ 0)
    (h16 : 0 ≤ form1084 x)
    (h17 : 0 ≤ form1218 x)
    : False := by
  unfold form1700 form1020 form1013 form734 form731 form729 form719 form717 form689 form522 form515 form112 form41 form913 form1028 form1060 form1084 form1218 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 4 * h2 + 1 * h3 + 3 * h4 + 2 * h5 + 3 * h6 + 2 * h7 + 1 * h8 + 3 * h9 + 1 * h10 + 2 * h11 + 2 * h12 + 1 * h13 + 1 * h14 + 2 * h15 + 1 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1156 would falsify these necessary sign disjuncts. -/
theorem conflict1156 (x : Fin 35 → ℝ)
    (h0 : form1645 x < 0)
    (h1 : 0 < form1069 x)
    (h2 : 0 < form1066 x)
    (h3 : 0 < form1065 x)
    (h4 : form1024 x < 0)
    (h5 : 0 < form731 x)
    (h6 : 0 < form729 x)
    (h7 : 0 < form719 x)
    (h8 : 0 < form717 x)
    (h9 : 0 < form522 x)
    (h10 : 0 < form129 x)
    (h11 : form60 x < 0)
    (h12 : 0 < form41 x)
    (h13 : form890 x ≤ 0)
    (h14 : form1060 x ≤ 0)
    (h15 : form1068 x ≤ 0)
    (h16 : 0 ≤ form1194 x)
    (h17 : form1380 x ≤ 0)
    : False := by
  unfold form1645 form1069 form1066 form1065 form1024 form731 form729 form719 form717 form522 form129 form60 form41 form890 form1060 form1068 form1194 form1380 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 4 * h4 + 3 * h5 + 3 * h6 + 1 * h7 + 3 * h8 + 3 * h9 + 1 * h10 + 2 * h11 + 3 * h12 + 1 * h13 + 3 * h14 + 1 * h15 + 2 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1157 would falsify these necessary sign disjuncts. -/
theorem conflict1157 (x : Fin 35 → ℝ)
    (h0 : form1645 x < 0)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form463 x)
    (h9 : form401 x < 0)
    (h10 : form62 x < 0)
    (h11 : 0 < form41 x)
    (h12 : form1060 x ≤ 0)
    (h13 : form1065 x ≤ 0)
    (h14 : form1068 x ≤ 0)
    (h15 : 0 ≤ form1124 x)
    (h16 : form1212 x ≤ 0)
    (h17 : 0 ≤ form1313 x)
    : False := by
  unfold form1645 form1020 form1013 form731 form729 form719 form717 form522 form463 form401 form62 form41 form1060 form1065 form1068 form1124 form1212 form1313 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 6 * h1 + 8 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 3 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 4 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1158 would falsify these necessary sign disjuncts. -/
theorem conflict1158 (x : Fin 35 → ℝ)
    (h0 : 0 < form1644 x)
    (h1 : form1020 x < 0)
    (h2 : form944 x < 0)
    (h3 : form866 x < 0)
    (h4 : 0 < form717 x)
    (h5 : 0 < form620 x)
    (h6 : 0 < form615 x)
    (h7 : 0 < form463 x)
    (h8 : 0 < form375 x)
    (h9 : 0 < form238 x)
    (h10 : form112 x < 0)
    (h11 : 0 < form41 x)
    (h12 : 0 < form39 x)
    (h13 : form890 x ≤ 0)
    (h14 : form1167 x ≤ 0)
    (h15 : 0 ≤ form1452 x)
    (h16 : 0 ≤ form1630 x)
    (h17 : 0 ≤ form1764 x)
    : False := by
  unfold form1644 form1020 form944 form866 form717 form620 form615 form463 form375 form238 form112 form41 form39 form890 form1167 form1452 form1630 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 2 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 4 * h8 + 3 * h9 + 2 * h10 + 5 * h11 + 2 * h12 + 1 * h13 + 3 * h14 + 1 * h15 + 1 * h16 + 3 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1159 would falsify these necessary sign disjuncts. -/
theorem conflict1159 (x : Fin 35 → ℝ)
    (h0 : form1584 x < 0)
    (h1 : form1065 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form463 x)
    (h7 : form401 x < 0)
    (h8 : 0 < form375 x)
    (h9 : form62 x < 0)
    (h10 : form60 x < 0)
    (h11 : 0 < form41 x)
    (h12 : form1028 x ≤ 0)
    (h13 : 0 ≤ form1066 x)
    (h14 : form1212 x ≤ 0)
    (h15 : form1287 x ≤ 0)
    (h16 : 0 ≤ form1313 x)
    (h17 : 0 ≤ form1442 x)
    : False := by
  unfold form1584 form1065 form1013 form719 form524 form522 form463 form401 form375 form62 form60 form41 form1028 form1066 form1212 form1287 form1313 form1442 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 3 * h1 + 8 * h2 + 2 * h3 + 8 * h4 + 8 * h5 + 2 * h6 + 3 * h7 + 1 * h8 + 6 * h9 + 2 * h10 + 4 * h11 + 1 * h12 + 3 * h13 + 1 * h14 + 1 * h15 + 2 * h16 + 2 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1160 would falsify these necessary sign disjuncts. -/
theorem conflict1160 (x : Fin 35 → ℝ)
    (h0 : form1497 x < 0)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form687 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form519 x)
    (h10 : 0 < form515 x)
    (h11 : 0 < form463 x)
    (h12 : form60 x < 0)
    (h13 : form1060 x ≤ 0)
    (h14 : form1212 x ≤ 0)
    (h15 : form1226 x ≤ 0)
    (h16 : 0 ≤ form1313 x)
    (h17 : 0 ≤ form1607 x)
    : False := by
  unfold form1497 form1020 form1013 form731 form729 form719 form717 form687 form522 form519 form515 form463 form60 form1060 form1212 form1226 form1313 form1607 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 4 * h1 + 8 * h2 + 3 * h3 + 3 * h4 + 1 * h5 + 3 * h6 + 2 * h7 + 8 * h8 + 2 * h9 + 1 * h10 + 2 * h11 + 4 * h12 + 1 * h13 + 1 * h14 + 2 * h15 + 2 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1161 would falsify these necessary sign disjuncts. -/
theorem conflict1161 (x : Fin 35 → ℝ)
    (h0 : form1449 x < 0)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : form807 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form689 x)
    (h8 : 0 < form687 x)
    (h9 : 0 < form522 x)
    (h10 : 0 < form515 x)
    (h11 : 0 < form238 x)
    (h12 : 0 ≤ form1194 x)
    (h13 : form1226 x ≤ 0)
    (h14 : 0 ≤ form1313 x)
    (h15 : 0 ≤ form1497 x)
    (h16 : form1644 x ≤ 0)
    (h17 : form1740 x ≤ 0)
    : False := by
  unfold form1449 form1020 form1013 form807 form731 form729 form717 form689 form687 form522 form515 form238 form1194 form1226 form1313 form1497 form1644 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 8 * h2 + 2 * h3 + 3 * h4 + 2 * h5 + 2 * h6 + 5 * h7 + 1 * h8 + 6 * h9 + 6 * h10 + 6 * h11 + 1 * h12 + 2 * h13 + 3 * h14 + 1 * h15 + 5 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1162 would falsify these necessary sign disjuncts. -/
theorem conflict1162 (x : Fin 35 → ℝ)
    (h0 : 0 < form1441 x)
    (h1 : form1024 x < 0)
    (h2 : form944 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form463 x)
    (h9 : 0 < form375 x)
    (h10 : 0 < form238 x)
    (h11 : form112 x < 0)
    (h12 : 0 < form41 x)
    (h13 : 0 < form39 x)
    (h14 : form1167 x ≤ 0)
    (h15 : form1368 x ≤ 0)
    (h16 : form1658 x ≤ 0)
    (h17 : 0 ≤ form1764 x)
    : False := by
  unfold form1441 form1024 form944 form731 form719 form717 form522 form515 form463 form375 form238 form112 form41 form39 form1167 form1368 form1658 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 2 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 2 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1163 would falsify these necessary sign disjuncts. -/
theorem conflict1163 (x : Fin 35 → ℝ)
    (h0 : 0 < form1417 x)
    (h1 : form1024 x < 0)
    (h2 : form944 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form463 x)
    (h9 : 0 < form375 x)
    (h10 : 0 < form238 x)
    (h11 : form112 x < 0)
    (h12 : 0 < form41 x)
    (h13 : 0 < form39 x)
    (h14 : form1167 x ≤ 0)
    (h15 : form1368 x ≤ 0)
    (h16 : form1658 x ≤ 0)
    (h17 : 0 ≤ form1764 x)
    : False := by
  unfold form1417 form1024 form944 form731 form719 form717 form522 form515 form463 form375 form238 form112 form41 form39 form1167 form1368 form1658 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 4 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 3 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 2 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1164 would falsify these necessary sign disjuncts. -/
theorem conflict1164 (x : Fin 35 → ℝ)
    (h0 : 0 < form1416 x)
    (h1 : 0 < form1069 x)
    (h2 : form1020 x < 0)
    (h3 : 0 < form1013 x)
    (h4 : form939 x < 0)
    (h5 : form892 x < 0)
    (h6 : 0 < form731 x)
    (h7 : 0 < form729 x)
    (h8 : 0 < form719 x)
    (h9 : 0 < form717 x)
    (h10 : 0 < form689 x)
    (h11 : 0 < form687 x)
    (h12 : 0 < form129 x)
    (h13 : form112 x < 0)
    (h14 : 0 < form41 x)
    (h15 : form1044 x ≤ 0)
    (h16 : 0 ≤ form1218 x)
    (h17 : form1220 x ≤ 0)
    : False := by
  unfold form1416 form1069 form1020 form1013 form939 form892 form731 form729 form719 form717 form689 form687 form129 form112 form41 form1044 form1218 form1220 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 4 * h2 + 2 * h3 + 2 * h4 + 1 * h5 + 3 * h6 + 3 * h7 + 2 * h8 + 2 * h9 + 2 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 2 * h14 + 1 * h15 + 2 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1165 would falsify these necessary sign disjuncts. -/
theorem conflict1165 (x : Fin 35 → ℝ)
    (h0 : 0 < form1383 x)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form689 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form238 x)
    (h10 : form1060 x ≤ 0)
    (h11 : form1068 x ≤ 0)
    (h12 : 0 ≤ form1108 x)
    (h13 : form1212 x ≤ 0)
    (h14 : form1226 x ≤ 0)
    (h15 : 0 ≤ form1313 x)
    (h16 : 0 ≤ form1384 x)
    (h17 : 0 ≤ form1765 x)
    : False := by
  unfold form1383 form1013 form731 form729 form719 form717 form689 form522 form515 form238 form1060 form1068 form1108 form1212 form1226 form1313 form1384 form1765 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 2 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 2 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1166 would falsify these necessary sign disjuncts. -/
theorem conflict1166 (x : Fin 35 → ℝ)
    (h0 : 0 < form1288 x)
    (h1 : form1060 x < 0)
    (h2 : 0 < form1029 x)
    (h3 : form1020 x < 0)
    (h4 : 0 < form1013 x)
    (h5 : form939 x < 0)
    (h6 : form892 x < 0)
    (h7 : 0 < form731 x)
    (h8 : 0 < form729 x)
    (h9 : 0 < form522 x)
    (h10 : 0 < form463 x)
    (h11 : form279 x < 0)
    (h12 : 0 < form155 x)
    (h13 : 0 < form129 x)
    (h14 : form112 x < 0)
    (h15 : form99 x < 0)
    (h16 : 0 < form41 x)
    (h17 : form1028 x ≤ 0)
    : False := by
  unfold form1288 form1060 form1029 form1020 form1013 form939 form892 form731 form729 form522 form463 form279 form155 form129 form112 form99 form41 form1028 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 6 * h3 + 4 * h4 + 2 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 3 * h9 + 2 * h10 + 1 * h11 + 2 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 3 * h16 + 2 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1167 would falsify these necessary sign disjuncts. -/
theorem conflict1167 (x : Fin 35 → ℝ)
    (h0 : form1226 x < 0)
    (h1 : form1209 x < 0)
    (h2 : 0 < form1065 x)
    (h3 : form1020 x < 0)
    (h4 : 0 < form1013 x)
    (h5 : 0 < form731 x)
    (h6 : 0 < form729 x)
    (h7 : 0 < form719 x)
    (h8 : 0 < form717 x)
    (h9 : 0 < form522 x)
    (h10 : 0 < form519 x)
    (h11 : 0 < form515 x)
    (h12 : 0 < form463 x)
    (h13 : 0 < form238 x)
    (h14 : form60 x < 0)
    (h15 : form1060 x ≤ 0)
    (h16 : 0 ≤ form1313 x)
    (h17 : form1740 x ≤ 0)
    : False := by
  unfold form1226 form1209 form1065 form1020 form1013 form731 form729 form719 form717 form522 form519 form515 form463 form238 form60 form1060 form1313 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 3 * h0 + 1 * h1 + 2 * h2 + 4 * h3 + 10 * h4 + 4 * h5 + 3 * h6 + 1 * h7 + 3 * h8 + 10 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 6 * h14 + 3 * h15 + 4 * h16 + 2 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1168 would falsify these necessary sign disjuncts. -/
theorem conflict1168 (x : Fin 35 → ℝ)
    (h0 : form1226 x < 0)
    (h1 : 0 < form1065 x)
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
    (h12 : 0 < form238 x)
    (h13 : form60 x < 0)
    (h14 : form1060 x ≤ 0)
    (h15 : form1220 x ≤ 0)
    (h16 : 0 ≤ form1313 x)
    (h17 : form1740 x ≤ 0)
    : False := by
  unfold form1226 form1065 form1020 form1013 form731 form729 form719 form717 form522 form519 form515 form463 form238 form60 form1060 form1220 form1313 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 3 * h0 + 3 * h1 + 4 * h2 + 12 * h3 + 4 * h4 + 4 * h5 + 1 * h6 + 4 * h7 + 13 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 8 * h13 + 4 * h14 + 1 * h15 + 4 * h16 + 2 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1169 would falsify these necessary sign disjuncts. -/
theorem conflict1169 (x : Fin 35 → ℝ)
    (h0 : form1226 x < 0)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form687 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form519 x)
    (h10 : 0 < form515 x)
    (h11 : 0 < form463 x)
    (h12 : 0 < form238 x)
    (h13 : form60 x < 0)
    (h14 : form1065 x ≤ 0)
    (h15 : form1204 x ≤ 0)
    (h16 : 0 ≤ form1313 x)
    (h17 : form1740 x ≤ 0)
    : False := by
  unfold form1226 form1020 form1013 form731 form729 form719 form717 form687 form522 form519 form515 form463 form238 form60 form1065 form1204 form1313 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 3 * h0 + 4 * h1 + 14 * h2 + 4 * h3 + 4 * h4 + 1 * h5 + 4 * h6 + 4 * h7 + 10 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 8 * h13 + 1 * h14 + 1 * h15 + 4 * h16 + 2 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1170 would falsify these necessary sign disjuncts. -/
theorem conflict1170 (x : Fin 35 → ℝ)
    (h0 : form1226 x < 0)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form687 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form519 x)
    (h10 : 0 < form515 x)
    (h11 : 0 < form463 x)
    (h12 : 0 < form238 x)
    (h13 : form60 x < 0)
    (h14 : form1065 x ≤ 0)
    (h15 : form1220 x ≤ 0)
    (h16 : 0 ≤ form1313 x)
    (h17 : form1740 x ≤ 0)
    : False := by
  unfold form1226 form1020 form1013 form731 form729 form719 form717 form687 form522 form519 form515 form463 form238 form60 form1065 form1220 form1313 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 3 * h0 + 4 * h1 + 12 * h2 + 4 * h3 + 4 * h4 + 1 * h5 + 4 * h6 + 4 * h7 + 9 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 8 * h13 + 1 * h14 + 1 * h15 + 4 * h16 + 2 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1171 would falsify these necessary sign disjuncts. -/
theorem conflict1171 (x : Fin 35 → ℝ)
    (h0 : 0 < form1185 x)
    (h1 : 0 < form1065 x)
    (h2 : 0 < form1013 x)
    (h3 : form939 x < 0)
    (h4 : 0 < form729 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form519 x)
    (h9 : 0 < form515 x)
    (h10 : 0 < form463 x)
    (h11 : form401 x < 0)
    (h12 : 0 < form375 x)
    (h13 : 0 < form41 x)
    (h14 : form1060 x ≤ 0)
    (h15 : form1068 x ≤ 0)
    (h16 : form1212 x ≤ 0)
    (h17 : form1380 x ≤ 0)
    : False := by
  unfold form1185 form1065 form1013 form939 form729 form717 form524 form522 form519 form515 form463 form401 form375 form41 form1060 form1068 form1212 form1380 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 6 * h6 + 12 * h7 + 4 * h8 + 3 * h9 + 7 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 3 * h14 + 1 * h15 + 3 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1172 would falsify these necessary sign disjuncts. -/
theorem conflict1172 (x : Fin 35 → ℝ)
    (h0 : 0 < form1154 x)
    (h1 : form1024 x < 0)
    (h2 : form944 x < 0)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form463 x)
    (h8 : 0 < form375 x)
    (h9 : 0 < form238 x)
    (h10 : form112 x < 0)
    (h11 : 0 < form41 x)
    (h12 : 0 < form39 x)
    (h13 : form1167 x ≤ 0)
    (h14 : form1368 x ≤ 0)
    (h15 : 0 ≤ form1560 x)
    (h16 : form1658 x ≤ 0)
    (h17 : 0 ≤ form1764 x)
    : False := by
  unfold form1154 form1024 form944 form719 form717 form522 form515 form463 form375 form238 form112 form41 form39 form1167 form1368 form1560 form1658 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 4 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 3 * h5 + 2 * h6 + 3 * h7 + 1 * h8 + 3 * h9 + 2 * h10 + 4 * h11 + 1 * h12 + 1 * h13 + 2 * h14 + 1 * h15 + 1 * h16 + 3 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1173 would falsify these necessary sign disjuncts. -/
theorem conflict1173 (x : Fin 35 → ℝ)
    (h0 : 0 < form1154 x)
    (h1 : form1024 x < 0)
    (h2 : form944 x < 0)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form463 x)
    (h8 : 0 < form375 x)
    (h9 : 0 < form238 x)
    (h10 : form112 x < 0)
    (h11 : 0 < form41 x)
    (h12 : 0 < form39 x)
    (h13 : form1167 x ≤ 0)
    (h14 : form1368 x ≤ 0)
    (h15 : 0 ≤ form1584 x)
    (h16 : form1658 x ≤ 0)
    (h17 : 0 ≤ form1764 x)
    : False := by
  unfold form1154 form1024 form944 form719 form717 form522 form515 form463 form375 form238 form112 form41 form39 form1167 form1368 form1584 form1658 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 4 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 2 * h6 + 2 * h7 + 1 * h8 + 3 * h9 + 2 * h10 + 4 * h11 + 1 * h12 + 1 * h13 + 2 * h14 + 1 * h15 + 1 * h16 + 3 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1174 would falsify these necessary sign disjuncts. -/
theorem conflict1174 (x : Fin 35 → ℝ)
    (h0 : form1109 x < 0)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : form892 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form687 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form515 x)
    (h10 : 0 < form504 x)
    (h11 : 0 < form463 x)
    (h12 : form401 x < 0)
    (h13 : 0 < form238 x)
    (h14 : form60 x < 0)
    (h15 : 0 ≤ form1028 x)
    (h16 : 0 ≤ form1313 x)
    (h17 : form1740 x ≤ 0)
    : False := by
  unfold form1109 form1020 form1013 form892 form731 form729 form717 form687 form522 form515 form504 form463 form401 form238 form60 form1028 form1313 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 2 * h14 + 1 * h15 + 1 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1175 would falsify these necessary sign disjuncts. -/
theorem conflict1175 (x : Fin 35 → ℝ)
    (h0 : 0 < form1101 x)
    (h1 : form1061 x < 0)
    (h2 : form1024 x < 0)
    (h3 : form1020 x < 0)
    (h4 : 0 < form719 x)
    (h5 : 0 < form689 x)
    (h6 : 0 < form504 x)
    (h7 : form401 x < 0)
    (h8 : 0 < form41 x)
    (h9 : 0 < form39 x)
    (h10 : form890 x ≤ 0)
    (h11 : form1044 x ≤ 0)
    (h12 : 0 ≤ form1060 x)
    (h13 : form1092 x ≤ 0)
    (h14 : 0 ≤ form1234 x)
    (h15 : 0 ≤ form1313 x)
    (h16 : 0 ≤ form1442 x)
    (h17 : form1740 x ≤ 0)
    : False := by
  unfold form1101 form1061 form1024 form1020 form719 form689 form504 form401 form41 form39 form890 form1044 form1060 form1092 form1234 form1313 form1442 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 3 * h0 + 1 * h1 + 2 * h2 + 2 * h3 + 4 * h4 + 2 * h5 + 1 * h6 + 2 * h7 + 7 * h8 + 2 * h9 + 4 * h10 + 1 * h11 + 1 * h12 + 2 * h13 + 3 * h14 + 1 * h15 + 1 * h16 + 3 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1176 would falsify these necessary sign disjuncts. -/
theorem conflict1176 (x : Fin 35 → ℝ)
    (h0 : form1100 x < 0)
    (h1 : form1065 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form510 x)
    (h9 : 0 < form463 x)
    (h10 : 0 < form375 x)
    (h11 : form62 x < 0)
    (h12 : 0 < form41 x)
    (h13 : 0 ≤ form907 x)
    (h14 : 0 ≤ form1044 x)
    (h15 : 0 ≤ form1066 x)
    (h16 : form1167 x ≤ 0)
    (h17 : form1212 x ≤ 0)
    : False := by
  unfold form1100 form1065 form731 form729 form719 form717 form524 form522 form510 form463 form375 form62 form41 form907 form1044 form1066 form1167 form1212 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1177 would falsify these necessary sign disjuncts. -/
theorem conflict1177 (x : Fin 35 → ℝ)
    (h0 : form1100 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form687 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form463 x)
    (h9 : form401 x < 0)
    (h10 : 0 < form375 x)
    (h11 : form62 x < 0)
    (h12 : form60 x < 0)
    (h13 : 0 < form41 x)
    (h14 : 0 < form6 x)
    (h15 : form1183 x ≤ 0)
    (h16 : 0 ≤ form1313 x)
    (h17 : 0 ≤ form1584 x)
    : False := by
  unfold form1100 form1013 form731 form729 form717 form687 form524 form522 form463 form401 form375 form62 form60 form41 form6 form1183 form1313 form1584 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 6 * h1 + 2 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 3 * h6 + 6 * h7 + 1 * h8 + 3 * h9 + 2 * h10 + 4 * h11 + 5 * h12 + 2 * h13 + 2 * h14 + 2 * h15 + 2 * h16 + 2 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1178 would falsify these necessary sign disjuncts. -/
theorem conflict1178 (x : Fin 35 → ℝ)
    (h0 : 0 < form1084 x)
    (h1 : form1063 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form535 x)
    (h7 : 0 < form524 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form515 x)
    (h10 : form401 x < 0)
    (h11 : form112 x < 0)
    (h12 : form62 x < 0)
    (h13 : 0 < form41 x)
    (h14 : form1068 x ≤ 0)
    (h15 : 0 ≤ form1313 x)
    (h16 : 0 ≤ form1584 x)
    (h17 : form1644 x ≤ 0)
    : False := by
  unfold form1084 form1063 form1013 form731 form729 form717 form535 form524 form522 form515 form401 form112 form62 form41 form1068 form1313 form1584 form1644 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 2 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1179 would falsify these necessary sign disjuncts. -/
theorem conflict1179 (x : Fin 35 → ℝ)
    (h0 : form1077 x < 0)
    (h1 : 0 < form1029 x)
    (h2 : form1020 x < 0)
    (h3 : 0 < form1013 x)
    (h4 : form892 x < 0)
    (h5 : form807 x < 0)
    (h6 : 0 < form731 x)
    (h7 : 0 < form729 x)
    (h8 : 0 < form717 x)
    (h9 : 0 < form687 x)
    (h10 : 0 < form522 x)
    (h11 : 0 < form515 x)
    (h12 : 0 < form504 x)
    (h13 : form60 x < 0)
    (h14 : 0 ≤ form1194 x)
    (h15 : form1226 x ≤ 0)
    (h16 : 0 ≤ form1313 x)
    (h17 : form1380 x ≤ 0)
    : False := by
  unfold form1077 form1029 form1020 form1013 form892 form807 form731 form729 form717 form687 form522 form515 form504 form60 form1194 form1226 form1313 form1380 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 6 * h2 + 18 * h3 + 2 * h4 + 4 * h5 + 8 * h6 + 8 * h7 + 8 * h8 + 8 * h9 + 16 * h10 + 1 * h11 + 1 * h12 + 15 * h13 + 3 * h14 + 3 * h15 + 5 * h16 + 2 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1180 would falsify these necessary sign disjuncts. -/
theorem conflict1180 (x : Fin 35 → ℝ)
    (h0 : 0 < form1069 x)
    (h1 : form1037 x < 0)
    (h2 : form1020 x < 0)
    (h3 : 0 < form1013 x)
    (h4 : form892 x < 0)
    (h5 : form807 x < 0)
    (h6 : 0 < form731 x)
    (h7 : 0 < form729 x)
    (h8 : 0 < form717 x)
    (h9 : 0 < form687 x)
    (h10 : 0 < form522 x)
    (h11 : 0 < form515 x)
    (h12 : 0 < form504 x)
    (h13 : form60 x < 0)
    (h14 : 0 ≤ form1194 x)
    (h15 : form1226 x ≤ 0)
    (h16 : 0 ≤ form1313 x)
    (h17 : form1380 x ≤ 0)
    : False := by
  unfold form1069 form1037 form1020 form1013 form892 form807 form731 form729 form717 form687 form522 form515 form504 form60 form1194 form1226 form1313 form1380 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 6 * h2 + 22 * h3 + 2 * h4 + 4 * h5 + 8 * h6 + 8 * h7 + 8 * h8 + 8 * h9 + 18 * h10 + 1 * h11 + 1 * h12 + 15 * h13 + 3 * h14 + 3 * h15 + 5 * h16 + 2 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1181 would falsify these necessary sign disjuncts. -/
theorem conflict1181 (x : Fin 35 → ℝ)
    (h0 : 0 < form1066 x)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form463 x)
    (h10 : form401 x < 0)
    (h11 : form112 x < 0)
    (h12 : 0 < form41 x)
    (h13 : form1060 x ≤ 0)
    (h14 : 0 ≤ form1084 x)
    (h15 : form1100 x ≤ 0)
    (h16 : form1292 x ≤ 0)
    (h17 : 0 ≤ form1313 x)
    : False := by
  unfold form1066 form1020 form1013 form731 form729 form719 form717 form522 form515 form463 form401 form112 form41 form1060 form1084 form1100 form1292 form1313 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 4 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 3 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 2 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1182 would falsify these necessary sign disjuncts. -/
theorem conflict1182 (x : Fin 35 → ℝ)
    (h0 : 0 < form1065 x)
    (h1 : form793 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form620 x)
    (h6 : 0 < form615 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form510 x)
    (h10 : form60 x < 0)
    (h11 : 0 < form41 x)
    (h12 : form1060 x ≤ 0)
    (h13 : form1068 x ≤ 0)
    (h14 : 0 ≤ form1124 x)
    (h15 : 0 ≤ form1194 x)
    (h16 : 0 ≤ form1247 x)
    (h17 : form1380 x ≤ 0)
    : False := by
  unfold form1065 form793 form731 form729 form717 form620 form615 form522 form515 form510 form60 form41 form1060 form1068 form1124 form1194 form1247 form1380 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 2 * h2 + 2 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 4 * h7 + 1 * h8 + 1 * h9 + 3 * h10 + 1 * h11 + 3 * h12 + 1 * h13 + 1 * h14 + 2 * h15 + 1 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1183 would falsify these necessary sign disjuncts. -/
theorem conflict1183 (x : Fin 35 → ℝ)
    (h0 : 0 < form1065 x)
    (h1 : form793 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form620 x)
    (h6 : 0 < form615 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form510 x)
    (h10 : form60 x < 0)
    (h11 : 0 < form41 x)
    (h12 : form1060 x ≤ 0)
    (h13 : form1068 x ≤ 0)
    (h14 : 0 ≤ form1124 x)
    (h15 : 0 ≤ form1194 x)
    (h16 : 0 ≤ form1335 x)
    (h17 : form1380 x ≤ 0)
    : False := by
  unfold form1065 form793 form731 form729 form717 form620 form615 form522 form515 form510 form60 form41 form1060 form1068 form1124 form1194 form1335 form1380 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 2 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 2 * h12 + 1 * h13 + 1 * h14 + 2 * h15 + 1 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1184 would falsify these necessary sign disjuncts. -/
theorem conflict1184 (x : Fin 35 → ℝ)
    (h0 : form1062 x < 0)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : form929 x < 0)
    (h4 : form892 x < 0)
    (h5 : 0 < form719 x)
    (h6 : 0 < form615 x)
    (h7 : 0 < form522 x)
    (h8 : form401 x < 0)
    (h9 : form112 x < 0)
    (h10 : 0 < form41 x)
    (h11 : form1044 x ≤ 0)
    (h12 : 0 ≤ form1124 x)
    (h13 : form1212 x ≤ 0)
    (h14 : 0 ≤ form1234 x)
    (h15 : 0 ≤ form1247 x)
    (h16 : 0 ≤ form1313 x)
    (h17 : 0 ≤ form1497 x)
    : False := by
  unfold form1062 form1020 form1013 form929 form892 form719 form615 form522 form401 form112 form41 form1044 form1124 form1212 form1234 form1247 form1313 form1497 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 8 * h1 + 10 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 3 * h7 + 2 * h8 + 1 * h9 + 4 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 3 * h14 + 1 * h15 + 1 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1185 would falsify these necessary sign disjuncts. -/
theorem conflict1185 (x : Fin 35 → ℝ)
    (h0 : form1060 x < 0)
    (h1 : form1046 x < 0)
    (h2 : form1020 x < 0)
    (h3 : 0 < form1013 x)
    (h4 : form895 x < 0)
    (h5 : form892 x < 0)
    (h6 : 0 < form719 x)
    (h7 : 0 < form522 x)
    (h8 : form401 x < 0)
    (h9 : 0 < form175 x)
    (h10 : form112 x < 0)
    (h11 : 0 < form41 x)
    (h12 : form1065 x ≤ 0)
    (h13 : 0 ≤ form1124 x)
    (h14 : form1212 x ≤ 0)
    (h15 : 0 ≤ form1234 x)
    (h16 : 0 ≤ form1313 x)
    (h17 : 0 ≤ form1497 x)
    : False := by
  unfold form1060 form1046 form1020 form1013 form895 form892 form719 form522 form401 form175 form112 form41 form1065 form1124 form1212 form1234 form1313 form1497 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 10 * h2 + 14 * h3 + 2 * h4 + 1 * h5 + 2 * h6 + 4 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 5 * h11 + 1 * h12 + 2 * h13 + 2 * h14 + 3 * h15 + 1 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1186 would falsify these necessary sign disjuncts. -/
theorem conflict1186 (x : Fin 35 → ℝ)
    (h0 : form1060 x < 0)
    (h1 : form1046 x < 0)
    (h2 : form1020 x < 0)
    (h3 : 0 < form1013 x)
    (h4 : form892 x < 0)
    (h5 : 0 < form719 x)
    (h6 : 0 < form522 x)
    (h7 : form401 x < 0)
    (h8 : 0 < form175 x)
    (h9 : form112 x < 0)
    (h10 : 0 < form41 x)
    (h11 : form895 x ≤ 0)
    (h12 : form1065 x ≤ 0)
    (h13 : 0 ≤ form1124 x)
    (h14 : form1212 x ≤ 0)
    (h15 : 0 ≤ form1234 x)
    (h16 : 0 ≤ form1313 x)
    (h17 : 0 ≤ form1497 x)
    : False := by
  unfold form1060 form1046 form1020 form1013 form892 form719 form522 form401 form175 form112 form41 form895 form1065 form1124 form1212 form1234 form1313 form1497 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 10 * h2 + 14 * h3 + 1 * h4 + 2 * h5 + 4 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 5 * h10 + 2 * h11 + 1 * h12 + 2 * h13 + 2 * h14 + 3 * h15 + 1 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1187 would falsify these necessary sign disjuncts. -/
theorem conflict1187 (x : Fin 35 → ℝ)
    (h0 : form1044 x < 0)
    (h1 : 0 < form1029 x)
    (h2 : form1020 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form689 x)
    (h8 : 0 < form687 x)
    (h9 : 0 < form522 x)
    (h10 : 0 < form515 x)
    (h11 : 0 < form463 x)
    (h12 : 0 < form238 x)
    (h13 : 0 < form129 x)
    (h14 : 0 < form41 x)
    (h15 : form890 x ≤ 0)
    (h16 : form1108 x ≤ 0)
    (h17 : 0 ≤ form1764 x)
    : False := by
  unfold form1044 form1029 form1020 form731 form729 form719 form717 form689 form687 form522 form515 form463 form238 form129 form41 form890 form1108 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 4 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 2 * h14 + 2 * h15 + 1 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1188 would falsify these necessary sign disjuncts. -/
theorem conflict1188 (x : Fin 35 → ℝ)
    (h0 : 0 < form1029 x)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : form892 x < 0)
    (h4 : form807 x < 0)
    (h5 : 0 < form731 x)
    (h6 : 0 < form729 x)
    (h7 : 0 < form717 x)
    (h8 : 0 < form687 x)
    (h9 : 0 < form522 x)
    (h10 : 0 < form515 x)
    (h11 : form60 x < 0)
    (h12 : 0 < form41 x)
    (h13 : form1028 x ≤ 0)
    (h14 : 0 ≤ form1178 x)
    (h15 : 0 ≤ form1194 x)
    (h16 : form1292 x ≤ 0)
    (h17 : 0 ≤ form1313 x)
    : False := by
  unfold form1029 form1020 form1013 form892 form807 form731 form729 form717 form687 form522 form515 form60 form41 form1028 form1178 form1194 form1292 form1313 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 4 * h1 + 10 * h2 + 1 * h3 + 4 * h4 + 2 * h5 + 2 * h6 + 2 * h7 + 2 * h8 + 8 * h9 + 1 * h10 + 3 * h11 + 3 * h12 + 1 * h13 + 1 * h14 + 2 * h15 + 2 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1189 would falsify these necessary sign disjuncts. -/
theorem conflict1189 (x : Fin 35 → ℝ)
    (h0 : 0 < form1029 x)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : form892 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form687 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form515 x)
    (h10 : 0 < form463 x)
    (h11 : form401 x < 0)
    (h12 : 0 < form238 x)
    (h13 : 0 < form41 x)
    (h14 : form1028 x ≤ 0)
    (h15 : form1188 x ≤ 0)
    (h16 : 0 ≤ form1313 x)
    (h17 : form1740 x ≤ 0)
    : False := by
  unfold form1029 form1020 form1013 form892 form731 form729 form717 form687 form522 form515 form463 form401 form238 form41 form1028 form1188 form1313 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 6 * h1 + 8 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 4 * h8 + 2 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 3 * h13 + 1 * h14 + 2 * h15 + 1 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1190 would falsify these necessary sign disjuncts. -/
theorem conflict1190 (x : Fin 35 → ℝ)
    (h0 : 0 < form1029 x)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form689 x)
    (h7 : 0 < form687 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form515 x)
    (h10 : 0 < form510 x)
    (h11 : 0 < form463 x)
    (h12 : 0 < form129 x)
    (h13 : form60 x < 0)
    (h14 : 0 < form41 x)
    (h15 : form1028 x ≤ 0)
    (h16 : form1380 x ≤ 0)
    (h17 : form1636 x ≤ 0)
    : False := by
  unfold form1029 form1013 form731 form729 form719 form717 form689 form687 form522 form515 form510 form463 form129 form60 form41 form1028 form1380 form1636 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 2 * h15 + 1 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1191 would falsify these necessary sign disjuncts. -/
theorem conflict1191 (x : Fin 35 → ℝ)
    (h0 : 0 < form1029 x)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form689 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form510 x)
    (h8 : form401 x < 0)
    (h9 : form62 x < 0)
    (h10 : 0 < form41 x)
    (h11 : form1028 x ≤ 0)
    (h12 : form1065 x ≤ 0)
    (h13 : 0 ≤ form1313 x)
    (h14 : 0 ≤ form1442 x)
    (h15 : form1444 x ≤ 0)
    (h16 : form1497 x ≤ 0)
    (h17 : form1644 x ≤ 0)
    : False := by
  unfold form1029 form1013 form719 form689 form524 form522 form515 form510 form401 form62 form41 form1028 form1065 form1313 form1442 form1444 form1497 form1644 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 4 * h1 + 2 * h2 + 4 * h3 + 4 * h4 + 4 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 5 * h9 + 3 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 2 * h14 + 1 * h15 + 1 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1192 would falsify these necessary sign disjuncts. -/
theorem conflict1192 (x : Fin 35 → ℝ)
    (h0 : 0 < form1029 x)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form689 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form510 x)
    (h8 : form401 x < 0)
    (h9 : form62 x < 0)
    (h10 : 0 < form41 x)
    (h11 : form1028 x ≤ 0)
    (h12 : form1065 x ≤ 0)
    (h13 : 0 ≤ form1313 x)
    (h14 : 0 ≤ form1442 x)
    (h15 : form1460 x ≤ 0)
    (h16 : form1497 x ≤ 0)
    (h17 : form1644 x ≤ 0)
    : False := by
  unfold form1029 form1013 form719 form689 form524 form522 form515 form510 form401 form62 form41 form1028 form1065 form1313 form1442 form1460 form1497 form1644 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 4 * h3 + 4 * h4 + 3 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 5 * h9 + 3 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 2 * h14 + 1 * h15 + 1 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1193 would falsify these necessary sign disjuncts. -/
theorem conflict1193 (x : Fin 35 → ℝ)
    (h0 : form1024 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form689 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form238 x)
    (h10 : form112 x < 0)
    (h11 : form62 x < 0)
    (h12 : form1060 x ≤ 0)
    (h13 : 0 ≤ form1084 x)
    (h14 : form1100 x ≤ 0)
    (h15 : form1154 x ≤ 0)
    (h16 : 0 ≤ form1313 x)
    (h17 : form1644 x ≤ 0)
    : False := by
  unfold form1024 form1013 form731 form729 form719 form717 form689 form522 form515 form238 form112 form62 form1060 form1084 form1100 form1154 form1313 form1644 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 2 * h2 + 2 * h3 + 1 * h4 + 2 * h5 + 2 * h6 + 4 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 3 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1194 would falsify these necessary sign disjuncts. -/
theorem conflict1194 (x : Fin 35 → ℝ)
    (h0 : form1024 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form687 x)
    (h6 : 0 < form522 x)
    (h7 : form401 x < 0)
    (h8 : 0 < form175 x)
    (h9 : form62 x < 0)
    (h10 : form60 x < 0)
    (h11 : 0 < form41 x)
    (h12 : 0 < form39 x)
    (h13 : form1065 x ≤ 0)
    (h14 : form1068 x ≤ 0)
    (h15 : 0 ≤ form1124 x)
    (h16 : 0 ≤ form1313 x)
    (h17 : form1636 x ≤ 0)
    : False := by
  unfold form1024 form731 form729 form719 form717 form687 form522 form401 form175 form62 form60 form41 form39 form1065 form1068 form1124 form1313 form1636 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 2 * h10 + 3 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1195 would falsify these necessary sign disjuncts. -/
theorem conflict1195 (x : Fin 35 → ℝ)
    (h0 : form1024 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form463 x)
    (h7 : form401 x < 0)
    (h8 : 0 < form375 x)
    (h9 : form62 x < 0)
    (h10 : 0 < form41 x)
    (h11 : 0 < form39 x)
    (h12 : form1065 x ≤ 0)
    (h13 : form1068 x ≤ 0)
    (h14 : 0 ≤ form1124 x)
    (h15 : form1167 x ≤ 0)
    (h16 : form1212 x ≤ 0)
    (h17 : 0 ≤ form1313 x)
    : False := by
  unfold form1024 form731 form729 form719 form717 form522 form463 form401 form375 form62 form41 form39 form1065 form1068 form1124 form1167 form1212 form1313 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 6 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 5 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1196 would falsify these necessary sign disjuncts. -/
theorem conflict1196 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : form807 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form689 x)
    (h7 : 0 < form687 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form515 x)
    (h10 : 0 < form238 x)
    (h11 : 0 ≤ form1194 x)
    (h12 : form1226 x ≤ 0)
    (h13 : 0 ≤ form1313 x)
    (h14 : form1460 x ≤ 0)
    (h15 : 0 ≤ form1497 x)
    (h16 : form1644 x ≤ 0)
    (h17 : form1740 x ≤ 0)
    : False := by
  unfold form1020 form1013 form807 form731 form729 form717 form689 form687 form522 form515 form238 form1194 form1226 form1313 form1460 form1497 form1644 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 10 * h1 + 2 * h2 + 3 * h3 + 3 * h4 + 3 * h5 + 7 * h6 + 3 * h7 + 8 * h8 + 8 * h9 + 8 * h10 + 1 * h11 + 2 * h12 + 3 * h13 + 1 * h14 + 1 * h15 + 7 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1197 would falsify these necessary sign disjuncts. -/
theorem conflict1197 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : form807 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form687 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form238 x)
    (h10 : form60 x < 0)
    (h11 : 0 < form41 x)
    (h12 : form1100 x ≤ 0)
    (h13 : form1159 x ≤ 0)
    (h14 : 0 ≤ form1194 x)
    (h15 : 0 ≤ form1313 x)
    (h16 : 0 ≤ form1560 x)
    (h17 : form1740 x ≤ 0)
    : False := by
  unfold form1020 form1013 form807 form731 form729 form717 form687 form522 form515 form238 form60 form41 form1100 form1159 form1194 form1313 form1560 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 6 * h1 + 2 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 2 * h6 + 5 * h7 + 1 * h8 + 1 * h9 + 4 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1198 would falsify these necessary sign disjuncts. -/
theorem conflict1198 (x : Fin 35 → ℝ)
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
    (h10 : form401 x < 0)
    (h11 : 0 < form238 x)
    (h12 : form60 x < 0)
    (h13 : 0 < form41 x)
    (h14 : form1100 x ≤ 0)
    (h15 : 0 ≤ form1313 x)
    (h16 : form1636 x ≤ 0)
    (h17 : form1740 x ≤ 0)
    : False := by
  unfold form1020 form1013 form731 form729 form719 form717 form689 form687 form522 form515 form401 form238 form60 form41 form1100 form1313 form1636 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 4 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 2 * h9 + 1 * h10 + 2 * h11 + 2 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 2 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1199 would falsify these necessary sign disjuncts. -/
theorem conflict1199 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form689 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form129 x)
    (h10 : form112 x < 0)
    (h11 : form60 x < 0)
    (h12 : 0 < form41 x)
    (h13 : form1060 x ≤ 0)
    (h14 : 0 ≤ form1092 x)
    (h15 : form1100 x ≤ 0)
    (h16 : 0 ≤ form1218 x)
    (h17 : form1740 x ≤ 0)
    : False := by
  unfold form1020 form1013 form731 form729 form719 form717 form689 form522 form515 form129 form112 form60 form41 form1060 form1092 form1100 form1218 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 2 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 2 * h11 + 1 * h12 + 2 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

#print axioms conflict1199
end E827Upper.Hard34352390144
