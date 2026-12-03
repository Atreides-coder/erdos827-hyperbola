module

public import Proof.HardForms34352390144
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace E827Upper.Hard34352390144
set_option maxHeartbeats 0
set_option maxRecDepth 20000

/-- Falsifying clause 1300 would falsify these necessary sign disjuncts. -/
theorem conflict1300 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form689 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form463 x)
    (h9 : form401 x < 0)
    (h10 : form62 x < 0)
    (h11 : 0 < form41 x)
    (h12 : 0 < form39 x)
    (h13 : form1060 x ≤ 0)
    (h14 : 0 ≤ form1092 x)
    (h15 : form1100 x ≤ 0)
    (h16 : 0 ≤ form1210 x)
    (h17 : form1212 x ≤ 0)
    (h18 : form1292 x ≤ 0)
    : False := by
  unfold form1020 form731 form729 form719 form717 form689 form522 form515 form463 form401 form62 form41 form39 form1060 form1092 form1100 form1210 form1212 form1292 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 3 * h11 + 3 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1301 would falsify these necessary sign disjuncts. -/
theorem conflict1301 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form689 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form238 x)
    (h9 : 0 < form129 x)
    (h10 : form112 x < 0)
    (h11 : form60 x < 0)
    (h12 : 0 < form41 x)
    (h13 : 0 < form39 x)
    (h14 : form1060 x ≤ 0)
    (h15 : 0 ≤ form1092 x)
    (h16 : form1100 x ≤ 0)
    (h17 : 0 ≤ form1321 x)
    (h18 : form1740 x ≤ 0)
    : False := by
  unfold form1020 form731 form729 form719 form717 form689 form522 form515 form238 form129 form112 form60 form41 form39 form1060 form1092 form1100 form1321 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 2 * h2 + 2 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 2 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 2 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1302 would falsify these necessary sign disjuncts. -/
theorem conflict1302 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form689 x)
    (h6 : 0 < form515 x)
    (h7 : form112 x < 0)
    (h8 : form62 x < 0)
    (h9 : 0 < form41 x)
    (h10 : 0 < form39 x)
    (h11 : form1044 x ≤ 0)
    (h12 : form1060 x ≤ 0)
    (h13 : 0 ≤ form1092 x)
    (h14 : form1100 x ≤ 0)
    (h15 : form1154 x ≤ 0)
    (h16 : 0 ≤ form1210 x)
    (h17 : form1212 x ≤ 0)
    (h18 : 0 ≤ form1234 x)
    : False := by
  unfold form1020 form731 form729 form719 form717 form689 form515 form112 form62 form41 form39 form1044 form1060 form1092 form1100 form1154 form1210 form1212 form1234 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 6 * h0 + 2 * h1 + 2 * h2 + 3 * h3 + 2 * h4 + 3 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 3 * h9 + 4 * h10 + 1 * h11 + 2 * h12 + 2 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 2 * h17 + 2 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1303 would falsify these necessary sign disjuncts. -/
theorem conflict1303 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : form939 x < 0)
    (h2 : 0 < form719 x)
    (h3 : 0 < form689 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form519 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form463 x)
    (h9 : form401 x < 0)
    (h10 : 0 < form238 x)
    (h11 : form112 x < 0)
    (h12 : 0 < form41 x)
    (h13 : form1060 x ≤ 0)
    (h14 : form1084 x ≤ 0)
    (h15 : 0 ≤ form1124 x)
    (h16 : 0 ≤ form1327 x)
    (h17 : 0 ≤ form1442 x)
    (h18 : form1644 x ≤ 0)
    : False := by
  unfold form1013 form939 form719 form689 form524 form522 form519 form515 form463 form401 form238 form112 form41 form1060 form1084 form1124 form1327 form1442 form1644 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 4 * h1 + 1 * h2 + 1 * h3 + 5 * h4 + 8 * h5 + 3 * h6 + 4 * h7 + 3 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 3 * h13 + 2 * h14 + 3 * h15 + 1 * h16 + 1 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1304 would falsify these necessary sign disjuncts. -/
theorem conflict1304 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : form939 x < 0)
    (h2 : 0 < form719 x)
    (h3 : 0 < form689 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form519 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form463 x)
    (h9 : form401 x < 0)
    (h10 : 0 < form238 x)
    (h11 : form112 x < 0)
    (h12 : 0 < form41 x)
    (h13 : form1060 x ≤ 0)
    (h14 : form1084 x ≤ 0)
    (h15 : 0 ≤ form1124 x)
    (h16 : 0 ≤ form1442 x)
    (h17 : 0 ≤ form1542 x)
    (h18 : form1644 x ≤ 0)
    : False := by
  unfold form1013 form939 form719 form689 form524 form522 form519 form515 form463 form401 form238 form112 form41 form1060 form1084 form1124 form1442 form1542 form1644 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 2 * h3 + 3 * h4 + 4 * h5 + 1 * h6 + 4 * h7 + 1 * h8 + 2 * h9 + 3 * h10 + 1 * h11 + 2 * h12 + 1 * h13 + 2 * h14 + 3 * h15 + 1 * h16 + 1 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1305 would falsify these necessary sign disjuncts. -/
theorem conflict1305 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : form939 x < 0)
    (h2 : 0 < form719 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form463 x)
    (h7 : form401 x < 0)
    (h8 : form112 x < 0)
    (h9 : 0 < form41 x)
    (h10 : form1028 x ≤ 0)
    (h11 : form1060 x ≤ 0)
    (h12 : form1084 x ≤ 0)
    (h13 : 0 ≤ form1124 x)
    (h14 : form1212 x ≤ 0)
    (h15 : 0 ≤ form1234 x)
    (h16 : 0 ≤ form1313 x)
    (h17 : 0 ≤ form1418 x)
    (h18 : 0 ≤ form1584 x)
    : False := by
  unfold form1013 form939 form719 form524 form522 form515 form463 form401 form112 form41 form1028 form1060 form1084 form1124 form1212 form1234 form1313 form1418 form1584 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 4 * h1 + 1 * h2 + 4 * h3 + 5 * h4 + 1 * h5 + 2 * h6 + 3 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 2 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1306 would falsify these necessary sign disjuncts. -/
theorem conflict1306 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form689 x)
    (h6 : 0 < form687 x)
    (h7 : 0 < form524 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form515 x)
    (h10 : 0 < form463 x)
    (h11 : form401 x < 0)
    (h12 : 0 < form238 x)
    (h13 : form112 x < 0)
    (h14 : form62 x < 0)
    (h15 : 0 ≤ form1092 x)
    (h16 : form1100 x ≤ 0)
    (h17 : form1188 x ≤ 0)
    (h18 : 0 ≤ form1313 x)
    : False := by
  unfold form1013 form731 form729 form719 form717 form689 form687 form524 form522 form515 form463 form401 form238 form112 form62 form1092 form1100 form1188 form1313 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 2 * h7 + 2 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 2 * h14 + 1 * h15 + 1 * h16 + 2 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1307 would falsify these necessary sign disjuncts. -/
theorem conflict1307 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form689 x)
    (h6 : 0 < form687 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form463 x)
    (h10 : form401 x < 0)
    (h11 : 0 < form375 x)
    (h12 : 0 < form238 x)
    (h13 : form112 x < 0)
    (h14 : 0 < form41 x)
    (h15 : form1028 x ≤ 0)
    (h16 : 0 ≤ form1084 x)
    (h17 : 0 ≤ form1313 x)
    (h18 : form1510 x ≤ 0)
    : False := by
  unfold form1013 form731 form729 form719 form717 form689 form687 form522 form515 form463 form401 form375 form238 form112 form41 form1028 form1084 form1313 form1510 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 3 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 2 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 2 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1308 would falsify these necessary sign disjuncts. -/
theorem conflict1308 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form689 x)
    (h6 : 0 < form687 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form463 x)
    (h10 : form401 x < 0)
    (h11 : 0 < form375 x)
    (h12 : 0 < form238 x)
    (h13 : form112 x < 0)
    (h14 : 0 ≤ form1092 x)
    (h15 : form1100 x ≤ 0)
    (h16 : 0 ≤ form1313 x)
    (h17 : form1644 x ≤ 0)
    (h18 : 0 ≤ form1766 x)
    : False := by
  unfold form1013 form731 form729 form719 form717 form689 form687 form522 form515 form463 form401 form375 form238 form112 form1092 form1100 form1313 form1644 form1766 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 4 * h5 + 1 * h6 + 2 * h7 + 4 * h8 + 1 * h9 + 3 * h10 + 2 * h11 + 5 * h12 + 3 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 2 * h17 + 2 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1309 would falsify these necessary sign disjuncts. -/
theorem conflict1309 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form689 x)
    (h6 : 0 < form687 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form463 x)
    (h10 : form401 x < 0)
    (h11 : 0 < form238 x)
    (h12 : form112 x < 0)
    (h13 : form60 x < 0)
    (h14 : 0 < form41 x)
    (h15 : 0 ≤ form1092 x)
    (h16 : form1100 x ≤ 0)
    (h17 : 0 ≤ form1210 x)
    (h18 : 0 ≤ form1606 x)
    : False := by
  unfold form1013 form731 form729 form719 form717 form689 form687 form522 form515 form463 form401 form238 form112 form60 form41 form1092 form1100 form1210 form1606 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 2 * h7 + 2 * h8 + 1 * h9 + 3 * h10 + 1 * h11 + 3 * h12 + 2 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 2 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1310 would falsify these necessary sign disjuncts. -/
theorem conflict1310 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form689 x)
    (h6 : 0 < form687 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form463 x)
    (h10 : form401 x < 0)
    (h11 : 0 < form238 x)
    (h12 : form112 x < 0)
    (h13 : 0 ≤ form1092 x)
    (h14 : form1100 x ≤ 0)
    (h15 : 0 ≤ form1313 x)
    (h16 : form1468 x ≤ 0)
    (h17 : form1644 x ≤ 0)
    (h18 : 0 ≤ form1757 x)
    : False := by
  unfold form1013 form731 form729 form719 form717 form689 form687 form522 form515 form463 form401 form238 form112 form1092 form1100 form1313 form1468 form1644 form1757 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 2 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 2 * h16 + 2 * h17 + 2 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1311 would falsify these necessary sign disjuncts. -/
theorem conflict1311 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form689 x)
    (h6 : 0 < form687 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form463 x)
    (h10 : form401 x < 0)
    (h11 : 0 < form238 x)
    (h12 : form112 x < 0)
    (h13 : 0 ≤ form1092 x)
    (h14 : form1100 x ≤ 0)
    (h15 : 0 ≤ form1313 x)
    (h16 : form1468 x ≤ 0)
    (h17 : form1644 x ≤ 0)
    (h18 : 0 ≤ form1765 x)
    : False := by
  unfold form1013 form731 form729 form719 form717 form689 form687 form522 form515 form463 form401 form238 form112 form1092 form1100 form1313 form1468 form1644 form1765 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 2 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 3 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 2 * h16 + 2 * h17 + 2 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1312 would falsify these necessary sign disjuncts. -/
theorem conflict1312 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form689 x)
    (h6 : 0 < form687 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form515 x)
    (h9 : form401 x < 0)
    (h10 : 0 < form238 x)
    (h11 : form112 x < 0)
    (h12 : 0 < form41 x)
    (h13 : 0 ≤ form1092 x)
    (h14 : form1100 x ≤ 0)
    (h15 : 0 ≤ form1210 x)
    (h16 : form1212 x ≤ 0)
    (h17 : 0 ≤ form1234 x)
    (h18 : 0 ≤ form1757 x)
    : False := by
  unfold form1013 form731 form729 form719 form717 form689 form687 form522 form515 form401 form238 form112 form41 form1092 form1100 form1210 form1212 form1234 form1757 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 3 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 2 * h16 + 1 * h17 + 2 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1313 would falsify these necessary sign disjuncts. -/
theorem conflict1313 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form689 x)
    (h6 : 0 < form687 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form515 x)
    (h9 : form401 x < 0)
    (h10 : 0 < form238 x)
    (h11 : form112 x < 0)
    (h12 : 0 < form41 x)
    (h13 : 0 ≤ form1092 x)
    (h14 : form1100 x ≤ 0)
    (h15 : 0 ≤ form1210 x)
    (h16 : form1212 x ≤ 0)
    (h17 : 0 ≤ form1234 x)
    (h18 : 0 ≤ form1765 x)
    : False := by
  unfold form1013 form731 form729 form719 form717 form689 form687 form522 form515 form401 form238 form112 form41 form1092 form1100 form1210 form1212 form1234 form1765 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 3 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 3 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 2 * h16 + 1 * h17 + 2 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1314 would falsify these necessary sign disjuncts. -/
theorem conflict1314 (x : Fin 35 → ℝ)
    (h0 : form939 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form689 x)
    (h6 : 0 < form687 x)
    (h7 : 0 < form524 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form519 x)
    (h10 : 0 < form515 x)
    (h11 : 0 < form463 x)
    (h12 : form401 x < 0)
    (h13 : form112 x < 0)
    (h14 : form62 x < 0)
    (h15 : form60 x < 0)
    (h16 : 0 < form41 x)
    (h17 : 0 < form39 x)
    (h18 : 0 ≤ form1778 x)
    : False := by
  unfold form939 form731 form729 form719 form717 form689 form687 form524 form522 form519 form515 form463 form401 form112 form62 form60 form41 form39 form1778 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 3 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 2 * h15 + 1 * h16 + 1 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1315 would falsify these necessary sign disjuncts. -/
theorem conflict1315 (x : Fin 35 → ℝ)
    (h0 : form939 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form689 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form519 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form463 x)
    (h8 : form401 x < 0)
    (h9 : 0 < form375 x)
    (h10 : 0 < form238 x)
    (h11 : 0 < form175 x)
    (h12 : form112 x < 0)
    (h13 : form62 x < 0)
    (h14 : 0 < form41 x)
    (h15 : form1060 x ≤ 0)
    (h16 : 0 ≤ form1289 x)
    (h17 : form1313 x ≤ 0)
    (h18 : form1644 x ≤ 0)
    : False := by
  unfold form939 form719 form689 form524 form522 form519 form515 form463 form401 form375 form238 form175 form112 form62 form41 form1060 form1289 form1313 form1644 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 2 * h2 + 4 * h3 + 6 * h4 + 4 * h5 + 3 * h6 + 3 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 2 * h13 + 1 * h14 + 2 * h15 + 1 * h16 + 1 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1316 would falsify these necessary sign disjuncts. -/
theorem conflict1316 (x : Fin 35 → ℝ)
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
    (h11 : form401 x < 0)
    (h12 : 0 < form238 x)
    (h13 : form112 x < 0)
    (h14 : form62 x < 0)
    (h15 : form60 x < 0)
    (h16 : 0 < form41 x)
    (h17 : 0 < form39 x)
    (h18 : 0 ≤ form1817 x)
    : False := by
  unfold form731 form729 form719 form717 form689 form687 form524 form522 form519 form515 form463 form401 form238 form112 form62 form60 form41 form39 form1817 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 2 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 2 * h14 + 2 * h15 + 1 * h16 + 1 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1317 would falsify these necessary sign disjuncts. -/
theorem conflict1317 (x : Fin 35 → ℝ)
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
    (h12 : 0 < form129 x)
    (h13 : form112 x < 0)
    (h14 : form62 x < 0)
    (h15 : form60 x < 0)
    (h16 : 0 < form41 x)
    (h17 : 0 < form39 x)
    (h18 : form1428 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form689 form687 form524 form522 form519 form515 form463 form238 form129 form112 form62 form60 form41 form39 form1428 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1318 would falsify these necessary sign disjuncts. -/
theorem conflict1318 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form689 x)
    (h5 : 0 < form687 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form519 x)
    (h9 : 0 < form463 x)
    (h10 : form401 x < 0)
    (h11 : 0 < form375 x)
    (h12 : 0 < form175 x)
    (h13 : 0 < form129 x)
    (h14 : form62 x < 0)
    (h15 : form60 x < 0)
    (h16 : 0 < form41 x)
    (h17 : 0 < form39 x)
    (h18 : form1396 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form689 form687 form524 form522 form519 form463 form401 form375 form175 form129 form62 form60 form41 form39 form1396 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 3 * h14 + 2 * h15 + 2 * h16 + 1 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1319 would falsify these necessary sign disjuncts. -/
theorem conflict1319 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form689 x)
    (h5 : 0 < form687 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form519 x)
    (h9 : 0 < form463 x)
    (h10 : form401 x < 0)
    (h11 : 0 < form375 x)
    (h12 : 0 < form175 x)
    (h13 : 0 < form129 x)
    (h14 : form62 x < 0)
    (h15 : form60 x < 0)
    (h16 : 0 < form41 x)
    (h17 : 0 < form39 x)
    (h18 : form1420 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form689 form687 form524 form522 form519 form463 form401 form375 form175 form129 form62 form60 form41 form39 form1420 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 3 * h6 + 3 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 3 * h14 + 2 * h15 + 2 * h16 + 1 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1320 would falsify these necessary sign disjuncts. -/
theorem conflict1320 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form717 x)
    (h3 : 0 < form689 x)
    (h4 : 0 < form687 x)
    (h5 : 0 < form620 x)
    (h6 : 0 < form615 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form238 x)
    (h10 : 0 < form39 x)
    (h11 : form890 x ≤ 0)
    (h12 : form1044 x ≤ 0)
    (h13 : 0 ≤ form1092 x)
    (h14 : form1226 x ≤ 0)
    (h15 : 0 ≤ form1313 x)
    (h16 : 0 ≤ form1550 x)
    (h17 : form1740 x ≤ 0)
    (h18 : 0 ≤ form1757 x)
    : False := by
  unfold form731 form729 form717 form689 form687 form620 form615 form522 form515 form238 form39 form890 form1044 form1092 form1226 form1313 form1550 form1740 form1757 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 3 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 2 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1321 would falsify these necessary sign disjuncts. -/
theorem conflict1321 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form717 x)
    (h3 : 0 < form689 x)
    (h4 : 0 < form687 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form463 x)
    (h8 : form401 x < 0)
    (h9 : 0 < form238 x)
    (h10 : 0 < form129 x)
    (h11 : form112 x < 0)
    (h12 : 0 < form41 x)
    (h13 : 0 < form39 x)
    (h14 : 0 ≤ form1044 x)
    (h15 : form1076 x ≤ 0)
    (h16 : 0 ≤ form1497 x)
    (h17 : form1644 x ≤ 0)
    (h18 : form1658 x ≤ 0)
    : False := by
  unfold form731 form729 form717 form689 form687 form522 form515 form463 form401 form238 form129 form112 form41 form39 form1044 form1076 form1497 form1644 form1658 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 3 * h6 + 1 * h7 + 1 * h8 + 3 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 3 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1322 would falsify these necessary sign disjuncts. -/
theorem conflict1322 (x : Fin 35 → ℝ)
    (h0 : 0 < form1758 x)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form689 x)
    (h7 : 0 < form687 x)
    (h8 : 0 < form620 x)
    (h9 : 0 < form522 x)
    (h10 : 0 < form515 x)
    (h11 : 0 < form463 x)
    (h12 : form401 x < 0)
    (h13 : 0 < form375 x)
    (h14 : 0 < form238 x)
    (h15 : form112 x < 0)
    (h16 : 0 ≤ form1092 x)
    (h17 : form1100 x ≤ 0)
    (h18 : 0 ≤ form1313 x)
    (h19 : form1644 x ≤ 0)
    : False := by
  unfold form1758 form1013 form731 form729 form719 form717 form689 form687 form620 form522 form515 form463 form401 form375 form238 form112 form1092 form1100 form1313 form1644 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 4 * h6 + 1 * h7 + 2 * h8 + 2 * h9 + 4 * h10 + 1 * h11 + 3 * h12 + 2 * h13 + 3 * h14 + 3 * h15 + 1 * h16 + 1 * h17 + 1 * h18 + 2 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1323 would falsify these necessary sign disjuncts. -/
theorem conflict1323 (x : Fin 35 → ℝ)
    (h0 : form1740 x < 0)
    (h1 : form1344 x < 0)
    (h2 : form939 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form689 x)
    (h8 : 0 < form524 x)
    (h9 : 0 < form522 x)
    (h10 : 0 < form519 x)
    (h11 : 0 < form515 x)
    (h12 : 0 < form375 x)
    (h13 : 0 < form238 x)
    (h14 : 0 < form41 x)
    (h15 : form1060 x ≤ 0)
    (h16 : form1100 x ≤ 0)
    (h17 : form1212 x ≤ 0)
    (h18 : 0 ≤ form1376 x)
    (h19 : 0 ≤ form1384 x)
    : False := by
  unfold form1740 form1344 form939 form731 form729 form719 form717 form689 form524 form522 form519 form515 form375 form238 form41 form1060 form1100 form1212 form1376 form1384 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 10 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 9 * h5 + 1 * h6 + 8 * h7 + 8 * h8 + 4 * h9 + 4 * h10 + 12 * h11 + 1 * h12 + 9 * h13 + 1 * h14 + 3 * h15 + 1 * h16 + 3 * h17 + 1 * h18 + 5 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1324 would falsify these necessary sign disjuncts. -/
theorem conflict1324 (x : Fin 35 → ℝ)
    (h0 : form1740 x < 0)
    (h1 : form1191 x < 0)
    (h2 : form1020 x < 0)
    (h3 : 0 < form1013 x)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form719 x)
    (h7 : 0 < form717 x)
    (h8 : 0 < form689 x)
    (h9 : 0 < form522 x)
    (h10 : 0 < form515 x)
    (h11 : form401 x < 0)
    (h12 : 0 < form238 x)
    (h13 : form112 x < 0)
    (h14 : 0 < form41 x)
    (h15 : 0 ≤ form1092 x)
    (h16 : form1100 x ≤ 0)
    (h17 : form1188 x ≤ 0)
    (h18 : 0 ≤ form1210 x)
    (h19 : 0 ≤ form1234 x)
    : False := by
  unfold form1740 form1191 form1020 form1013 form731 form729 form719 form717 form689 form522 form515 form401 form238 form112 form41 form1092 form1100 form1188 form1210 form1234 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 4 * h2 + 6 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 3 * h8 + 1 * h9 + 3 * h10 + 1 * h11 + 3 * h12 + 2 * h13 + 3 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 1 * h18 + 1 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1325 would falsify these necessary sign disjuncts. -/
theorem conflict1325 (x : Fin 35 → ℝ)
    (h0 : form1740 x < 0)
    (h1 : form1109 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form504 x)
    (h8 : 0 < form463 x)
    (h9 : 0 < form375 x)
    (h10 : 0 < form238 x)
    (h11 : 0 < form129 x)
    (h12 : 0 < form41 x)
    (h13 : 0 < form39 x)
    (h14 : form890 x ≤ 0)
    (h15 : 0 ≤ form1108 x)
    (h16 : form1167 x ≤ 0)
    (h17 : form1406 x ≤ 0)
    (h18 : form1658 x ≤ 0)
    (h19 : 0 ≤ form1752 x)
    : False := by
  unfold form1740 form1109 form731 form729 form717 form522 form515 form504 form463 form375 form238 form129 form41 form39 form890 form1108 form1167 form1406 form1658 form1752 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 2 * h2 + 2 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 3 * h9 + 3 * h10 + 1 * h11 + 3 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 2 * h16 + 1 * h17 + 1 * h18 + 1 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1326 would falsify these necessary sign disjuncts. -/
theorem conflict1326 (x : Fin 35 → ℝ)
    (h0 : form1740 x < 0)
    (h1 : form1064 x < 0)
    (h2 : form1020 x < 0)
    (h3 : form944 x < 0)
    (h4 : form820 x < 0)
    (h5 : 0 < form731 x)
    (h6 : 0 < form729 x)
    (h7 : 0 < form719 x)
    (h8 : 0 < form717 x)
    (h9 : 0 < form522 x)
    (h10 : 0 < form463 x)
    (h11 : 0 < form375 x)
    (h12 : 0 < form129 x)
    (h13 : form112 x < 0)
    (h14 : form60 x < 0)
    (h15 : 0 < form19 x)
    (h16 : form1060 x ≤ 0)
    (h17 : 0 ≤ form1092 x)
    (h18 : form1100 x ≤ 0)
    (h19 : 0 ≤ form1752 x)
    : False := by
  unfold form1740 form1064 form1020 form944 form820 form731 form729 form719 form717 form522 form463 form375 form129 form112 form60 form19 form1060 form1092 form1100 form1752 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 2 * h6 + 1 * h7 + 3 * h8 + 2 * h9 + 2 * h10 + 1 * h11 + 2 * h12 + 1 * h13 + 2 * h14 + 1 * h15 + 2 * h16 + 2 * h17 + 2 * h18 + 1 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1327 would falsify these necessary sign disjuncts. -/
theorem conflict1327 (x : Fin 35 → ℝ)
    (h0 : form1740 x < 0)
    (h1 : form1060 x < 0)
    (h2 : form1020 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form463 x)
    (h10 : form401 x < 0)
    (h11 : 0 < form238 x)
    (h12 : 0 < form129 x)
    (h13 : form112 x < 0)
    (h14 : form60 x < 0)
    (h15 : 0 < form41 x)
    (h16 : 0 < form39 x)
    (h17 : 0 ≤ form1044 x)
    (h18 : form1100 x ≤ 0)
    (h19 : 0 ≤ form1542 x)
    : False := by
  unfold form1740 form1060 form1020 form731 form729 form719 form717 form522 form515 form463 form401 form238 form129 form112 form60 form41 form39 form1044 form1100 form1542 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 3 * h0 + 2 * h1 + 4 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 2 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 2 * h13 + 5 * h14 + 3 * h15 + 3 * h16 + 2 * h17 + 1 * h18 + 1 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1328 would falsify these necessary sign disjuncts. -/
theorem conflict1328 (x : Fin 35 → ℝ)
    (h0 : form1740 x < 0)
    (h1 : 0 < form1044 x)
    (h2 : form1020 x < 0)
    (h3 : 0 < form1013 x)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form719 x)
    (h7 : 0 < form717 x)
    (h8 : 0 < form689 x)
    (h9 : 0 < form522 x)
    (h10 : form401 x < 0)
    (h11 : 0 < form375 x)
    (h12 : form112 x < 0)
    (h13 : 0 < form41 x)
    (h14 : form1060 x ≤ 0)
    (h15 : form1100 x ≤ 0)
    (h16 : form1212 x ≤ 0)
    (h17 : 0 ≤ form1234 x)
    (h18 : 0 ≤ form1313 x)
    (h19 : form1359 x ≤ 0)
    : False := by
  unfold form1740 form1044 form1020 form1013 form731 form729 form719 form717 form689 form522 form401 form375 form112 form41 form1060 form1100 form1212 form1234 form1313 form1359 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 8 * h2 + 10 * h3 + 1 * h4 + 1 * h5 + 5 * h6 + 1 * h7 + 3 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 4 * h13 + 1 * h14 + 1 * h15 + 3 * h16 + 4 * h17 + 1 * h18 + 1 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1329 would falsify these necessary sign disjuncts. -/
theorem conflict1329 (x : Fin 35 → ℝ)
    (h0 : form1740 x < 0)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : form939 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form719 x)
    (h7 : 0 < form717 x)
    (h8 : 0 < form689 x)
    (h9 : 0 < form687 x)
    (h10 : 0 < form522 x)
    (h11 : 0 < form515 x)
    (h12 : form401 x < 0)
    (h13 : 0 < form238 x)
    (h14 : form112 x < 0)
    (h15 : 0 < form41 x)
    (h16 : 0 ≤ form1092 x)
    (h17 : form1212 x ≤ 0)
    (h18 : 0 ≤ form1234 x)
    (h19 : 0 ≤ form1327 x)
    : False := by
  unfold form1740 form1020 form1013 form939 form731 form729 form719 form717 form689 form687 form522 form515 form401 form238 form112 form41 form1092 form1212 form1234 form1327 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 6 * h1 + 8 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 3 * h6 + 1 * h7 + 5 * h8 + 3 * h9 + 2 * h10 + 3 * h11 + 1 * h12 + 3 * h13 + 1 * h14 + 4 * h15 + 1 * h16 + 2 * h17 + 2 * h18 + 1 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1330 would falsify these necessary sign disjuncts. -/
theorem conflict1330 (x : Fin 35 → ℝ)
    (h0 : form1740 x < 0)
    (h1 : form1020 x < 0)
    (h2 : form939 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form689 x)
    (h7 : 0 < form463 x)
    (h8 : 0 < form238 x)
    (h9 : 0 < form129 x)
    (h10 : form112 x < 0)
    (h11 : 0 < form41 x)
    (h12 : 0 < form39 x)
    (h13 : 0 ≤ form1092 x)
    (h14 : form1100 x ≤ 0)
    (h15 : form1191 x ≤ 0)
    (h16 : 0 ≤ form1210 x)
    (h17 : form1630 x ≤ 0)
    (h18 : 0 ≤ form1644 x)
    (h19 : 0 ≤ form1752 x)
    : False := by
  unfold form1740 form1020 form939 form731 form729 form717 form689 form463 form238 form129 form112 form41 form39 form1092 form1100 form1191 form1210 form1630 form1644 form1752 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 4 * h1 + 6 * h2 + 3 * h3 + 3 * h4 + 3 * h5 + 2 * h6 + 3 * h7 + 3 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 4 * h12 + 3 * h13 + 3 * h14 + 6 * h15 + 2 * h16 + 2 * h17 + 1 * h18 + 3 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1331 would falsify these necessary sign disjuncts. -/
theorem conflict1331 (x : Fin 35 → ℝ)
    (h0 : form1700 x < 0)
    (h1 : form1212 x < 0)
    (h2 : form1020 x < 0)
    (h3 : 0 < form1013 x)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form687 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form515 x)
    (h10 : 0 < form375 x)
    (h11 : 0 < form238 x)
    (h12 : form60 x < 0)
    (h13 : form1226 x ≤ 0)
    (h14 : form1257 x ≤ 0)
    (h15 : 0 ≤ form1263 x)
    (h16 : 0 ≤ form1313 x)
    (h17 : 0 ≤ form1368 x)
    (h18 : form1375 x ≤ 0)
    (h19 : form1384 x ≤ 0)
    : False := by
  unfold form1700 form1212 form1020 form1013 form731 form729 form717 form687 form522 form515 form375 form238 form60 form1226 form1257 form1263 form1313 form1368 form1375 form1384 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 6 * h2 + 18 * h3 + 10 * h4 + 10 * h5 + 10 * h6 + 9 * h7 + 16 * h8 + 2 * h9 + 1 * h10 + 2 * h11 + 13 * h12 + 5 * h13 + 5 * h14 + 1 * h15 + 6 * h16 + 3 * h17 + 1 * h18 + 3 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1332 would falsify these necessary sign disjuncts. -/
theorem conflict1332 (x : Fin 35 → ℝ)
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
    (h11 : 0 < form519 x)
    (h12 : 0 < form515 x)
    (h13 : 0 < form504 x)
    (h14 : 0 < form463 x)
    (h15 : form401 x < 0)
    (h16 : form60 x < 0)
    (h17 : 0 < form41 x)
    (h18 : form1060 x ≤ 0)
    (h19 : 0 ≤ form1327 x)
    : False := by
  unfold form1700 form1065 form1061 form1028 form1020 form1013 form892 form731 form729 form717 form522 form519 form515 form504 form463 form401 form60 form41 form1060 form1327 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 4 * h4 + 4 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 5 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 2 * h17 + 1 * h18 + 1 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1333 would falsify these necessary sign disjuncts. -/
theorem conflict1333 (x : Fin 35 → ℝ)
    (h0 : form1700 x < 0)
    (h1 : form1060 x < 0)
    (h2 : 0 < form1029 x)
    (h3 : form1020 x < 0)
    (h4 : 0 < form1013 x)
    (h5 : form939 x < 0)
    (h6 : form892 x < 0)
    (h7 : 0 < form731 x)
    (h8 : 0 < form729 x)
    (h9 : 0 < form717 x)
    (h10 : 0 < form522 x)
    (h11 : 0 < form515 x)
    (h12 : 0 < form463 x)
    (h13 : form401 x < 0)
    (h14 : 0 < form129 x)
    (h15 : form60 x < 0)
    (h16 : 0 < form41 x)
    (h17 : form1028 x ≤ 0)
    (h18 : 0 ≤ form1065 x)
    (h19 : 0 ≤ form1327 x)
    : False := by
  unfold form1700 form1060 form1029 form1020 form1013 form939 form892 form731 form729 form717 form522 form515 form463 form401 form129 form60 form41 form1028 form1065 form1327 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 7 * h1 + 3 * h2 + 12 * h3 + 12 * h4 + 4 * h5 + 3 * h6 + 3 * h7 + 3 * h8 + 3 * h9 + 15 * h10 + 1 * h11 + 4 * h12 + 2 * h13 + 1 * h14 + 3 * h15 + 6 * h16 + 1 * h17 + 5 * h18 + 2 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1334 would falsify these necessary sign disjuncts. -/
theorem conflict1334 (x : Fin 35 → ℝ)
    (h0 : 0 < form1644 x)
    (h1 : form944 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form620 x)
    (h7 : 0 < form615 x)
    (h8 : 0 < form524 x)
    (h9 : 0 < form515 x)
    (h10 : 0 < form463 x)
    (h11 : 0 < form375 x)
    (h12 : 0 < form238 x)
    (h13 : form112 x < 0)
    (h14 : 0 < form41 x)
    (h15 : form890 x ≤ 0)
    (h16 : 0 ≤ form907 x)
    (h17 : 0 ≤ form1060 x)
    (h18 : form1167 x ≤ 0)
    (h19 : 0 ≤ form1764 x)
    : False := by
  unfold form1644 form944 form731 form729 form719 form717 form620 form615 form524 form515 form463 form375 form238 form112 form41 form890 form907 form1060 form1167 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 2 * h10 + 6 * h11 + 6 * h12 + 5 * h13 + 7 * h14 + 2 * h15 + 1 * h16 + 3 * h17 + 5 * h18 + 7 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1335 would falsify these necessary sign disjuncts. -/
theorem conflict1335 (x : Fin 35 → ℝ)
    (h0 : 0 < form1532 x)
    (h1 : form1024 x < 0)
    (h2 : form1020 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form689 x)
    (h8 : 0 < form515 x)
    (h9 : form401 x < 0)
    (h10 : form112 x < 0)
    (h11 : form62 x < 0)
    (h12 : 0 < form41 x)
    (h13 : 0 < form39 x)
    (h14 : form1060 x ≤ 0)
    (h15 : 0 ≤ form1092 x)
    (h16 : form1100 x ≤ 0)
    (h17 : 0 ≤ form1210 x)
    (h18 : form1212 x ≤ 0)
    (h19 : 0 ≤ form1234 x)
    : False := by
  unfold form1532 form1024 form1020 form731 form729 form719 form717 form689 form515 form401 form112 form62 form41 form39 form1060 form1092 form1100 form1210 form1212 form1234 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 6 * h1 + 4 * h2 + 1 * h3 + 1 * h4 + 5 * h5 + 1 * h6 + 5 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 3 * h11 + 6 * h12 + 3 * h13 + 2 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 3 * h18 + 3 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1336 would falsify these necessary sign disjuncts. -/
theorem conflict1336 (x : Fin 35 → ℝ)
    (h0 : form1497 x < 0)
    (h1 : 0 < form1101 x)
    (h2 : form1020 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form463 x)
    (h10 : 0 < form129 x)
    (h11 : form60 x < 0)
    (h12 : 0 < form41 x)
    (h13 : 0 < form39 x)
    (h14 : form890 x ≤ 0)
    (h15 : form1060 x ≤ 0)
    (h16 : form1084 x ≤ 0)
    (h17 : form1100 x ≤ 0)
    (h18 : 0 ≤ form1327 x)
    (h19 : 0 ≤ form1764 x)
    : False := by
  unfold form1497 form1101 form1020 form731 form729 form719 form717 form522 form515 form463 form129 form60 form41 form39 form890 form1060 form1084 form1100 form1327 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 10 * h1 + 8 * h2 + 5 * h3 + 5 * h4 + 5 * h5 + 5 * h6 + 13 * h7 + 3 * h8 + 12 * h9 + 3 * h10 + 6 * h11 + 15 * h12 + 5 * h13 + 10 * h14 + 6 * h15 + 6 * h16 + 3 * h17 + 1 * h18 + 6 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1337 would falsify these necessary sign disjuncts. -/
theorem conflict1337 (x : Fin 35 → ℝ)
    (h0 : form1497 x < 0)
    (h1 : 0 < form1101 x)
    (h2 : form1020 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form463 x)
    (h10 : 0 < form129 x)
    (h11 : form60 x < 0)
    (h12 : 0 < form41 x)
    (h13 : 0 < form39 x)
    (h14 : form890 x ≤ 0)
    (h15 : form1060 x ≤ 0)
    (h16 : form1084 x ≤ 0)
    (h17 : form1100 x ≤ 0)
    (h18 : 0 ≤ form1351 x)
    (h19 : 0 ≤ form1764 x)
    : False := by
  unfold form1497 form1101 form1020 form731 form729 form719 form717 form522 form515 form463 form129 form60 form41 form39 form890 form1060 form1084 form1100 form1351 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 6 * h1 + 6 * h2 + 3 * h3 + 3 * h4 + 3 * h5 + 3 * h6 + 8 * h7 + 2 * h8 + 7 * h9 + 1 * h10 + 4 * h11 + 10 * h12 + 4 * h13 + 6 * h14 + 4 * h15 + 4 * h16 + 1 * h17 + 1 * h18 + 4 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1338 would falsify these necessary sign disjuncts. -/
theorem conflict1338 (x : Fin 35 → ℝ)
    (h0 : form1497 x < 0)
    (h1 : form1020 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form620 x)
    (h7 : 0 < form615 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form515 x)
    (h10 : 0 < form375 x)
    (h11 : 0 < form238 x)
    (h12 : form112 x < 0)
    (h13 : form60 x < 0)
    (h14 : 0 < form41 x)
    (h15 : 0 < form39 x)
    (h16 : form890 x ≤ 0)
    (h17 : form1060 x ≤ 0)
    (h18 : 0 ≤ form1631 x)
    (h19 : 0 ≤ form1764 x)
    : False := by
  unfold form1497 form1020 form731 form729 form719 form717 form620 form615 form522 form515 form375 form238 form112 form60 form41 form39 form890 form1060 form1631 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 2 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 1 * h18 + 1 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1339 would falsify these necessary sign disjuncts. -/
theorem conflict1339 (x : Fin 35 → ℝ)
    (h0 : 0 < form1457 x)
    (h1 : form1061 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form620 x)
    (h6 : 0 < form615 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form504 x)
    (h10 : 0 < form463 x)
    (h11 : 0 < form375 x)
    (h12 : 0 < form238 x)
    (h13 : 0 < form129 x)
    (h14 : 0 < form41 x)
    (h15 : form890 x ≤ 0)
    (h16 : form1060 x ≤ 0)
    (h17 : form1644 x ≤ 0)
    (h18 : 0 ≤ form1752 x)
    (h19 : 0 ≤ form1764 x)
    : False := by
  unfold form1457 form1061 form731 form729 form717 form620 form615 form522 form515 form504 form463 form375 form238 form129 form41 form890 form1060 form1644 form1752 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 2 * h6 + 4 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 2 * h14 + 3 * h15 + 1 * h16 + 2 * h17 + 1 * h18 + 1 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1340 would falsify these necessary sign disjuncts. -/
theorem conflict1340 (x : Fin 35 → ℝ)
    (h0 : 0 < form1457 x)
    (h1 : form1024 x < 0)
    (h2 : form1020 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form689 x)
    (h8 : 0 < form515 x)
    (h9 : form401 x < 0)
    (h10 : form112 x < 0)
    (h11 : form62 x < 0)
    (h12 : 0 < form41 x)
    (h13 : 0 < form39 x)
    (h14 : form1060 x ≤ 0)
    (h15 : 0 ≤ form1092 x)
    (h16 : form1100 x ≤ 0)
    (h17 : 0 ≤ form1210 x)
    (h18 : form1212 x ≤ 0)
    (h19 : 0 ≤ form1234 x)
    : False := by
  unfold form1457 form1024 form1020 form731 form729 form719 form717 form689 form515 form401 form112 form62 form41 form39 form1060 form1092 form1100 form1210 form1212 form1234 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 6 * h2 + 1 * h3 + 2 * h4 + 4 * h5 + 2 * h6 + 4 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 2 * h11 + 5 * h12 + 4 * h13 + 2 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 3 * h18 + 3 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1341 would falsify these necessary sign disjuncts. -/
theorem conflict1341 (x : Fin 35 → ℝ)
    (h0 : 0 < form1441 x)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : form807 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form719 x)
    (h7 : 0 < form717 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form519 x)
    (h10 : 0 < form515 x)
    (h11 : 0 < form238 x)
    (h12 : form60 x < 0)
    (h13 : 0 < form41 x)
    (h14 : form1060 x ≤ 0)
    (h15 : form1100 x ≤ 0)
    (h16 : form1159 x ≤ 0)
    (h17 : 0 ≤ form1194 x)
    (h18 : 0 ≤ form1313 x)
    (h19 : form1740 x ≤ 0)
    : False := by
  unfold form1441 form1020 form1013 form807 form731 form729 form719 form717 form522 form519 form515 form238 form60 form41 form1060 form1100 form1159 form1194 form1313 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 4 * h1 + 8 * h2 + 2 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 6 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 3 * h12 + 2 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 1 * h18 + 2 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1342 would falsify these necessary sign disjuncts. -/
theorem conflict1342 (x : Fin 35 → ℝ)
    (h0 : 0 < form1417 x)
    (h1 : 0 < form1416 x)
    (h2 : form1344 x < 0)
    (h3 : form1061 x < 0)
    (h4 : form1020 x < 0)
    (h5 : 0 < form1013 x)
    (h6 : form892 x < 0)
    (h7 : 0 < form731 x)
    (h8 : 0 < form729 x)
    (h9 : 0 < form719 x)
    (h10 : 0 < form689 x)
    (h11 : 0 < form515 x)
    (h12 : 0 < form504 x)
    (h13 : 0 < form238 x)
    (h14 : 0 < form41 x)
    (h15 : 0 ≤ form1060 x)
    (h16 : form1292 x ≤ 0)
    (h17 : 0 ≤ form1313 x)
    (h18 : form1384 x ≤ 0)
    (h19 : form1740 x ≤ 0)
    : False := by
  unfold form1417 form1416 form1344 form1061 form1020 form1013 form892 form731 form729 form719 form689 form515 form504 form238 form41 form1060 form1292 form1313 form1384 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 4 * h2 + 2 * h3 + 6 * h4 + 8 * h5 + 2 * h6 + 2 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 2 * h11 + 2 * h12 + 2 * h13 + 3 * h14 + 3 * h15 + 1 * h16 + 2 * h17 + 2 * h18 + 3 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1343 would falsify these necessary sign disjuncts. -/
theorem conflict1343 (x : Fin 35 → ℝ)
    (h0 : 0 < form1417 x)
    (h1 : form1061 x < 0)
    (h2 : form1020 x < 0)
    (h3 : 0 < form1013 x)
    (h4 : form892 x < 0)
    (h5 : 0 < form731 x)
    (h6 : 0 < form719 x)
    (h7 : 0 < form689 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form519 x)
    (h10 : 0 < form515 x)
    (h11 : 0 < form504 x)
    (h12 : form401 x < 0)
    (h13 : 0 < form238 x)
    (h14 : 0 < form41 x)
    (h15 : 0 ≤ form1060 x)
    (h16 : form1292 x ≤ 0)
    (h17 : 0 ≤ form1313 x)
    (h18 : 0 ≤ form1384 x)
    (h19 : form1740 x ≤ 0)
    : False := by
  unfold form1417 form1061 form1020 form1013 form892 form731 form719 form689 form522 form519 form515 form504 form401 form238 form41 form1060 form1292 form1313 form1384 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 4 * h2 + 6 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 2 * h12 + 1 * h13 + 2 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 2 * h18 + 2 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1344 would falsify these necessary sign disjuncts. -/
theorem conflict1344 (x : Fin 35 → ℝ)
    (h0 : 0 < form1417 x)
    (h1 : form1044 x < 0)
    (h2 : 0 < form1029 x)
    (h3 : form1020 x < 0)
    (h4 : 0 < form1013 x)
    (h5 : form939 x < 0)
    (h6 : form892 x < 0)
    (h7 : 0 < form731 x)
    (h8 : 0 < form729 x)
    (h9 : 0 < form719 x)
    (h10 : 0 < form717 x)
    (h11 : 0 < form689 x)
    (h12 : 0 < form687 x)
    (h13 : 0 < form522 x)
    (h14 : 0 < form129 x)
    (h15 : form112 x < 0)
    (h16 : form60 x < 0)
    (h17 : 0 < form41 x)
    (h18 : 0 ≤ form1218 x)
    (h19 : form1220 x ≤ 0)
    : False := by
  unfold form1417 form1044 form1029 form1020 form1013 form939 form892 form731 form729 form719 form717 form689 form687 form522 form129 form112 form60 form41 form1218 form1220 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 4 * h3 + 2 * h4 + 2 * h5 + 1 * h6 + 3 * h7 + 2 * h8 + 2 * h9 + 2 * h10 + 2 * h11 + 3 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 2 * h17 + 2 * h18 + 1 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1345 would falsify these necessary sign disjuncts. -/
theorem conflict1345 (x : Fin 35 → ℝ)
    (h0 : 0 < form1359 x)
    (h1 : 0 < form1159 x)
    (h2 : 0 < form1069 x)
    (h3 : 0 < form1065 x)
    (h4 : form1020 x < 0)
    (h5 : form892 x < 0)
    (h6 : 0 < form731 x)
    (h7 : 0 < form729 x)
    (h8 : 0 < form717 x)
    (h9 : 0 < form515 x)
    (h10 : form401 x < 0)
    (h11 : form112 x < 0)
    (h12 : form60 x < 0)
    (h13 : 0 < form41 x)
    (h14 : form1060 x ≤ 0)
    (h15 : form1068 x ≤ 0)
    (h16 : 0 ≤ form1194 x)
    (h17 : 0 ≤ form1308 x)
    (h18 : form1375 x ≤ 0)
    (h19 : form1380 x ≤ 0)
    : False := by
  unfold form1359 form1159 form1069 form1065 form1020 form892 form731 form729 form717 form515 form401 form112 form60 form41 form1060 form1068 form1194 form1308 form1375 form1380 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 4 * h4 + 1 * h5 + 2 * h6 + 2 * h7 + 2 * h8 + 2 * h9 + 3 * h10 + 1 * h11 + 2 * h12 + 3 * h13 + 1 * h14 + 1 * h15 + 3 * h16 + 2 * h17 + 1 * h18 + 3 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1346 would falsify these necessary sign disjuncts. -/
theorem conflict1346 (x : Fin 35 → ℝ)
    (h0 : form1345 x < 0)
    (h1 : form1060 x < 0)
    (h2 : form1020 x < 0)
    (h3 : 0 < form1013 x)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form719 x)
    (h7 : 0 < form717 x)
    (h8 : 0 < form687 x)
    (h9 : 0 < form522 x)
    (h10 : 0 < form515 x)
    (h11 : 0 < form463 x)
    (h12 : 0 < form238 x)
    (h13 : form60 x < 0)
    (h14 : 0 ≤ form1044 x)
    (h15 : form1100 x ≤ 0)
    (h16 : form1212 x ≤ 0)
    (h17 : form1226 x ≤ 0)
    (h18 : 0 ≤ form1313 x)
    (h19 : form1740 x ≤ 0)
    : False := by
  unfold form1345 form1060 form1020 form1013 form731 form729 form719 form717 form687 form522 form515 form463 form238 form60 form1044 form1100 form1212 form1226 form1313 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 6 * h2 + 12 * h3 + 5 * h4 + 4 * h5 + 2 * h6 + 4 * h7 + 2 * h8 + 9 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 7 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 3 * h17 + 4 * h18 + 3 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1347 would falsify these necessary sign disjuncts. -/
theorem conflict1347 (x : Fin 35 → ℝ)
    (h0 : form1344 x < 0)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form689 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form515 x)
    (h10 : 0 < form238 x)
    (h11 : form60 x < 0)
    (h12 : 0 < form41 x)
    (h13 : 0 ≤ form1052 x)
    (h14 : form1060 x ≤ 0)
    (h15 : form1100 x ≤ 0)
    (h16 : form1212 x ≤ 0)
    (h17 : 0 ≤ form1313 x)
    (h18 : 0 ≤ form1384 x)
    (h19 : form1740 x ≤ 0)
    : False := by
  unfold form1344 form1020 form1013 form731 form729 form719 form717 form689 form522 form515 form238 form60 form41 form1052 form1060 form1100 form1212 form1313 form1384 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 6 * h1 + 8 * h2 + 1 * h3 + 1 * h4 + 3 * h5 + 1 * h6 + 2 * h7 + 3 * h8 + 4 * h9 + 3 * h10 + 2 * h11 + 3 * h12 + 1 * h13 + 2 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 1 * h18 + 4 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1348 would falsify these necessary sign disjuncts. -/
theorem conflict1348 (x : Fin 35 → ℝ)
    (h0 : form1344 x < 0)
    (h1 : 0 < form866 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form689 x)
    (h7 : 0 < form524 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form515 x)
    (h10 : 0 < form375 x)
    (h11 : 0 < form238 x)
    (h12 : form112 x < 0)
    (h13 : 0 < form41 x)
    (h14 : form1068 x ≤ 0)
    (h15 : 0 ≤ form1116 x)
    (h16 : form1154 x ≤ 0)
    (h17 : form1167 x ≤ 0)
    (h18 : 0 ≤ form1313 x)
    (h19 : 0 ≤ form1764 x)
    : False := by
  unfold form1344 form866 form731 form729 form719 form717 form689 form524 form522 form515 form375 form238 form112 form41 form1068 form1116 form1154 form1167 form1313 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 2 * h6 + 2 * h7 + 1 * h8 + 2 * h9 + 2 * h10 + 3 * h11 + 4 * h12 + 2 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 2 * h17 + 1 * h18 + 3 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1349 would falsify these necessary sign disjuncts. -/
theorem conflict1349 (x : Fin 35 → ℝ)
    (h0 : form1344 x < 0)
    (h1 : 0 < form866 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form689 x)
    (h7 : 0 < form524 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form375 x)
    (h10 : 0 < form238 x)
    (h11 : form112 x < 0)
    (h12 : 0 < form41 x)
    (h13 : form1068 x ≤ 0)
    (h14 : 0 ≤ form1116 x)
    (h15 : form1167 x ≤ 0)
    (h16 : 0 ≤ form1313 x)
    (h17 : form1384 x ≤ 0)
    (h18 : 0 ≤ form1606 x)
    (h19 : 0 ≤ form1764 x)
    : False := by
  unfold form1344 form866 form731 form729 form719 form717 form689 form524 form515 form375 form238 form112 form41 form1068 form1116 form1167 form1313 form1384 form1606 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 3 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 3 * h4 + 1 * h5 + 3 * h6 + 2 * h7 + 3 * h8 + 1 * h9 + 3 * h10 + 5 * h11 + 2 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 1 * h18 + 3 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1350 would falsify these necessary sign disjuncts. -/
theorem conflict1350 (x : Fin 35 → ℝ)
    (h0 : form1344 x < 0)
    (h1 : 0 < form866 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form689 x)
    (h7 : 0 < form524 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form375 x)
    (h10 : 0 < form238 x)
    (h11 : form112 x < 0)
    (h12 : 0 < form41 x)
    (h13 : form1068 x ≤ 0)
    (h14 : 0 ≤ form1116 x)
    (h15 : form1167 x ≤ 0)
    (h16 : 0 ≤ form1313 x)
    (h17 : form1384 x ≤ 0)
    (h18 : 0 ≤ form1757 x)
    (h19 : 0 ≤ form1764 x)
    : False := by
  unfold form1344 form866 form731 form729 form719 form717 form689 form524 form515 form375 form238 form112 form41 form1068 form1116 form1167 form1313 form1384 form1757 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 2 * h10 + 4 * h11 + 2 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 1 * h18 + 2 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1351 would falsify these necessary sign disjuncts. -/
theorem conflict1351 (x : Fin 35 → ℝ)
    (h0 : 0 < form1288 x)
    (h1 : 0 < form1212 x)
    (h2 : 0 < form1069 x)
    (h3 : 0 < form1066 x)
    (h4 : form1061 x < 0)
    (h5 : form1020 x < 0)
    (h6 : 0 < form1013 x)
    (h7 : form892 x < 0)
    (h8 : 0 < form729 x)
    (h9 : form401 x < 0)
    (h10 : 0 < form375 x)
    (h11 : 0 < form217 x)
    (h12 : 0 < form130 x)
    (h13 : 0 < form121 x)
    (h14 : form112 x < 0)
    (h15 : form60 x < 0)
    (h16 : 0 < form41 x)
    (h17 : form1068 x ≤ 0)
    (h18 : form1116 x ≤ 0)
    (h19 : form1380 x ≤ 0)
    : False := by
  unfold form1288 form1212 form1069 form1066 form1061 form1020 form1013 form892 form729 form401 form375 form217 form130 form121 form112 form60 form41 form1068 form1116 form1380 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 2 * h3 + 1 * h4 + 4 * h5 + 2 * h6 + 2 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 1 * h13 + 3 * h14 + 3 * h15 + 2 * h16 + 2 * h17 + 1 * h18 + 2 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1352 would falsify these necessary sign disjuncts. -/
theorem conflict1352 (x : Fin 35 → ℝ)
    (h0 : 0 < form1288 x)
    (h1 : form939 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form689 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form519 x)
    (h9 : 0 < form515 x)
    (h10 : 0 < form463 x)
    (h11 : form401 x < 0)
    (h12 : 0 < form375 x)
    (h13 : form112 x < 0)
    (h14 : form62 x < 0)
    (h15 : 0 < form41 x)
    (h16 : form1060 x ≤ 0)
    (h17 : form1068 x ≤ 0)
    (h18 : form1212 x ≤ 0)
    (h19 : 0 ≤ form1289 x)
    : False := by
  unfold form1288 form939 form731 form729 form719 form689 form524 form522 form519 form515 form463 form401 form375 form112 form62 form41 form1060 form1068 form1212 form1289 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 4 * h1 + 1 * h2 + 1 * h3 + 4 * h4 + 4 * h5 + 12 * h6 + 15 * h7 + 6 * h8 + 4 * h9 + 10 * h10 + 4 * h11 + 2 * h12 + 2 * h13 + 6 * h14 + 4 * h15 + 4 * h16 + 2 * h17 + 4 * h18 + 1 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1353 would falsify these necessary sign disjuncts. -/
theorem conflict1353 (x : Fin 35 → ℝ)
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
    (h11 : 0 < form515 x)
    (h12 : 0 < form463 x)
    (h13 : 0 < form238 x)
    (h14 : form60 x < 0)
    (h15 : form1028 x ≤ 0)
    (h16 : 0 ≤ form1084 x)
    (h17 : form1226 x ≤ 0)
    (h18 : 0 ≤ form1313 x)
    (h19 : 0 ≤ form1765 x)
    : False := by
  unfold form1212 form1020 form1013 form807 form731 form729 form719 form717 form689 form687 form522 form515 form463 form238 form60 form1028 form1084 form1226 form1313 form1765 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 3 * h0 + 2 * h1 + 12 * h2 + 2 * h3 + 3 * h4 + 3 * h5 + 1 * h6 + 3 * h7 + 1 * h8 + 3 * h9 + 10 * h10 + 1 * h11 + 2 * h12 + 2 * h13 + 4 * h14 + 1 * h15 + 1 * h16 + 2 * h17 + 3 * h18 + 2 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1354 would falsify these necessary sign disjuncts. -/
theorem conflict1354 (x : Fin 35 → ℝ)
    (h0 : 0 < form1193 x)
    (h1 : form1020 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form689 x)
    (h7 : 0 < form515 x)
    (h8 : form401 x < 0)
    (h9 : form112 x < 0)
    (h10 : form62 x < 0)
    (h11 : 0 < form41 x)
    (h12 : 0 < form39 x)
    (h13 : form1044 x ≤ 0)
    (h14 : form1060 x ≤ 0)
    (h15 : 0 ≤ form1092 x)
    (h16 : form1100 x ≤ 0)
    (h17 : 0 ≤ form1210 x)
    (h18 : form1212 x ≤ 0)
    (h19 : 0 ≤ form1234 x)
    : False := by
  unfold form1193 form1020 form731 form729 form719 form717 form689 form515 form401 form112 form62 form41 form39 form1044 form1060 form1092 form1100 form1210 form1212 form1234 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 6 * h1 + 1 * h2 + 2 * h3 + 3 * h4 + 2 * h5 + 3 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 4 * h11 + 4 * h12 + 1 * h13 + 2 * h14 + 2 * h15 + 1 * h16 + 1 * h17 + 2 * h18 + 2 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1355 would falsify these necessary sign disjuncts. -/
theorem conflict1355 (x : Fin 35 → ℝ)
    (h0 : form1191 x < 0)
    (h1 : form1024 x < 0)
    (h2 : form1020 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form689 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form463 x)
    (h10 : form401 x < 0)
    (h11 : 0 < form238 x)
    (h12 : form112 x < 0)
    (h13 : form62 x < 0)
    (h14 : 0 < form41 x)
    (h15 : 0 < form39 x)
    (h16 : 0 ≤ form1092 x)
    (h17 : form1100 x ≤ 0)
    (h18 : form1188 x ≤ 0)
    (h19 : 0 ≤ form1210 x)
    : False := by
  unfold form1191 form1024 form1020 form731 form729 form719 form717 form689 form515 form463 form401 form238 form112 form62 form41 form39 form1092 form1100 form1188 form1210 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 2 * h13 + 3 * h14 + 2 * h15 + 1 * h16 + 1 * h17 + 1 * h18 + 1 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1356 would falsify these necessary sign disjuncts. -/
theorem conflict1356 (x : Fin 35 → ℝ)
    (h0 : form1109 x < 0)
    (h1 : form1020 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form689 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form504 x)
    (h9 : 0 < form463 x)
    (h10 : 0 < form375 x)
    (h11 : 0 < form238 x)
    (h12 : 0 < form129 x)
    (h13 : form112 x < 0)
    (h14 : 0 < form41 x)
    (h15 : 0 < form39 x)
    (h16 : form890 x ≤ 0)
    (h17 : 0 ≤ form1116 x)
    (h18 : form1167 x ≤ 0)
    (h19 : 0 ≤ form1764 x)
    : False := by
  unfold form1109 form1020 form731 form729 form719 form717 form689 form515 form504 form463 form375 form238 form129 form112 form41 form39 form890 form1116 form1167 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 2 * h6 + 2 * h7 + 1 * h8 + 2 * h9 + 2 * h10 + 3 * h11 + 2 * h12 + 4 * h13 + 4 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 2 * h18 + 3 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1357 would falsify these necessary sign disjuncts. -/
theorem conflict1357 (x : Fin 35 → ℝ)
    (h0 : form1109 x < 0)
    (h1 : form1020 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form504 x)
    (h8 : 0 < form463 x)
    (h9 : 0 < form375 x)
    (h10 : 0 < form238 x)
    (h11 : 0 < form129 x)
    (h12 : form112 x < 0)
    (h13 : 0 < form41 x)
    (h14 : 0 < form39 x)
    (h15 : form890 x ≤ 0)
    (h16 : form1065 x ≤ 0)
    (h17 : 0 ≤ form1108 x)
    (h18 : form1167 x ≤ 0)
    (h19 : 0 ≤ form1764 x)
    : False := by
  unfold form1109 form1020 form731 form729 form719 form717 form515 form504 form463 form375 form238 form129 form112 form41 form39 form890 form1065 form1108 form1167 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 3 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 1 * h18 + 2 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1358 would falsify these necessary sign disjuncts. -/
theorem conflict1358 (x : Fin 35 → ℝ)
    (h0 : 0 < form1101 x)
    (h1 : form1060 x < 0)
    (h2 : form1020 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form463 x)
    (h10 : 0 < form129 x)
    (h11 : form112 x < 0)
    (h12 : 0 < form41 x)
    (h13 : 0 < form39 x)
    (h14 : form890 x ≤ 0)
    (h15 : form1044 x ≤ 0)
    (h16 : form1065 x ≤ 0)
    (h17 : form1100 x ≤ 0)
    (h18 : 0 ≤ form1384 x)
    (h19 : 0 ≤ form1764 x)
    : False := by
  unfold form1101 form1060 form1020 form731 form729 form719 form717 form522 form515 form463 form129 form112 form41 form39 form890 form1044 form1065 form1100 form1384 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 3 * h12 + 1 * h13 + 2 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 1 * h18 + 2 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1359 would falsify these necessary sign disjuncts. -/
theorem conflict1359 (x : Fin 35 → ℝ)
    (h0 : form1100 x < 0)
    (h1 : 0 < form1065 x)
    (h2 : form1020 x < 0)
    (h3 : 0 < form1013 x)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form719 x)
    (h7 : 0 < form717 x)
    (h8 : 0 < form689 x)
    (h9 : 0 < form522 x)
    (h10 : 0 < form519 x)
    (h11 : 0 < form515 x)
    (h12 : 0 < form463 x)
    (h13 : form401 x < 0)
    (h14 : 0 < form41 x)
    (h15 : 0 ≤ form1052 x)
    (h16 : form1060 x ≤ 0)
    (h17 : form1212 x ≤ 0)
    (h18 : form1292 x ≤ 0)
    (h19 : 0 ≤ form1313 x)
    : False := by
  unfold form1100 form1065 form1020 form1013 form731 form729 form719 form717 form689 form522 form519 form515 form463 form401 form41 form1052 form1060 form1212 form1292 form1313 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 4 * h2 + 6 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 6 * h9 + 1 * h10 + 2 * h11 + 3 * h12 + 1 * h13 + 2 * h14 + 1 * h15 + 2 * h16 + 1 * h17 + 2 * h18 + 1 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1360 would falsify these necessary sign disjuncts. -/
theorem conflict1360 (x : Fin 35 → ℝ)
    (h0 : form1100 x < 0)
    (h1 : form1065 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form524 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form463 x)
    (h10 : form401 x < 0)
    (h11 : 0 < form375 x)
    (h12 : form62 x < 0)
    (h13 : 0 < form41 x)
    (h14 : 0 ≤ form1044 x)
    (h15 : 0 ≤ form1066 x)
    (h16 : form1167 x ≤ 0)
    (h17 : form1212 x ≤ 0)
    (h18 : form1292 x ≤ 0)
    (h19 : 0 ≤ form1313 x)
    : False := by
  unfold form1100 form1065 form1013 form731 form729 form719 form717 form524 form522 form463 form401 form375 form62 form41 form1044 form1066 form1167 form1212 form1292 form1313 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 3 * h7 + 3 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 1 * h18 + 1 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1361 would falsify these necessary sign disjuncts. -/
theorem conflict1361 (x : Fin 35 → ℝ)
    (h0 : form1084 x < 0)
    (h1 : 0 < form1066 x)
    (h2 : form1060 x < 0)
    (h3 : form1020 x < 0)
    (h4 : 0 < form1013 x)
    (h5 : 0 < form913 x)
    (h6 : 0 < form734 x)
    (h7 : 0 < form731 x)
    (h8 : 0 < form729 x)
    (h9 : 0 < form719 x)
    (h10 : 0 < form717 x)
    (h11 : 0 < form522 x)
    (h12 : 0 < form515 x)
    (h13 : form112 x < 0)
    (h14 : form60 x < 0)
    (h15 : 0 < form41 x)
    (h16 : form1028 x ≤ 0)
    (h17 : form1065 x ≤ 0)
    (h18 : 0 ≤ form1124 x)
    (h19 : 0 ≤ form1218 x)
    : False := by
  unfold form1084 form1066 form1060 form1020 form1013 form913 form734 form731 form729 form719 form717 form522 form515 form112 form60 form41 form1028 form1065 form1124 form1218 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 4 * h3 + 6 * h4 + 1 * h5 + 1 * h6 + 3 * h7 + 2 * h8 + 3 * h9 + 2 * h10 + 3 * h11 + 1 * h12 + 2 * h13 + 2 * h14 + 3 * h15 + 1 * h16 + 1 * h17 + 2 * h18 + 1 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1362 would falsify these necessary sign disjuncts. -/
theorem conflict1362 (x : Fin 35 → ℝ)
    (h0 : form1077 x < 0)
    (h1 : 0 < form1065 x)
    (h2 : form1020 x < 0)
    (h3 : 0 < form1013 x)
    (h4 : form892 x < 0)
    (h5 : 0 < form731 x)
    (h6 : 0 < form729 x)
    (h7 : 0 < form719 x)
    (h8 : 0 < form717 x)
    (h9 : 0 < form522 x)
    (h10 : 0 < form515 x)
    (h11 : 0 < form504 x)
    (h12 : 0 < form463 x)
    (h13 : 0 < form129 x)
    (h14 : form112 x < 0)
    (h15 : form60 x < 0)
    (h16 : 0 < form41 x)
    (h17 : form1060 x ≤ 0)
    (h18 : form1076 x ≤ 0)
    (h19 : 0 ≤ form1124 x)
    : False := by
  unfold form1077 form1065 form1020 form1013 form892 form731 form729 form719 form717 form522 form515 form504 form463 form129 form112 form60 form41 form1060 form1076 form1124 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 4 * h2 + 4 * h3 + 1 * h4 + 3 * h5 + 3 * h6 + 2 * h7 + 3 * h8 + 4 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 3 * h13 + 2 * h14 + 3 * h15 + 4 * h16 + 3 * h17 + 1 * h18 + 2 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1363 would falsify these necessary sign disjuncts. -/
theorem conflict1363 (x : Fin 35 → ℝ)
    (h0 : 0 < form1069 x)
    (h1 : 0 < form1066 x)
    (h2 : form1020 x < 0)
    (h3 : 0 < form1013 x)
    (h4 : form892 x < 0)
    (h5 : 0 < form731 x)
    (h6 : 0 < form729 x)
    (h7 : 0 < form719 x)
    (h8 : 0 < form717 x)
    (h9 : 0 < form689 x)
    (h10 : 0 < form522 x)
    (h11 : form401 x < 0)
    (h12 : form112 x < 0)
    (h13 : form62 x < 0)
    (h14 : 0 < form41 x)
    (h15 : form1060 x ≤ 0)
    (h16 : form1108 x ≤ 0)
    (h17 : form1212 x ≤ 0)
    (h18 : 0 ≤ form1234 x)
    (h19 : 0 ≤ form1313 x)
    : False := by
  unfold form1069 form1066 form1020 form1013 form892 form731 form729 form719 form717 form689 form522 form401 form112 form62 form41 form1060 form1108 form1212 form1234 form1313 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 10 * h2 + 12 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 3 * h7 + 1 * h8 + 2 * h9 + 3 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 4 * h14 + 1 * h15 + 1 * h16 + 2 * h17 + 3 * h18 + 1 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1364 would falsify these necessary sign disjuncts. -/
theorem conflict1364 (x : Fin 35 → ℝ)
    (h0 : 0 < form1069 x)
    (h1 : 0 < form1065 x)
    (h2 : form1020 x < 0)
    (h3 : form892 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form515 x)
    (h8 : form60 x < 0)
    (h9 : 0 < form20 x)
    (h10 : 0 < form19 x)
    (h11 : 0 < form6 x)
    (h12 : form1060 x ≤ 0)
    (h13 : form1068 x ≤ 0)
    (h14 : 0 ≤ form1116 x)
    (h15 : 0 ≤ form1194 x)
    (h16 : 0 ≤ form1308 x)
    (h17 : 0 ≤ form1380 x)
    (h18 : 0 ≤ form1550 x)
    (h19 : form1574 x ≤ 0)
    : False := by
  unfold form1069 form1065 form1020 form892 form731 form729 form717 form515 form60 form20 form19 form6 form1060 form1068 form1116 form1194 form1308 form1380 form1550 form1574 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 3 * h1 + 5 * h2 + 1 * h3 + 3 * h4 + 3 * h5 + 3 * h6 + 3 * h7 + 2 * h8 + 4 * h9 + 1 * h10 + 2 * h11 + 3 * h12 + 3 * h13 + 2 * h14 + 3 * h15 + 1 * h16 + 1 * h17 + 7 * h18 + 7 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1365 would falsify these necessary sign disjuncts. -/
theorem conflict1365 (x : Fin 35 → ℝ)
    (h0 : 0 < form1066 x)
    (h1 : form1061 x < 0)
    (h2 : form1024 x < 0)
    (h3 : form944 x < 0)
    (h4 : form866 x < 0)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form519 x)
    (h9 : 0 < form515 x)
    (h10 : 0 < form504 x)
    (h11 : form62 x < 0)
    (h12 : 0 < form41 x)
    (h13 : 0 < form39 x)
    (h14 : form890 x ≤ 0)
    (h15 : form1065 x ≤ 0)
    (h16 : 0 ≤ form1234 x)
    (h17 : 0 ≤ form1313 x)
    (h18 : 0 ≤ form1497 x)
    (h19 : form1644 x ≤ 0)
    : False := by
  unfold form1066 form1061 form1024 form944 form866 form719 form717 form522 form519 form515 form504 form62 form41 form39 form890 form1065 form1234 form1313 form1497 form1644 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 4 * h2 + 1 * h3 + 4 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 3 * h12 + 3 * h13 + 1 * h14 + 2 * h15 + 1 * h16 + 1 * h17 + 1 * h18 + 3 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1366 would falsify these necessary sign disjuncts. -/
theorem conflict1366 (x : Fin 35 → ℝ)
    (h0 : 0 < form1066 x)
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
    (h11 : 0 < form129 x)
    (h12 : form60 x < 0)
    (h13 : 0 < form41 x)
    (h14 : form1028 x ≤ 0)
    (h15 : 0 ≤ form1065 x)
    (h16 : form1167 x ≤ 0)
    (h17 : 0 ≤ form1194 x)
    (h18 : form1380 x ≤ 0)
    (h19 : 0 ≤ form1550 x)
    : False := by
  unfold form1066 form1060 form1029 form1020 form1013 form892 form731 form729 form717 form522 form515 form129 form60 form41 form1028 form1065 form1167 form1194 form1380 form1550 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 4 * h3 + 4 * h4 + 1 * h5 + 3 * h6 + 3 * h7 + 3 * h8 + 4 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 3 * h13 + 1 * h14 + 2 * h15 + 1 * h16 + 2 * h17 + 2 * h18 + 1 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1367 would falsify these necessary sign disjuncts. -/
theorem conflict1367 (x : Fin 35 → ℝ)
    (h0 : 0 < form1066 x)
    (h1 : 0 < form1029 x)
    (h2 : form1020 x < 0)
    (h3 : 0 < form1013 x)
    (h4 : form892 x < 0)
    (h5 : 0 < form731 x)
    (h6 : 0 < form729 x)
    (h7 : 0 < form719 x)
    (h8 : 0 < form717 x)
    (h9 : 0 < form687 x)
    (h10 : 0 < form522 x)
    (h11 : 0 < form515 x)
    (h12 : form60 x < 0)
    (h13 : 0 < form41 x)
    (h14 : form1028 x ≤ 0)
    (h15 : form1060 x ≤ 0)
    (h16 : 0 ≤ form1194 x)
    (h17 : form1281 x ≤ 0)
    (h18 : form1292 x ≤ 0)
    (h19 : 0 ≤ form1313 x)
    : False := by
  unfold form1066 form1029 form1020 form1013 form892 form731 form729 form719 form717 form687 form522 form515 form60 form41 form1028 form1060 form1194 form1281 form1292 form1313 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 4 * h2 + 6 * h3 + 1 * h4 + 4 * h5 + 4 * h6 + 1 * h7 + 4 * h8 + 3 * h9 + 5 * h10 + 1 * h11 + 3 * h12 + 2 * h13 + 1 * h14 + 1 * h15 + 2 * h16 + 1 * h17 + 2 * h18 + 1 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1368 would falsify these necessary sign disjuncts. -/
theorem conflict1368 (x : Fin 35 → ℝ)
    (h0 : 0 < form1066 x)
    (h1 : 0 < form1029 x)
    (h2 : form1020 x < 0)
    (h3 : 0 < form1013 x)
    (h4 : form892 x < 0)
    (h5 : 0 < form731 x)
    (h6 : 0 < form729 x)
    (h7 : 0 < form719 x)
    (h8 : 0 < form717 x)
    (h9 : 0 < form687 x)
    (h10 : 0 < form522 x)
    (h11 : 0 < form515 x)
    (h12 : form60 x < 0)
    (h13 : 0 < form41 x)
    (h14 : form1028 x ≤ 0)
    (h15 : form1060 x ≤ 0)
    (h16 : 0 ≤ form1194 x)
    (h17 : form1292 x ≤ 0)
    (h18 : 0 ≤ form1313 x)
    (h19 : form1368 x ≤ 0)
    : False := by
  unfold form1066 form1029 form1020 form1013 form892 form731 form729 form719 form717 form687 form522 form515 form60 form41 form1028 form1060 form1194 form1292 form1313 form1368 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 4 * h2 + 6 * h3 + 1 * h4 + 3 * h5 + 3 * h6 + 1 * h7 + 3 * h8 + 2 * h9 + 5 * h10 + 1 * h11 + 2 * h12 + 2 * h13 + 1 * h14 + 1 * h15 + 2 * h16 + 2 * h17 + 1 * h18 + 1 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1369 would falsify these necessary sign disjuncts. -/
theorem conflict1369 (x : Fin 35 → ℝ)
    (h0 : 0 < form1065 x)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : form807 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form719 x)
    (h7 : 0 < form717 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form463 x)
    (h10 : 0 < form375 x)
    (h11 : form62 x < 0)
    (h12 : form60 x < 0)
    (h13 : form1060 x ≤ 0)
    (h14 : form1068 x ≤ 0)
    (h15 : 0 ≤ form1124 x)
    (h16 : form1167 x ≤ 0)
    (h17 : form1212 x ≤ 0)
    (h18 : form1226 x ≤ 0)
    (h19 : 0 ≤ form1313 x)
    : False := by
  unfold form1065 form1020 form1013 form807 form731 form729 form719 form717 form522 form463 form375 form62 form60 form1060 form1068 form1124 form1167 form1212 form1226 form1313 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 6 * h1 + 20 * h2 + 2 * h3 + 6 * h4 + 6 * h5 + 1 * h6 + 6 * h7 + 20 * h8 + 2 * h9 + 1 * h10 + 2 * h11 + 11 * h12 + 5 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 5 * h18 + 6 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1370 would falsify these necessary sign disjuncts. -/
theorem conflict1370 (x : Fin 35 → ℝ)
    (h0 : 0 < form1065 x)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : form807 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form719 x)
    (h7 : 0 < form717 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form463 x)
    (h10 : 0 < form375 x)
    (h11 : form62 x < 0)
    (h12 : form60 x < 0)
    (h13 : form1060 x ≤ 0)
    (h14 : form1068 x ≤ 0)
    (h15 : 0 ≤ form1124 x)
    (h16 : form1212 x ≤ 0)
    (h17 : form1226 x ≤ 0)
    (h18 : 0 ≤ form1313 x)
    (h19 : form1406 x ≤ 0)
    : False := by
  unfold form1065 form1020 form1013 form807 form731 form729 form719 form717 form522 form463 form375 form62 form60 form1060 form1068 form1124 form1212 form1226 form1313 form1406 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 6 * h1 + 20 * h2 + 2 * h3 + 6 * h4 + 6 * h5 + 1 * h6 + 6 * h7 + 20 * h8 + 2 * h9 + 1 * h10 + 2 * h11 + 11 * h12 + 6 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 5 * h17 + 6 * h18 + 1 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1371 would falsify these necessary sign disjuncts. -/
theorem conflict1371 (x : Fin 35 → ℝ)
    (h0 : 0 < form1065 x)
    (h1 : 0 < form1013 x)
    (h2 : form939 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form463 x)
    (h9 : form401 x < 0)
    (h10 : 0 < form375 x)
    (h11 : form62 x < 0)
    (h12 : form60 x < 0)
    (h13 : 0 < form41 x)
    (h14 : form1060 x ≤ 0)
    (h15 : form1100 x ≤ 0)
    (h16 : form1183 x ≤ 0)
    (h17 : form1212 x ≤ 0)
    (h18 : 0 ≤ form1313 x)
    (h19 : 0 ≤ form1584 x)
    : False := by
  unfold form1065 form1013 form939 form731 form729 form717 form524 form522 form463 form401 form375 form62 form60 form41 form1060 form1100 form1183 form1212 form1313 form1584 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 3 * h0 + 6 * h1 + 2 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 4 * h6 + 10 * h7 + 2 * h8 + 4 * h9 + 1 * h10 + 3 * h11 + 4 * h12 + 2 * h13 + 3 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 2 * h18 + 2 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1372 would falsify these necessary sign disjuncts. -/
theorem conflict1372 (x : Fin 35 → ℝ)
    (h0 : 0 < form1065 x)
    (h1 : form939 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form689 x)
    (h7 : 0 < form524 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form519 x)
    (h10 : 0 < form515 x)
    (h11 : 0 < form463 x)
    (h12 : form401 x < 0)
    (h13 : 0 < form375 x)
    (h14 : 0 < form41 x)
    (h15 : form1060 x ≤ 0)
    (h16 : form1068 x ≤ 0)
    (h17 : form1212 x ≤ 0)
    (h18 : 0 ≤ form1376 x)
    (h19 : form1380 x ≤ 0)
    : False := by
  unfold form1065 form939 form731 form729 form719 form717 form689 form524 form522 form519 form515 form463 form401 form375 form41 form1060 form1068 form1212 form1376 form1380 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 2 * h6 + 7 * h7 + 13 * h8 + 6 * h9 + 5 * h10 + 9 * h11 + 2 * h12 + 1 * h13 + 2 * h14 + 3 * h15 + 1 * h16 + 3 * h17 + 1 * h18 + 3 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1373 would falsify these necessary sign disjuncts. -/
theorem conflict1373 (x : Fin 35 → ℝ)
    (h0 : form1061 x < 0)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : form892 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form719 x)
    (h7 : 0 < form717 x)
    (h8 : 0 < form689 x)
    (h9 : 0 < form522 x)
    (h10 : 0 < form519 x)
    (h11 : 0 < form515 x)
    (h12 : 0 < form504 x)
    (h13 : form401 x < 0)
    (h14 : 0 < form41 x)
    (h15 : form1292 x ≤ 0)
    (h16 : 0 ≤ form1313 x)
    (h17 : 0 ≤ form1384 x)
    (h18 : 0 ≤ form1560 x)
    (h19 : form1740 x ≤ 0)
    : False := by
  unfold form1061 form1020 form1013 form892 form731 form729 form719 form717 form689 form522 form519 form515 form504 form401 form41 form1292 form1313 form1384 form1560 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 4 * h1 + 6 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 3 * h6 + 1 * h7 + 1 * h8 + 3 * h9 + 3 * h10 + 3 * h11 + 1 * h12 + 2 * h13 + 2 * h14 + 2 * h15 + 1 * h16 + 4 * h17 + 1 * h18 + 2 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1374 would falsify these necessary sign disjuncts. -/
theorem conflict1374 (x : Fin 35 → ℝ)
    (h0 : form1061 x < 0)
    (h1 : form944 x < 0)
    (h2 : form866 x < 0)
    (h3 : 0 < form717 x)
    (h4 : 0 < form515 x)
    (h5 : 0 < form504 x)
    (h6 : 0 < form463 x)
    (h7 : 0 < form375 x)
    (h8 : 0 < form238 x)
    (h9 : 0 < form129 x)
    (h10 : form112 x < 0)
    (h11 : 0 < form41 x)
    (h12 : 0 < form39 x)
    (h13 : form890 x ≤ 0)
    (h14 : 0 ≤ form1060 x)
    (h15 : 0 ≤ form1092 x)
    (h16 : form1116 x ≤ 0)
    (h17 : form1167 x ≤ 0)
    (h18 : 0 ≤ form1497 x)
    (h19 : 0 ≤ form1764 x)
    : False := by
  unfold form1061 form944 form866 form717 form515 form504 form463 form375 form238 form129 form112 form41 form39 form890 form1060 form1092 form1116 form1167 form1497 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 1 * h18 + 2 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1375 would falsify these necessary sign disjuncts. -/
theorem conflict1375 (x : Fin 35 → ℝ)
    (h0 : form1061 x < 0)
    (h1 : form866 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form620 x)
    (h7 : 0 < form615 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form504 x)
    (h10 : 0 < form463 x)
    (h11 : 0 < form375 x)
    (h12 : 0 < form129 x)
    (h13 : 0 < form41 x)
    (h14 : form890 x ≤ 0)
    (h15 : 0 ≤ form1060 x)
    (h16 : 0 ≤ form1524 x)
    (h17 : form1644 x ≤ 0)
    (h18 : 0 ≤ form1752 x)
    (h19 : 0 ≤ form1764 x)
    : False := by
  unfold form1061 form866 form731 form729 form719 form717 form620 form615 form522 form504 form463 form375 form129 form41 form890 form1060 form1524 form1644 form1752 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 3 * h0 + 2 * h1 + 2 * h2 + 2 * h3 + 1 * h4 + 2 * h5 + 2 * h6 + 2 * h7 + 3 * h8 + 3 * h9 + 1 * h10 + 2 * h11 + 2 * h12 + 3 * h13 + 5 * h14 + 1 * h15 + 1 * h16 + 3 * h17 + 2 * h18 + 2 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1376 would falsify these necessary sign disjuncts. -/
theorem conflict1376 (x : Fin 35 → ℝ)
    (h0 : form1061 x < 0)
    (h1 : form866 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form620 x)
    (h6 : 0 < form615 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form504 x)
    (h10 : 0 < form463 x)
    (h11 : 0 < form375 x)
    (h12 : 0 < form238 x)
    (h13 : 0 < form129 x)
    (h14 : 0 < form41 x)
    (h15 : 0 < form39 x)
    (h16 : form890 x ≤ 0)
    (h17 : 0 ≤ form1560 x)
    (h18 : form1644 x ≤ 0)
    (h19 : 0 ≤ form1764 x)
    : False := by
  unfold form1061 form866 form731 form729 form717 form620 form615 form522 form515 form504 form463 form375 form238 form129 form41 form39 form890 form1560 form1644 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 2 * h14 + 1 * h15 + 2 * h16 + 1 * h17 + 2 * h18 + 1 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1377 would falsify these necessary sign disjuncts. -/
theorem conflict1377 (x : Fin 35 → ℝ)
    (h0 : form1060 x < 0)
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
    (h12 : form62 x < 0)
    (h13 : form60 x < 0)
    (h14 : 0 < form41 x)
    (h15 : form1028 x ≤ 0)
    (h16 : form1065 x ≤ 0)
    (h17 : 0 ≤ form1124 x)
    (h18 : 0 ≤ form1313 x)
    (h19 : form1644 x ≤ 0)
    : False := by
  unfold form1060 form1020 form1013 form731 form729 form719 form717 form522 form515 form463 form401 form112 form62 form60 form41 form1028 form1065 form1124 form1313 form1644 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 4 * h1 + 8 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 4 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 3 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 1 * h18 + 1 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1378 would falsify these necessary sign disjuncts. -/
theorem conflict1378 (x : Fin 35 → ℝ)
    (h0 : form1046 x < 0)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : form939 x < 0)
    (h4 : form892 x < 0)
    (h5 : 0 < form731 x)
    (h6 : 0 < form729 x)
    (h7 : 0 < form719 x)
    (h8 : 0 < form717 x)
    (h9 : 0 < form522 x)
    (h10 : form112 x < 0)
    (h11 : 0 < form41 x)
    (h12 : 0 ≤ form1092 x)
    (h13 : form1100 x ≤ 0)
    (h14 : 0 ≤ form1210 x)
    (h15 : 0 ≤ form1234 x)
    (h16 : form1271 x ≤ 0)
    (h17 : 0 ≤ form1550 x)
    (h18 : form1630 x ≤ 0)
    (h19 : 0 ≤ form1752 x)
    : False := by
  unfold form1046 form1020 form1013 form939 form892 form731 form729 form719 form717 form522 form112 form41 form1092 form1100 form1210 form1234 form1271 form1550 form1630 form1752 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 6 * h2 + 2 * h3 + 1 * h4 + 2 * h5 + 2 * h6 + 1 * h7 + 2 * h8 + 3 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 1 * h13 + 2 * h14 + 1 * h15 + 3 * h16 + 2 * h17 + 1 * h18 + 1 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1379 would falsify these necessary sign disjuncts. -/
theorem conflict1379 (x : Fin 35 → ℝ)
    (h0 : 0 < form1044 x)
    (h1 : form1024 x < 0)
    (h2 : form1020 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form689 x)
    (h8 : 0 < form515 x)
    (h9 : form401 x < 0)
    (h10 : form112 x < 0)
    (h11 : 0 < form41 x)
    (h12 : 0 < form39 x)
    (h13 : form1060 x ≤ 0)
    (h14 : form1100 x ≤ 0)
    (h15 : 0 ≤ form1194 x)
    (h16 : form1212 x ≤ 0)
    (h17 : 0 ≤ form1234 x)
    (h18 : 0 ≤ form1313 x)
    (h19 : form1740 x ≤ 0)
    : False := by
  unfold form1044 form1024 form1020 form731 form729 form719 form717 form689 form515 form401 form112 form41 form39 form1060 form1100 form1194 form1212 form1234 form1313 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 6 * h1 + 6 * h2 + 2 * h3 + 2 * h4 + 5 * h5 + 2 * h6 + 3 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 6 * h11 + 4 * h12 + 2 * h13 + 1 * h14 + 1 * h15 + 4 * h16 + 4 * h17 + 1 * h18 + 2 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1380 would falsify these necessary sign disjuncts. -/
theorem conflict1380 (x : Fin 35 → ℝ)
    (h0 : 0 < form1044 x)
    (h1 : form1024 x < 0)
    (h2 : form1020 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form689 x)
    (h8 : 0 < form515 x)
    (h9 : form401 x < 0)
    (h10 : form112 x < 0)
    (h11 : 0 < form41 x)
    (h12 : 0 < form39 x)
    (h13 : form1060 x ≤ 0)
    (h14 : form1100 x ≤ 0)
    (h15 : form1212 x ≤ 0)
    (h16 : 0 ≤ form1234 x)
    (h17 : 0 ≤ form1313 x)
    (h18 : form1740 x ≤ 0)
    (h19 : 0 ≤ form1757 x)
    : False := by
  unfold form1044 form1024 form1020 form731 form729 form719 form717 form689 form515 form401 form112 form41 form39 form1060 form1100 form1212 form1234 form1313 form1740 form1757 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 4 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 4 * h5 + 1 * h6 + 3 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 3 * h11 + 2 * h12 + 1 * h13 + 1 * h14 + 3 * h15 + 3 * h16 + 1 * h17 + 1 * h18 + 1 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1381 would falsify these necessary sign disjuncts. -/
theorem conflict1381 (x : Fin 35 → ℝ)
    (h0 : 0 < form1044 x)
    (h1 : form1024 x < 0)
    (h2 : form1020 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form689 x)
    (h8 : 0 < form515 x)
    (h9 : form112 x < 0)
    (h10 : 0 < form41 x)
    (h11 : 0 < form39 x)
    (h12 : form1060 x ≤ 0)
    (h13 : form1092 x ≤ 0)
    (h14 : form1100 x ≤ 0)
    (h15 : form1212 x ≤ 0)
    (h16 : 0 ≤ form1234 x)
    (h17 : form1257 x ≤ 0)
    (h18 : 0 ≤ form1313 x)
    (h19 : form1740 x ≤ 0)
    : False := by
  unfold form1044 form1024 form1020 form731 form729 form719 form717 form689 form515 form112 form41 form39 form1060 form1092 form1100 form1212 form1234 form1257 form1313 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 8 * h1 + 6 * h2 + 2 * h3 + 2 * h4 + 7 * h5 + 2 * h6 + 4 * h7 + 1 * h8 + 1 * h9 + 7 * h10 + 4 * h11 + 2 * h12 + 1 * h13 + 1 * h14 + 5 * h15 + 5 * h16 + 1 * h17 + 1 * h18 + 3 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1382 would falsify these necessary sign disjuncts. -/
theorem conflict1382 (x : Fin 35 → ℝ)
    (h0 : 0 < form1031 x)
    (h1 : 0 < form1030 x)
    (h2 : 0 < form1013 x)
    (h3 : form939 x < 0)
    (h4 : form866 x < 0)
    (h5 : 0 < form680 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form421 x)
    (h8 : form401 x < 0)
    (h9 : form131 x < 0)
    (h10 : form112 x < 0)
    (h11 : 0 < form41 x)
    (h12 : form1028 x ≤ 0)
    (h13 : 0 ≤ form1084 x)
    (h14 : form1124 x ≤ 0)
    (h15 : form1271 x ≤ 0)
    (h16 : 0 ≤ form1313 x)
    (h17 : 0 ≤ form1418 x)
    (h18 : 0 ≤ form1584 x)
    (h19 : form1644 x ≤ 0)
    : False := by
  unfold form1031 form1030 form1013 form939 form866 form680 form522 form421 form401 form131 form112 form41 form1028 form1084 form1124 form1271 form1313 form1418 form1584 form1644 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 14 * h2 + 8 * h3 + 6 * h4 + 1 * h5 + 6 * h6 + 1 * h7 + 3 * h8 + 1 * h9 + 2 * h10 + 2 * h11 + 3 * h12 + 2 * h13 + 1 * h14 + 4 * h15 + 3 * h16 + 3 * h17 + 2 * h18 + 2 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1383 would falsify these necessary sign disjuncts. -/
theorem conflict1383 (x : Fin 35 → ℝ)
    (h0 : 0 < form1029 x)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form687 x)
    (h7 : 0 < form524 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form515 x)
    (h10 : 0 < form510 x)
    (h11 : 0 < form129 x)
    (h12 : form60 x < 0)
    (h13 : 0 < form41 x)
    (h14 : form1028 x ≤ 0)
    (h15 : form1065 x ≤ 0)
    (h16 : form1159 x ≤ 0)
    (h17 : 0 ≤ form1194 x)
    (h18 : form1212 x ≤ 0)
    (h19 : 0 ≤ form1631 x)
    : False := by
  unfold form1029 form1013 form731 form729 form719 form717 form687 form524 form522 form515 form510 form129 form60 form41 form1028 form1065 form1159 form1194 form1212 form1631 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 3 * h2 + 3 * h3 + 1 * h4 + 3 * h5 + 3 * h6 + 2 * h7 + 3 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 1 * h13 + 2 * h14 + 1 * h15 + 1 * h16 + 2 * h17 + 1 * h18 + 1 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1384 would falsify these necessary sign disjuncts. -/
theorem conflict1384 (x : Fin 35 → ℝ)
    (h0 : form1024 x < 0)
    (h1 : form1020 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form689 x)
    (h7 : 0 < form515 x)
    (h8 : form401 x < 0)
    (h9 : form112 x < 0)
    (h10 : form62 x < 0)
    (h11 : 0 < form41 x)
    (h12 : 0 < form39 x)
    (h13 : form1060 x ≤ 0)
    (h14 : 0 ≤ form1092 x)
    (h15 : form1100 x ≤ 0)
    (h16 : 0 ≤ form1210 x)
    (h17 : form1212 x ≤ 0)
    (h18 : 0 ≤ form1234 x)
    (h19 : 0 ≤ form1757 x)
    : False := by
  unfold form1024 form1020 form731 form729 form719 form717 form689 form515 form401 form112 form62 form41 form39 form1060 form1092 form1100 form1210 form1212 form1234 form1757 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 3 * h4 + 1 * h5 + 3 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 3 * h11 + 2 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 2 * h17 + 2 * h18 + 1 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1385 would falsify these necessary sign disjuncts. -/
theorem conflict1385 (x : Fin 35 → ℝ)
    (h0 : form1024 x < 0)
    (h1 : form1020 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form689 x)
    (h7 : 0 < form515 x)
    (h8 : form112 x < 0)
    (h9 : form62 x < 0)
    (h10 : 0 < form41 x)
    (h11 : 0 < form39 x)
    (h12 : form1044 x ≤ 0)
    (h13 : form1060 x ≤ 0)
    (h14 : 0 ≤ form1092 x)
    (h15 : form1100 x ≤ 0)
    (h16 : 0 ≤ form1210 x)
    (h17 : form1212 x ≤ 0)
    (h18 : 0 ≤ form1234 x)
    (h19 : form1257 x ≤ 0)
    : False := by
  unfold form1024 form1020 form731 form729 form719 form717 form689 form515 form112 form62 form41 form39 form1044 form1060 form1092 form1100 form1210 form1212 form1234 form1257 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 6 * h1 + 2 * h2 + 2 * h3 + 4 * h4 + 2 * h5 + 4 * h6 + 1 * h7 + 1 * h8 + 3 * h9 + 5 * h10 + 4 * h11 + 1 * h12 + 2 * h13 + 2 * h14 + 1 * h15 + 1 * h16 + 2 * h17 + 2 * h18 + 1 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1386 would falsify these necessary sign disjuncts. -/
theorem conflict1386 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : form939 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form689 x)
    (h8 : 0 < form687 x)
    (h9 : 0 < form522 x)
    (h10 : 0 < form515 x)
    (h11 : 0 < form463 x)
    (h12 : form401 x < 0)
    (h13 : 0 < form238 x)
    (h14 : form60 x < 0)
    (h15 : 0 < form41 x)
    (h16 : 0 ≤ form1084 x)
    (h17 : form1212 x ≤ 0)
    (h18 : 0 ≤ form1327 x)
    (h19 : form1740 x ≤ 0)
    : False := by
  unfold form1020 form1013 form939 form731 form729 form719 form717 form689 form687 form522 form515 form463 form401 form238 form60 form41 form1084 form1212 form1327 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 6 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 3 * h8 + 3 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 2 * h13 + 1 * h14 + 3 * h15 + 1 * h16 + 1 * h17 + 1 * h18 + 2 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1387 would falsify these necessary sign disjuncts. -/
theorem conflict1387 (x : Fin 35 → ℝ)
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
    (h10 : 0 < form463 x)
    (h11 : form401 x < 0)
    (h12 : 0 < form238 x)
    (h13 : form60 x < 0)
    (h14 : 0 < form41 x)
    (h15 : 0 ≤ form1044 x)
    (h16 : form1108 x ≤ 0)
    (h17 : form1212 x ≤ 0)
    (h18 : 0 ≤ form1313 x)
    (h19 : form1740 x ≤ 0)
    : False := by
  unfold form1020 form1013 form731 form729 form719 form717 form689 form687 form522 form515 form463 form401 form238 form60 form41 form1044 form1108 form1212 form1313 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 6 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 3 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 2 * h13 + 2 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 1 * h18 + 2 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1388 would falsify these necessary sign disjuncts. -/
theorem conflict1388 (x : Fin 35 → ℝ)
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
    (h10 : 0 < form463 x)
    (h11 : form401 x < 0)
    (h12 : 0 < form238 x)
    (h13 : form1044 x ≤ 0)
    (h14 : 0 ≤ form1092 x)
    (h15 : form1100 x ≤ 0)
    (h16 : form1212 x ≤ 0)
    (h17 : form1226 x ≤ 0)
    (h18 : 0 ≤ form1313 x)
    (h19 : 0 ≤ form1757 x)
    : False := by
  unfold form1020 form1013 form731 form729 form719 form717 form689 form687 form522 form515 form463 form401 form238 form1044 form1092 form1100 form1212 form1226 form1313 form1757 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 6 * h1 + 2 * h2 + 2 * h3 + 1 * h4 + 2 * h5 + 3 * h6 + 2 * h7 + 5 * h8 + 3 * h9 + 2 * h10 + 1 * h11 + 2 * h12 + 1 * h13 + 2 * h14 + 1 * h15 + 3 * h16 + 1 * h17 + 2 * h18 + 2 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1389 would falsify these necessary sign disjuncts. -/
theorem conflict1389 (x : Fin 35 → ℝ)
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
    (h12 : form112 x < 0)
    (h13 : form62 x < 0)
    (h14 : 0 < form41 x)
    (h15 : 0 ≤ form1092 x)
    (h16 : form1100 x ≤ 0)
    (h17 : form1188 x ≤ 0)
    (h18 : 0 ≤ form1210 x)
    (h19 : 0 ≤ form1234 x)
    : False := by
  unfold form1020 form1013 form731 form729 form719 form717 form689 form687 form522 form515 form401 form238 form112 form62 form41 form1092 form1100 form1188 form1210 form1234 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 6 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 3 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 2 * h13 + 3 * h14 + 1 * h15 + 1 * h16 + 2 * h17 + 1 * h18 + 1 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1390 would falsify these necessary sign disjuncts. -/
theorem conflict1390 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form689 x)
    (h7 : 0 < form687 x)
    (h8 : 0 < form522 x)
    (h9 : form401 x < 0)
    (h10 : 0 < form238 x)
    (h11 : form112 x < 0)
    (h12 : 0 < form41 x)
    (h13 : 0 ≤ form1044 x)
    (h14 : form1092 x ≤ 0)
    (h15 : form1100 x ≤ 0)
    (h16 : 0 ≤ form1210 x)
    (h17 : form1212 x ≤ 0)
    (h18 : 0 ≤ form1234 x)
    (h19 : 0 ≤ form1765 x)
    : False := by
  unfold form1020 form1013 form731 form729 form719 form717 form689 form687 form522 form401 form238 form112 form41 form1044 form1092 form1100 form1210 form1212 form1234 form1765 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 6 * h1 + 1 * h2 + 1 * h3 + 4 * h4 + 1 * h5 + 3 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 3 * h12 + 2 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 4 * h17 + 3 * h18 + 2 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1391 would falsify these necessary sign disjuncts. -/
theorem conflict1391 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form689 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form519 x)
    (h9 : 0 < form463 x)
    (h10 : form401 x < 0)
    (h11 : 0 < form375 x)
    (h12 : form62 x < 0)
    (h13 : form60 x < 0)
    (h14 : 0 < form41 x)
    (h15 : 0 ≤ form1044 x)
    (h16 : form1076 x ≤ 0)
    (h17 : form1167 x ≤ 0)
    (h18 : form1212 x ≤ 0)
    (h19 : 0 ≤ form1313 x)
    : False := by
  unfold form1020 form1013 form731 form729 form719 form717 form689 form522 form519 form463 form401 form375 form62 form60 form41 form1044 form1076 form1167 form1212 form1313 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 6 * h0 + 8 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 4 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 3 * h12 + 1 * h13 + 5 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 1 * h18 + 1 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1392 would falsify these necessary sign disjuncts. -/
theorem conflict1392 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form689 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form463 x)
    (h10 : form401 x < 0)
    (h11 : 0 < form238 x)
    (h12 : 0 < form41 x)
    (h13 : form1060 x ≤ 0)
    (h14 : 0 ≤ form1092 x)
    (h15 : form1100 x ≤ 0)
    (h16 : form1212 x ≤ 0)
    (h17 : form1292 x ≤ 0)
    (h18 : 0 ≤ form1313 x)
    (h19 : form1740 x ≤ 0)
    : False := by
  unfold form1020 form1013 form731 form729 form719 form717 form689 form522 form515 form463 form401 form238 form41 form1060 form1092 form1100 form1212 form1292 form1313 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 6 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 4 * h7 + 2 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 1 * h18 + 1 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1393 would falsify these necessary sign disjuncts. -/
theorem conflict1393 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form689 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form515 x)
    (h9 : form401 x < 0)
    (h10 : form112 x < 0)
    (h11 : form62 x < 0)
    (h12 : 0 < form41 x)
    (h13 : form1060 x ≤ 0)
    (h14 : 0 ≤ form1092 x)
    (h15 : form1100 x ≤ 0)
    (h16 : form1212 x ≤ 0)
    (h17 : 0 ≤ form1234 x)
    (h18 : form1292 x ≤ 0)
    (h19 : 0 ≤ form1313 x)
    : False := by
  unfold form1020 form1013 form731 form729 form719 form717 form689 form522 form515 form401 form112 form62 form41 form1060 form1092 form1100 form1212 form1234 form1292 form1313 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 6 * h1 + 1 * h2 + 1 * h3 + 3 * h4 + 1 * h5 + 3 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 2 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 2 * h17 + 1 * h18 + 1 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1394 would falsify these necessary sign disjuncts. -/
theorem conflict1394 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form689 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form515 x)
    (h9 : form112 x < 0)
    (h10 : 0 < form41 x)
    (h11 : 0 ≤ form1092 x)
    (h12 : form1100 x ≤ 0)
    (h13 : form1178 x ≤ 0)
    (h14 : 0 ≤ form1210 x)
    (h15 : form1212 x ≤ 0)
    (h16 : 0 ≤ form1234 x)
    (h17 : form1271 x ≤ 0)
    (h18 : 0 ≤ form1550 x)
    (h19 : 0 ≤ form1764 x)
    : False := by
  unfold form1020 form1013 form731 form729 form719 form717 form689 form522 form515 form112 form41 form1092 form1100 form1178 form1210 form1212 form1234 form1271 form1550 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 6 * h1 + 2 * h2 + 2 * h3 + 3 * h4 + 2 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 3 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 2 * h16 + 2 * h17 + 2 * h18 + 1 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1395 would falsify these necessary sign disjuncts. -/
theorem conflict1395 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form463 x)
    (h9 : form401 x < 0)
    (h10 : 0 < form238 x)
    (h11 : form60 x < 0)
    (h12 : 0 < form41 x)
    (h13 : form1060 x ≤ 0)
    (h14 : 0 ≤ form1092 x)
    (h15 : form1100 x ≤ 0)
    (h16 : form1212 x ≤ 0)
    (h17 : form1226 x ≤ 0)
    (h18 : 0 ≤ form1313 x)
    (h19 : form1740 x ≤ 0)
    : False := by
  unfold form1020 form1013 form731 form729 form719 form717 form522 form515 form463 form401 form238 form60 form41 form1060 form1092 form1100 form1212 form1226 form1313 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 6 * h0 + 10 * h1 + 2 * h2 + 2 * h3 + 1 * h4 + 2 * h5 + 7 * h6 + 2 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 3 * h11 + 2 * h12 + 2 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 2 * h18 + 2 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1396 would falsify these necessary sign disjuncts. -/
theorem conflict1396 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form689 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form463 x)
    (h9 : form401 x < 0)
    (h10 : 0 < form238 x)
    (h11 : 0 < form41 x)
    (h12 : 0 < form39 x)
    (h13 : form1060 x ≤ 0)
    (h14 : 0 ≤ form1092 x)
    (h15 : form1100 x ≤ 0)
    (h16 : form1212 x ≤ 0)
    (h17 : form1292 x ≤ 0)
    (h18 : 0 ≤ form1313 x)
    (h19 : form1740 x ≤ 0)
    : False := by
  unfold form1020 form731 form729 form719 form717 form689 form522 form515 form463 form401 form238 form41 form39 form1060 form1092 form1100 form1212 form1292 form1313 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 3 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 1 * h18 + 1 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1397 would falsify these necessary sign disjuncts. -/
theorem conflict1397 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form620 x)
    (h6 : 0 < form615 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form463 x)
    (h10 : 0 < form375 x)
    (h11 : 0 < form238 x)
    (h12 : form112 x < 0)
    (h13 : form60 x < 0)
    (h14 : 0 < form41 x)
    (h15 : 0 < form39 x)
    (h16 : form890 x ≤ 0)
    (h17 : 0 ≤ form907 x)
    (h18 : form1060 x ≤ 0)
    (h19 : 0 ≤ form1764 x)
    : False := by
  unfold form1020 form731 form729 form719 form717 form620 form615 form522 form515 form463 form375 form238 form112 form60 form41 form39 form890 form907 form1060 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 3 * h14 + 1 * h15 + 2 * h16 + 1 * h17 + 1 * h18 + 2 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1398 would falsify these necessary sign disjuncts. -/
theorem conflict1398 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form620 x)
    (h6 : 0 < form615 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form463 x)
    (h9 : 0 < form375 x)
    (h10 : 0 < form129 x)
    (h11 : form112 x < 0)
    (h12 : form60 x < 0)
    (h13 : 0 < form41 x)
    (h14 : 0 < form39 x)
    (h15 : form890 x ≤ 0)
    (h16 : form1060 x ≤ 0)
    (h17 : form1076 x ≤ 0)
    (h18 : 0 ≤ form1116 x)
    (h19 : 0 ≤ form1764 x)
    : False := by
  unfold form1020 form731 form729 form719 form717 form620 form615 form522 form463 form375 form129 form112 form60 form41 form39 form890 form1060 form1076 form1116 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 3 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 1 * h18 + 1 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1399 would falsify these necessary sign disjuncts. -/
theorem conflict1399 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form463 x)
    (h8 : form401 x < 0)
    (h9 : 0 < form238 x)
    (h10 : form60 x < 0)
    (h11 : 0 < form41 x)
    (h12 : 0 < form39 x)
    (h13 : form1060 x ≤ 0)
    (h14 : 0 ≤ form1092 x)
    (h15 : form1100 x ≤ 0)
    (h16 : form1212 x ≤ 0)
    (h17 : form1226 x ≤ 0)
    (h18 : 0 ≤ form1313 x)
    (h19 : form1740 x ≤ 0)
    : False := by
  unfold form1020 form731 form729 form719 form717 form522 form515 form463 form401 form238 form60 form41 form39 form1060 form1092 form1100 form1212 form1226 form1313 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 6 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 2 * h4 + 2 * h5 + 2 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 3 * h10 + 2 * h11 + 5 * h12 + 2 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 2 * h18 + 2 * h19
  exact (lt_irrefl _ impossible)

#print axioms conflict1399
end E827Upper.Hard34352390144
