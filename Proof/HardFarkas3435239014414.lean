module

public import Proof.HardForms34352390144
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace E827Upper.Hard34352390144
set_option maxHeartbeats 0
set_option maxRecDepth 20000

/-- Falsifying clause 1400 would falsify these necessary sign disjuncts. -/
theorem conflict1400 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : form939 x < 0)
    (h2 : 0 < form719 x)
    (h3 : 0 < form689 x)
    (h4 : 0 < form687 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form515 x)
    (h8 : form401 x < 0)
    (h9 : 0 < form375 x)
    (h10 : 0 < form238 x)
    (h11 : form112 x < 0)
    (h12 : form62 x < 0)
    (h13 : 0 < form41 x)
    (h14 : form1100 x ≤ 0)
    (h15 : form1212 x ≤ 0)
    (h16 : form1287 x ≤ 0)
    (h17 : 0 ≤ form1313 x)
    (h18 : 0 ≤ form1442 x)
    (h19 : 0 ≤ form1468 x)
    : False := by
  unfold form1013 form939 form719 form689 form687 form524 form522 form515 form401 form375 form238 form112 form62 form41 form1100 form1212 form1287 form1313 form1442 form1468 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 6 * h0 + 2 * h1 + 1 * h2 + 6 * h3 + 1 * h4 + 3 * h5 + 5 * h6 + 4 * h7 + 4 * h8 + 1 * h9 + 4 * h10 + 2 * h11 + 5 * h12 + 3 * h13 + 1 * h14 + 3 * h15 + 1 * h16 + 2 * h17 + 2 * h18 + 4 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1401 would falsify these necessary sign disjuncts. -/
theorem conflict1401 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : form939 x < 0)
    (h2 : 0 < form719 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form463 x)
    (h7 : form401 x < 0)
    (h8 : 0 < form238 x)
    (h9 : form60 x < 0)
    (h10 : 0 < form41 x)
    (h11 : form1028 x ≤ 0)
    (h12 : form1060 x ≤ 0)
    (h13 : form1084 x ≤ 0)
    (h14 : 0 ≤ form1124 x)
    (h15 : form1212 x ≤ 0)
    (h16 : form1226 x ≤ 0)
    (h17 : 0 ≤ form1313 x)
    (h18 : 0 ≤ form1418 x)
    (h19 : 0 ≤ form1584 x)
    : False := by
  unfold form1013 form939 form719 form524 form522 form515 form463 form401 form238 form60 form41 form1028 form1060 form1084 form1124 form1212 form1226 form1313 form1418 form1584 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 10 * h0 + 8 * h1 + 1 * h2 + 9 * h3 + 14 * h4 + 4 * h5 + 7 * h6 + 6 * h7 + 2 * h8 + 1 * h9 + 4 * h10 + 2 * h11 + 4 * h12 + 4 * h13 + 6 * h14 + 2 * h15 + 1 * h16 + 3 * h17 + 3 * h18 + 1 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1402 would falsify these necessary sign disjuncts. -/
theorem conflict1402 (x : Fin 35 → ℝ)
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
    (h14 : 0 < form41 x)
    (h15 : form1028 x ≤ 0)
    (h16 : form1084 x ≤ 0)
    (h17 : 0 ≤ form1124 x)
    (h18 : form1188 x ≤ 0)
    (h19 : 0 ≤ form1313 x)
    : False := by
  unfold form1013 form731 form729 form719 form717 form689 form687 form524 form522 form515 form463 form401 form238 form112 form41 form1028 form1084 form1124 form1188 form1313 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 3 * h8 + 3 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 2 * h17 + 2 * h18 + 1 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1403 would falsify these necessary sign disjuncts. -/
theorem conflict1403 (x : Fin 35 → ℝ)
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
    (h12 : form112 x < 0)
    (h13 : form62 x < 0)
    (h14 : 0 < form41 x)
    (h15 : form1028 x ≤ 0)
    (h16 : form1065 x ≤ 0)
    (h17 : 0 ≤ form1084 x)
    (h18 : 0 ≤ form1313 x)
    (h19 : form1644 x ≤ 0)
    : False := by
  unfold form1013 form731 form729 form719 form717 form689 form687 form524 form522 form515 form463 form401 form112 form62 form41 form1028 form1065 form1084 form1313 form1644 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 3 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 2 * h13 + 1 * h14 + 1 * h15 + 2 * h16 + 1 * h17 + 1 * h18 + 2 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1404 would falsify these necessary sign disjuncts. -/
theorem conflict1404 (x : Fin 35 → ℝ)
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
    (h14 : form60 x < 0)
    (h15 : 0 < form41 x)
    (h16 : 0 ≤ form1092 x)
    (h17 : form1100 x ≤ 0)
    (h18 : 0 ≤ form1210 x)
    (h19 : 0 ≤ form1766 x)
    : False := by
  unfold form1013 form731 form729 form719 form717 form689 form687 form522 form515 form463 form401 form375 form238 form112 form60 form41 form1092 form1100 form1210 form1766 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 2 * h7 + 2 * h8 + 1 * h9 + 3 * h10 + 2 * h11 + 3 * h12 + 3 * h13 + 2 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 1 * h18 + 2 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1405 would falsify these necessary sign disjuncts. -/
theorem conflict1405 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form687 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : form401 x < 0)
    (h9 : 0 < form375 x)
    (h10 : 0 < form238 x)
    (h11 : 0 < form41 x)
    (h12 : form1028 x ≤ 0)
    (h13 : 0 ≤ form1084 x)
    (h14 : form1212 x ≤ 0)
    (h15 : form1271 x ≤ 0)
    (h16 : 0 ≤ form1313 x)
    (h17 : form1497 x ≤ 0)
    (h18 : 0 ≤ form1584 x)
    (h19 : form1644 x ≤ 0)
    : False := by
  unfold form1013 form731 form729 form719 form717 form687 form524 form522 form401 form375 form238 form41 form1028 form1084 form1212 form1271 form1313 form1497 form1584 form1644 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 3 * h1 + 3 * h2 + 1 * h3 + 3 * h4 + 1 * h5 + 1 * h6 + 4 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 2 * h15 + 1 * h16 + 2 * h17 + 2 * h18 + 1 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1406 would falsify these necessary sign disjuncts. -/
theorem conflict1406 (x : Fin 35 → ℝ)
    (h0 : form939 x < 0)
    (h1 : 0 < form866 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form689 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form515 x)
    (h9 : form401 x < 0)
    (h10 : 0 < form238 x)
    (h11 : form112 x < 0)
    (h12 : 0 < form41 x)
    (h13 : form1060 x ≤ 0)
    (h14 : form1068 x ≤ 0)
    (h15 : 0 ≤ form1116 x)
    (h16 : 0 ≤ form1313 x)
    (h17 : 0 ≤ form1468 x)
    (h18 : 0 ≤ form1584 x)
    (h19 : form1644 x ≤ 0)
    : False := by
  unfold form939 form866 form731 form729 form717 form689 form524 form522 form515 form401 form238 form112 form41 form1060 form1068 form1116 form1313 form1468 form1584 form1644 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 2 * h8 + 3 * h9 + 1 * h10 + 3 * h11 + 1 * h12 + 2 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 2 * h17 + 1 * h18 + 1 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1407 would falsify these necessary sign disjuncts. -/
theorem conflict1407 (x : Fin 35 → ℝ)
    (h0 : form939 x < 0)
    (h1 : 0 < form866 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form689 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form515 x)
    (h9 : form401 x < 0)
    (h10 : 0 < form238 x)
    (h11 : form112 x < 0)
    (h12 : 0 < form41 x)
    (h13 : form1060 x ≤ 0)
    (h14 : form1068 x ≤ 0)
    (h15 : 0 ≤ form1124 x)
    (h16 : 0 ≤ form1313 x)
    (h17 : 0 ≤ form1468 x)
    (h18 : 0 ≤ form1584 x)
    (h19 : form1644 x ≤ 0)
    : False := by
  unfold form939 form866 form731 form729 form717 form689 form524 form522 form515 form401 form238 form112 form41 form1060 form1068 form1124 form1313 form1468 form1584 form1644 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 3 * h8 + 3 * h9 + 2 * h10 + 3 * h11 + 1 * h12 + 2 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 2 * h17 + 1 * h18 + 1 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1408 would falsify these necessary sign disjuncts. -/
theorem conflict1408 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form689 x)
    (h5 : 0 < form620 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form515 x)
    (h8 : form401 x < 0)
    (h9 : 0 < form375 x)
    (h10 : 0 < form238 x)
    (h11 : form112 x < 0)
    (h12 : form78 x < 0)
    (h13 : form62 x < 0)
    (h14 : 0 < form53 x)
    (h15 : 0 < form41 x)
    (h16 : 0 ≤ form1060 x)
    (h17 : form1068 x ≤ 0)
    (h18 : 0 ≤ form1376 x)
    (h19 : form1644 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form689 form620 form524 form515 form401 form375 form238 form112 form78 form62 form53 form41 form1060 form1068 form1376 form1644 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 4 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 2 * h8 + 1 * h9 + 2 * h10 + 3 * h11 + 2 * h12 + 3 * h13 + 1 * h14 + 2 * h15 + 1 * h16 + 1 * h17 + 1 * h18 + 1 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1409 would falsify these necessary sign disjuncts. -/
theorem conflict1409 (x : Fin 35 → ℝ)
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
    (h10 : form401 x < 0)
    (h11 : 0 < form375 x)
    (h12 : 0 < form238 x)
    (h13 : 0 < form175 x)
    (h14 : 0 < form129 x)
    (h15 : form62 x < 0)
    (h16 : form60 x < 0)
    (h17 : 0 < form41 x)
    (h18 : 0 < form39 x)
    (h19 : form1324 x ≤ 0)
    : False := by
  unfold form689 form687 form684 form680 form620 form524 form522 form519 form515 form463 form401 form375 form238 form175 form129 form62 form60 form41 form39 form1324 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 2 * h15 + 1 * h16 + 2 * h17 + 1 * h18 + 1 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1410 would falsify these necessary sign disjuncts. -/
theorem conflict1410 (x : Fin 35 → ℝ)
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
    (h10 : form401 x < 0)
    (h11 : 0 < form375 x)
    (h12 : 0 < form238 x)
    (h13 : 0 < form175 x)
    (h14 : 0 < form129 x)
    (h15 : form62 x < 0)
    (h16 : form60 x < 0)
    (h17 : 0 < form41 x)
    (h18 : 0 < form39 x)
    (h19 : form1348 x ≤ 0)
    : False := by
  unfold form689 form687 form684 form680 form620 form524 form522 form519 form515 form463 form401 form375 form238 form175 form129 form62 form60 form41 form39 form1348 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 2 * h15 + 1 * h16 + 2 * h17 + 1 * h18 + 1 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1411 would falsify these necessary sign disjuncts. -/
theorem conflict1411 (x : Fin 35 → ℝ)
    (h0 : form1765 x < 0)
    (h1 : 0 < form1185 x)
    (h2 : 0 < form1013 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form689 x)
    (h8 : 0 < form524 x)
    (h9 : 0 < form522 x)
    (h10 : 0 < form515 x)
    (h11 : 0 < form463 x)
    (h12 : form401 x < 0)
    (h13 : 0 < form375 x)
    (h14 : 0 < form238 x)
    (h15 : form112 x < 0)
    (h16 : form1060 x ≤ 0)
    (h17 : form1108 x ≤ 0)
    (h18 : form1497 x ≤ 0)
    (h19 : form1644 x ≤ 0)
    (h20 : 0 ≤ form1764 x)
    : False := by
  unfold form1765 form1185 form1013 form731 form729 form719 form717 form689 form524 form522 form515 form463 form401 form375 form238 form112 form1060 form1108 form1497 form1644 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 6 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 2 * h6 + 4 * h7 + 11 * h8 + 11 * h9 + 9 * h10 + 4 * h11 + 1 * h12 + 1 * h13 + 5 * h14 + 5 * h15 + 3 * h16 + 1 * h17 + 1 * h18 + 4 * h19 + 8 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1412 would falsify these necessary sign disjuncts. -/
theorem conflict1412 (x : Fin 35 → ℝ)
    (h0 : form1765 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form689 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form463 x)
    (h10 : form401 x < 0)
    (h11 : 0 < form375 x)
    (h12 : 0 < form238 x)
    (h13 : form112 x < 0)
    (h14 : form1060 x ≤ 0)
    (h15 : 0 ≤ form1068 x)
    (h16 : form1108 x ≤ 0)
    (h17 : 0 ≤ form1376 x)
    (h18 : form1497 x ≤ 0)
    (h19 : form1644 x ≤ 0)
    (h20 : 0 ≤ form1764 x)
    : False := by
  unfold form1765 form731 form729 form719 form717 form689 form524 form522 form515 form463 form401 form375 form238 form112 form1060 form1068 form1108 form1376 form1497 form1644 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 8 * h0 + 2 * h1 + 2 * h2 + 3 * h3 + 2 * h4 + 6 * h5 + 15 * h6 + 12 * h7 + 12 * h8 + 5 * h9 + 1 * h10 + 1 * h11 + 7 * h12 + 7 * h13 + 3 * h14 + 1 * h15 + 2 * h16 + 1 * h17 + 1 * h18 + 4 * h19 + 12 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1413 would falsify these necessary sign disjuncts. -/
theorem conflict1413 (x : Fin 35 → ℝ)
    (h0 : 0 < form1764 x)
    (h1 : form1449 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : form939 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form689 x)
    (h8 : 0 < form524 x)
    (h9 : 0 < form522 x)
    (h10 : 0 < form519 x)
    (h11 : 0 < form515 x)
    (h12 : form112 x < 0)
    (h13 : 0 < form41 x)
    (h14 : form1060 x ≤ 0)
    (h15 : form1154 x ≤ 0)
    (h16 : form1212 x ≤ 0)
    (h17 : form1226 x ≤ 0)
    (h18 : 0 ≤ form1313 x)
    (h19 : form1384 x ≤ 0)
    (h20 : 0 ≤ form1442 x)
    : False := by
  unfold form1764 form1449 form1013 form939 form731 form729 form717 form689 form524 form522 form519 form515 form112 form41 form1060 form1154 form1212 form1226 form1313 form1384 form1442 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 3 * h0 + 3 * h1 + 2 * h2 + 10 * h3 + 4 * h4 + 1 * h5 + 1 * h6 + 5 * h7 + 8 * h8 + 13 * h9 + 3 * h10 + 3 * h11 + 1 * h12 + 2 * h13 + 3 * h14 + 8 * h15 + 2 * h16 + 1 * h17 + 4 * h18 + 3 * h19 + 8 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1414 would falsify these necessary sign disjuncts. -/
theorem conflict1414 (x : Fin 35 → ℝ)
    (h0 : 0 < form1764 x)
    (h1 : 0 < form1380 x)
    (h2 : 0 < form1065 x)
    (h3 : 0 < form1013 x)
    (h4 : form807 x < 0)
    (h5 : 0 < form731 x)
    (h6 : 0 < form729 x)
    (h7 : 0 < form717 x)
    (h8 : 0 < form524 x)
    (h9 : 0 < form522 x)
    (h10 : 0 < form515 x)
    (h11 : 0 < form238 x)
    (h12 : 0 < form41 x)
    (h13 : form1060 x ≤ 0)
    (h14 : form1068 x ≤ 0)
    (h15 : form1159 x ≤ 0)
    (h16 : 0 ≤ form1194 x)
    (h17 : form1212 x ≤ 0)
    (h18 : 0 ≤ form1313 x)
    (h19 : 0 ≤ form1521 x)
    (h20 : 0 ≤ form1765 x)
    : False := by
  unfold form1764 form1380 form1065 form1013 form807 form731 form729 form717 form524 form522 form515 form238 form41 form1060 form1068 form1159 form1194 form1212 form1313 form1521 form1765 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 4 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 6 * h9 + 1 * h10 + 3 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 3 * h17 + 1 * h18 + 1 * h19 + 2 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1415 would falsify these necessary sign disjuncts. -/
theorem conflict1415 (x : Fin 35 → ℝ)
    (h0 : 0 < form1764 x)
    (h1 : 0 < form1185 x)
    (h2 : 0 < form1013 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form689 x)
    (h8 : 0 < form524 x)
    (h9 : 0 < form522 x)
    (h10 : 0 < form515 x)
    (h11 : 0 < form463 x)
    (h12 : form401 x < 0)
    (h13 : 0 < form375 x)
    (h14 : 0 < form238 x)
    (h15 : form112 x < 0)
    (h16 : form1060 x ≤ 0)
    (h17 : form1108 x ≤ 0)
    (h18 : form1521 x ≤ 0)
    (h19 : form1644 x ≤ 0)
    (h20 : form1765 x ≤ 0)
    : False := by
  unfold form1764 form1185 form1013 form731 form729 form719 form717 form689 form524 form522 form515 form463 form401 form375 form238 form112 form1060 form1108 form1521 form1644 form1765 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 8 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 2 * h6 + 4 * h7 + 11 * h8 + 11 * h9 + 9 * h10 + 5 * h11 + 1 * h12 + 1 * h13 + 5 * h14 + 5 * h15 + 3 * h16 + 1 * h17 + 1 * h18 + 4 * h19 + 6 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1416 would falsify these necessary sign disjuncts. -/
theorem conflict1416 (x : Fin 35 → ℝ)
    (h0 : 0 < form1764 x)
    (h1 : 0 < form1184 x)
    (h2 : form1060 x < 0)
    (h3 : form1020 x < 0)
    (h4 : 0 < form1013 x)
    (h5 : form892 x < 0)
    (h6 : 0 < form731 x)
    (h7 : 0 < form729 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form463 x)
    (h10 : 0 < form185 x)
    (h11 : 0 < form130 x)
    (h12 : 0 < form129 x)
    (h13 : form112 x < 0)
    (h14 : form60 x < 0)
    (h15 : 0 < form41 x)
    (h16 : form1028 x ≤ 0)
    (h17 : form1065 x ≤ 0)
    (h18 : form1159 x ≤ 0)
    (h19 : 0 ≤ form1380 x)
    (h20 : form1765 x ≤ 0)
    : False := by
  unfold form1764 form1184 form1060 form1020 form1013 form892 form731 form729 form522 form463 form185 form130 form129 form112 form60 form41 form1028 form1065 form1159 form1380 form1765 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 6 * h3 + 6 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 3 * h13 + 1 * h14 + 3 * h15 + 2 * h16 + 1 * h17 + 1 * h18 + 1 * h19 + 1 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1417 would falsify these necessary sign disjuncts. -/
theorem conflict1417 (x : Fin 35 → ℝ)
    (h0 : 0 < form1764 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form689 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form463 x)
    (h10 : form401 x < 0)
    (h11 : 0 < form375 x)
    (h12 : 0 < form238 x)
    (h13 : form112 x < 0)
    (h14 : form1060 x ≤ 0)
    (h15 : 0 ≤ form1068 x)
    (h16 : form1108 x ≤ 0)
    (h17 : 0 ≤ form1376 x)
    (h18 : form1521 x ≤ 0)
    (h19 : form1644 x ≤ 0)
    (h20 : form1765 x ≤ 0)
    : False := by
  unfold form1764 form731 form729 form719 form717 form689 form524 form522 form515 form463 form401 form375 form238 form112 form1060 form1068 form1108 form1376 form1521 form1644 form1765 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 12 * h0 + 2 * h1 + 2 * h2 + 3 * h3 + 2 * h4 + 6 * h5 + 15 * h6 + 12 * h7 + 12 * h8 + 6 * h9 + 1 * h10 + 1 * h11 + 7 * h12 + 7 * h13 + 3 * h14 + 1 * h15 + 2 * h16 + 1 * h17 + 1 * h18 + 4 * h19 + 8 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1418 would falsify these necessary sign disjuncts. -/
theorem conflict1418 (x : Fin 35 → ℝ)
    (h0 : form1753 x < 0)
    (h1 : form1020 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form689 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form463 x)
    (h9 : 0 < form238 x)
    (h10 : 0 < form129 x)
    (h11 : form112 x < 0)
    (h12 : 0 < form41 x)
    (h13 : 0 < form39 x)
    (h14 : form1036 x ≤ 0)
    (h15 : 0 ≤ form1084 x)
    (h16 : 0 ≤ form1497 x)
    (h17 : form1630 x ≤ 0)
    (h18 : form1644 x ≤ 0)
    (h19 : form1658 x ≤ 0)
    (h20 : 0 ≤ form1764 x)
    : False := by
  unfold form1753 form1020 form731 form729 form717 form689 form522 form515 form463 form238 form129 form112 form41 form39 form1036 form1084 form1497 form1630 form1644 form1658 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 7 * h7 + 3 * h8 + 7 * h9 + 2 * h10 + 3 * h11 + 4 * h12 + 5 * h13 + 2 * h14 + 2 * h15 + 3 * h16 + 3 * h17 + 3 * h18 + 2 * h19 + 4 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1419 would falsify these necessary sign disjuncts. -/
theorem conflict1419 (x : Fin 35 → ℝ)
    (h0 : form1753 x < 0)
    (h1 : form1020 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form689 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form463 x)
    (h9 : 0 < form238 x)
    (h10 : 0 < form129 x)
    (h11 : form112 x < 0)
    (h12 : 0 < form41 x)
    (h13 : 0 < form39 x)
    (h14 : form1036 x ≤ 0)
    (h15 : 0 ≤ form1092 x)
    (h16 : 0 ≤ form1497 x)
    (h17 : form1630 x ≤ 0)
    (h18 : form1644 x ≤ 0)
    (h19 : form1658 x ≤ 0)
    (h20 : 0 ≤ form1764 x)
    : False := by
  unfold form1753 form1020 form731 form729 form717 form689 form522 form515 form463 form238 form129 form112 form41 form39 form1036 form1092 form1497 form1630 form1644 form1658 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 3 * h5 + 1 * h6 + 9 * h7 + 3 * h8 + 9 * h9 + 2 * h10 + 3 * h11 + 4 * h12 + 5 * h13 + 2 * h14 + 2 * h15 + 3 * h16 + 3 * h17 + 3 * h18 + 2 * h19 + 4 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1420 would falsify these necessary sign disjuncts. -/
theorem conflict1420 (x : Fin 35 → ℝ)
    (h0 : form1753 x < 0)
    (h1 : form1020 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form689 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form463 x)
    (h9 : 0 < form238 x)
    (h10 : 0 < form129 x)
    (h11 : form112 x < 0)
    (h12 : 0 < form41 x)
    (h13 : 0 < form39 x)
    (h14 : 0 ≤ form1044 x)
    (h15 : form1076 x ≤ 0)
    (h16 : 0 ≤ form1497 x)
    (h17 : form1630 x ≤ 0)
    (h18 : form1644 x ≤ 0)
    (h19 : form1658 x ≤ 0)
    (h20 : 0 ≤ form1764 x)
    : False := by
  unfold form1753 form1020 form731 form729 form717 form689 form522 form515 form463 form238 form129 form112 form41 form39 form1044 form1076 form1497 form1630 form1644 form1658 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 3 * h5 + 1 * h6 + 9 * h7 + 3 * h8 + 9 * h9 + 2 * h10 + 3 * h11 + 4 * h12 + 3 * h13 + 2 * h14 + 2 * h15 + 3 * h16 + 3 * h17 + 5 * h18 + 2 * h19 + 4 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1421 would falsify these necessary sign disjuncts. -/
theorem conflict1421 (x : Fin 35 → ℝ)
    (h0 : form1753 x < 0)
    (h1 : form1020 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form689 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form463 x)
    (h9 : 0 < form238 x)
    (h10 : 0 < form129 x)
    (h11 : form112 x < 0)
    (h12 : 0 < form41 x)
    (h13 : 0 < form39 x)
    (h14 : 0 ≤ form1044 x)
    (h15 : form1108 x ≤ 0)
    (h16 : 0 ≤ form1497 x)
    (h17 : form1630 x ≤ 0)
    (h18 : form1644 x ≤ 0)
    (h19 : form1658 x ≤ 0)
    (h20 : 0 ≤ form1764 x)
    : False := by
  unfold form1753 form1020 form731 form729 form717 form689 form522 form515 form463 form238 form129 form112 form41 form39 form1044 form1108 form1497 form1630 form1644 form1658 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 3 * h5 + 1 * h6 + 9 * h7 + 3 * h8 + 9 * h9 + 2 * h10 + 3 * h11 + 2 * h12 + 3 * h13 + 2 * h14 + 2 * h15 + 3 * h16 + 3 * h17 + 5 * h18 + 2 * h19 + 4 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1422 would falsify these necessary sign disjuncts. -/
theorem conflict1422 (x : Fin 35 → ℝ)
    (h0 : 0 < form1740 x)
    (h1 : 0 < form1473 x)
    (h2 : form1100 x < 0)
    (h3 : 0 < form1066 x)
    (h4 : 0 < form1065 x)
    (h5 : form1020 x < 0)
    (h6 : 0 < form1013 x)
    (h7 : form807 x < 0)
    (h8 : 0 < form731 x)
    (h9 : 0 < form729 x)
    (h10 : 0 < form719 x)
    (h11 : 0 < form717 x)
    (h12 : 0 < form522 x)
    (h13 : 0 < form515 x)
    (h14 : 0 < form41 x)
    (h15 : form1060 x ≤ 0)
    (h16 : 0 ≤ form1116 x)
    (h17 : 0 ≤ form1194 x)
    (h18 : form1212 x ≤ 0)
    (h19 : form1292 x ≤ 0)
    (h20 : 0 ≤ form1313 x)
    : False := by
  unfold form1740 form1473 form1100 form1066 form1065 form1020 form1013 form807 form731 form729 form719 form717 form522 form515 form41 form1060 form1116 form1194 form1212 form1292 form1313 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 3 * h3 + 1 * h4 + 6 * h5 + 10 * h6 + 2 * h7 + 3 * h8 + 3 * h9 + 1 * h10 + 2 * h11 + 7 * h12 + 1 * h13 + 3 * h14 + 3 * h15 + 1 * h16 + 2 * h17 + 2 * h18 + 3 * h19 + 1 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1423 would falsify these necessary sign disjuncts. -/
theorem conflict1423 (x : Fin 35 → ℝ)
    (h0 : form1740 x < 0)
    (h1 : form1344 x < 0)
    (h2 : form1109 x < 0)
    (h3 : form1060 x < 0)
    (h4 : form1020 x < 0)
    (h5 : 0 < form1013 x)
    (h6 : form892 x < 0)
    (h7 : 0 < form731 x)
    (h8 : 0 < form729 x)
    (h9 : 0 < form719 x)
    (h10 : 0 < form717 x)
    (h11 : 0 < form689 x)
    (h12 : 0 < form522 x)
    (h13 : 0 < form515 x)
    (h14 : 0 < form504 x)
    (h15 : 0 < form238 x)
    (h16 : form112 x < 0)
    (h17 : form60 x < 0)
    (h18 : 0 < form41 x)
    (h19 : 0 ≤ form1044 x)
    (h20 : 0 ≤ form1313 x)
    : False := by
  unfold form1740 form1344 form1109 form1060 form1020 form1013 form892 form731 form729 form719 form717 form689 form522 form515 form504 form238 form112 form60 form41 form1044 form1313 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 5 * h0 + 2 * h1 + 1 * h2 + 2 * h3 + 6 * h4 + 10 * h5 + 1 * h6 + 2 * h7 + 2 * h8 + 3 * h9 + 2 * h10 + 1 * h11 + 5 * h12 + 4 * h13 + 1 * h14 + 3 * h15 + 1 * h16 + 5 * h17 + 3 * h18 + 1 * h19 + 2 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1424 would falsify these necessary sign disjuncts. -/
theorem conflict1424 (x : Fin 35 → ℝ)
    (h0 : form1740 x < 0)
    (h1 : form1020 x < 0)
    (h2 : form944 x < 0)
    (h3 : form866 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form463 x)
    (h9 : 0 < form375 x)
    (h10 : 0 < form238 x)
    (h11 : 0 < form129 x)
    (h12 : 0 < form41 x)
    (h13 : 0 < form39 x)
    (h14 : 0 ≤ form1044 x)
    (h15 : form1100 x ≤ 0)
    (h16 : form1167 x ≤ 0)
    (h17 : 0 ≤ form1452 x)
    (h18 : 0 ≤ form1497 x)
    (h19 : form1658 x ≤ 0)
    (h20 : 0 ≤ form1764 x)
    : False := by
  unfold form1740 form1020 form944 form866 form731 form729 form717 form515 form463 form375 form238 form129 form41 form39 form1044 form1100 form1167 form1452 form1497 form1658 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 4 * h1 + 3 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 4 * h6 + 2 * h7 + 3 * h8 + 5 * h9 + 6 * h10 + 1 * h11 + 7 * h12 + 4 * h13 + 1 * h14 + 1 * h15 + 5 * h16 + 1 * h17 + 1 * h18 + 1 * h19 + 1 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1425 would falsify these necessary sign disjuncts. -/
theorem conflict1425 (x : Fin 35 → ℝ)
    (h0 : form1740 x < 0)
    (h1 : form1020 x < 0)
    (h2 : form944 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form463 x)
    (h9 : 0 < form375 x)
    (h10 : 0 < form238 x)
    (h11 : 0 < form129 x)
    (h12 : form112 x < 0)
    (h13 : 0 < form41 x)
    (h14 : 0 < form39 x)
    (h15 : form1100 x ≤ 0)
    (h16 : 0 ≤ form1116 x)
    (h17 : form1167 x ≤ 0)
    (h18 : form1183 x ≤ 0)
    (h19 : form1658 x ≤ 0)
    (h20 : 0 ≤ form1752 x)
    : False := by
  unfold form1740 form1020 form944 form731 form729 form719 form717 form522 form463 form375 form238 form129 form112 form41 form39 form1100 form1116 form1167 form1183 form1658 form1752 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 9 * h0 + 12 * h1 + 4 * h2 + 10 * h3 + 10 * h4 + 3 * h5 + 14 * h6 + 2 * h7 + 10 * h8 + 15 * h9 + 9 * h10 + 7 * h11 + 2 * h12 + 18 * h13 + 10 * h14 + 6 * h15 + 5 * h16 + 14 * h17 + 1 * h18 + 3 * h19 + 4 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1426 would falsify these necessary sign disjuncts. -/
theorem conflict1426 (x : Fin 35 → ℝ)
    (h0 : form1740 x < 0)
    (h1 : form1020 x < 0)
    (h2 : form944 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form463 x)
    (h9 : 0 < form375 x)
    (h10 : 0 < form238 x)
    (h11 : 0 < form129 x)
    (h12 : form112 x < 0)
    (h13 : 0 < form41 x)
    (h14 : 0 < form39 x)
    (h15 : form1100 x ≤ 0)
    (h16 : 0 ≤ form1116 x)
    (h17 : form1167 x ≤ 0)
    (h18 : 0 ≤ form1452 x)
    (h19 : form1658 x ≤ 0)
    (h20 : 0 ≤ form1752 x)
    : False := by
  unfold form1740 form1020 form944 form731 form729 form719 form717 form522 form463 form375 form238 form129 form112 form41 form39 form1100 form1116 form1167 form1452 form1658 form1752 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 4 * h1 + 2 * h2 + 5 * h3 + 5 * h4 + 1 * h5 + 7 * h6 + 1 * h7 + 4 * h8 + 8 * h9 + 5 * h10 + 3 * h11 + 2 * h12 + 8 * h13 + 4 * h14 + 3 * h15 + 3 * h16 + 8 * h17 + 1 * h18 + 2 * h19 + 2 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1427 would falsify these necessary sign disjuncts. -/
theorem conflict1427 (x : Fin 35 → ℝ)
    (h0 : form1740 x < 0)
    (h1 : form1020 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form620 x)
    (h7 : 0 < form615 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form515 x)
    (h10 : 0 < form463 x)
    (h11 : 0 < form375 x)
    (h12 : 0 < form238 x)
    (h13 : 0 < form129 x)
    (h14 : form60 x < 0)
    (h15 : 0 < form41 x)
    (h16 : 0 < form39 x)
    (h17 : form890 x ≤ 0)
    (h18 : form1060 x ≤ 0)
    (h19 : form1076 x ≤ 0)
    (h20 : 0 ≤ form1124 x)
    : False := by
  unfold form1740 form1020 form731 form729 form719 form717 form620 form615 form522 form515 form463 form375 form238 form129 form60 form41 form39 form890 form1060 form1076 form1124 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 3 * h15 + 1 * h16 + 1 * h17 + 1 * h18 + 1 * h19 + 1 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1428 would falsify these necessary sign disjuncts. -/
theorem conflict1428 (x : Fin 35 → ℝ)
    (h0 : form1700 x < 0)
    (h1 : 0 < form1606 x)
    (h2 : form1212 x < 0)
    (h3 : form1020 x < 0)
    (h4 : 0 < form1013 x)
    (h5 : form807 x < 0)
    (h6 : 0 < form731 x)
    (h7 : 0 < form729 x)
    (h8 : 0 < form719 x)
    (h9 : 0 < form717 x)
    (h10 : 0 < form689 x)
    (h11 : 0 < form687 x)
    (h12 : 0 < form522 x)
    (h13 : 0 < form515 x)
    (h14 : 0 < form238 x)
    (h15 : form60 x < 0)
    (h16 : form1028 x ≤ 0)
    (h17 : 0 ≤ form1084 x)
    (h18 : form1226 x ≤ 0)
    (h19 : 0 ≤ form1313 x)
    (h20 : 0 ≤ form1384 x)
    : False := by
  unfold form1700 form1606 form1212 form1020 form1013 form807 form731 form729 form719 form717 form689 form687 form522 form515 form238 form60 form1028 form1084 form1226 form1313 form1384 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 2 * h1 + 3 * h2 + 6 * h3 + 24 * h4 + 6 * h5 + 5 * h6 + 5 * h7 + 5 * h8 + 5 * h9 + 5 * h10 + 5 * h11 + 16 * h12 + 5 * h13 + 4 * h14 + 6 * h15 + 1 * h16 + 1 * h17 + 4 * h18 + 5 * h19 + 4 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1429 would falsify these necessary sign disjuncts. -/
theorem conflict1429 (x : Fin 35 → ℝ)
    (h0 : form1700 x < 0)
    (h1 : form1226 x < 0)
    (h2 : 0 < form1066 x)
    (h3 : form1020 x < 0)
    (h4 : 0 < form1013 x)
    (h5 : 0 < form913 x)
    (h6 : 0 < form734 x)
    (h7 : 0 < form731 x)
    (h8 : 0 < form729 x)
    (h9 : 0 < form719 x)
    (h10 : 0 < form717 x)
    (h11 : 0 < form522 x)
    (h12 : 0 < form519 x)
    (h13 : 0 < form515 x)
    (h14 : form112 x < 0)
    (h15 : form60 x < 0)
    (h16 : 0 < form41 x)
    (h17 : form1060 x ≤ 0)
    (h18 : 0 ≤ form1084 x)
    (h19 : 0 ≤ form1218 x)
    (h20 : 0 ≤ form1542 x)
    : False := by
  unfold form1700 form1226 form1066 form1020 form1013 form913 form734 form731 form729 form719 form717 form522 form519 form515 form112 form60 form41 form1060 form1084 form1218 form1542 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 2 * h2 + 8 * h3 + 10 * h4 + 1 * h5 + 1 * h6 + 5 * h7 + 4 * h8 + 4 * h9 + 4 * h10 + 8 * h11 + 2 * h12 + 2 * h13 + 3 * h14 + 3 * h15 + 4 * h16 + 4 * h17 + 1 * h18 + 2 * h19 + 1 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1430 would falsify these necessary sign disjuncts. -/
theorem conflict1430 (x : Fin 35 → ℝ)
    (h0 : form1700 x < 0)
    (h1 : form1212 x < 0)
    (h2 : form1020 x < 0)
    (h3 : 0 < form1013 x)
    (h4 : form807 x < 0)
    (h5 : 0 < form731 x)
    (h6 : 0 < form729 x)
    (h7 : 0 < form719 x)
    (h8 : 0 < form717 x)
    (h9 : 0 < form689 x)
    (h10 : 0 < form687 x)
    (h11 : 0 < form522 x)
    (h12 : 0 < form515 x)
    (h13 : 0 < form238 x)
    (h14 : form60 x < 0)
    (h15 : form1028 x ≤ 0)
    (h16 : 0 ≤ form1084 x)
    (h17 : form1226 x ≤ 0)
    (h18 : 0 ≤ form1313 x)
    (h19 : 0 ≤ form1384 x)
    (h20 : 0 ≤ form1606 x)
    : False := by
  unfold form1700 form1212 form1020 form1013 form807 form731 form729 form719 form717 form689 form687 form522 form515 form238 form60 form1028 form1084 form1226 form1313 form1384 form1606 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 3 * h1 + 6 * h2 + 24 * h3 + 6 * h4 + 5 * h5 + 5 * h6 + 5 * h7 + 5 * h8 + 5 * h9 + 5 * h10 + 16 * h11 + 5 * h12 + 4 * h13 + 6 * h14 + 1 * h15 + 1 * h16 + 4 * h17 + 5 * h18 + 4 * h19 + 2 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1431 would falsify these necessary sign disjuncts. -/
theorem conflict1431 (x : Fin 35 → ℝ)
    (h0 : form1700 x < 0)
    (h1 : form1212 x < 0)
    (h2 : form1020 x < 0)
    (h3 : 0 < form1013 x)
    (h4 : form807 x < 0)
    (h5 : 0 < form731 x)
    (h6 : 0 < form729 x)
    (h7 : 0 < form719 x)
    (h8 : 0 < form717 x)
    (h9 : 0 < form689 x)
    (h10 : 0 < form687 x)
    (h11 : 0 < form522 x)
    (h12 : 0 < form515 x)
    (h13 : 0 < form238 x)
    (h14 : form60 x < 0)
    (h15 : form1028 x ≤ 0)
    (h16 : 0 ≤ form1084 x)
    (h17 : form1226 x ≤ 0)
    (h18 : 0 ≤ form1313 x)
    (h19 : 0 ≤ form1384 x)
    (h20 : 0 ≤ form1757 x)
    : False := by
  unfold form1700 form1212 form1020 form1013 form807 form731 form729 form719 form717 form689 form687 form522 form515 form238 form60 form1028 form1084 form1226 form1313 form1384 form1757 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 3 * h1 + 2 * h2 + 12 * h3 + 2 * h4 + 3 * h5 + 3 * h6 + 3 * h7 + 3 * h8 + 3 * h9 + 3 * h10 + 8 * h11 + 3 * h12 + 2 * h13 + 2 * h14 + 1 * h15 + 1 * h16 + 2 * h17 + 3 * h18 + 2 * h19 + 2 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1432 would falsify these necessary sign disjuncts. -/
theorem conflict1432 (x : Fin 35 → ℝ)
    (h0 : form1700 x < 0)
    (h1 : form1212 x < 0)
    (h2 : form1020 x < 0)
    (h3 : 0 < form1013 x)
    (h4 : form807 x < 0)
    (h5 : 0 < form731 x)
    (h6 : 0 < form729 x)
    (h7 : 0 < form719 x)
    (h8 : 0 < form717 x)
    (h9 : 0 < form689 x)
    (h10 : 0 < form687 x)
    (h11 : 0 < form522 x)
    (h12 : 0 < form515 x)
    (h13 : 0 < form238 x)
    (h14 : form60 x < 0)
    (h15 : form1028 x ≤ 0)
    (h16 : 0 ≤ form1084 x)
    (h17 : form1226 x ≤ 0)
    (h18 : 0 ≤ form1313 x)
    (h19 : 0 ≤ form1384 x)
    (h20 : 0 ≤ form1765 x)
    : False := by
  unfold form1700 form1212 form1020 form1013 form807 form731 form729 form719 form717 form689 form687 form522 form515 form238 form60 form1028 form1084 form1226 form1313 form1384 form1765 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 3 * h1 + 2 * h2 + 12 * h3 + 2 * h4 + 3 * h5 + 3 * h6 + 3 * h7 + 3 * h8 + 3 * h9 + 3 * h10 + 8 * h11 + 3 * h12 + 4 * h13 + 2 * h14 + 1 * h15 + 1 * h16 + 2 * h17 + 3 * h18 + 2 * h19 + 2 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1433 would falsify these necessary sign disjuncts. -/
theorem conflict1433 (x : Fin 35 → ℝ)
    (h0 : form1497 x < 0)
    (h1 : 0 < form1417 x)
    (h2 : 0 < form1066 x)
    (h3 : form1060 x < 0)
    (h4 : form1020 x < 0)
    (h5 : 0 < form1013 x)
    (h6 : 0 < form731 x)
    (h7 : 0 < form729 x)
    (h8 : 0 < form719 x)
    (h9 : 0 < form717 x)
    (h10 : 0 < form522 x)
    (h11 : 0 < form515 x)
    (h12 : 0 < form463 x)
    (h13 : form401 x < 0)
    (h14 : form112 x < 0)
    (h15 : 0 < form41 x)
    (h16 : form1028 x ≤ 0)
    (h17 : form1065 x ≤ 0)
    (h18 : 0 ≤ form1116 x)
    (h19 : form1292 x ≤ 0)
    (h20 : 0 ≤ form1313 x)
    : False := by
  unfold form1497 form1417 form1066 form1060 form1020 form1013 form731 form729 form719 form717 form522 form515 form463 form401 form112 form41 form1028 form1065 form1116 form1292 form1313 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 6 * h4 + 10 * h5 + 2 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 4 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 4 * h15 + 1 * h16 + 1 * h17 + 1 * h18 + 2 * h19 + 1 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1434 would falsify these necessary sign disjuncts. -/
theorem conflict1434 (x : Fin 35 → ℝ)
    (h0 : form1497 x < 0)
    (h1 : 0 < form1184 x)
    (h2 : 0 < form1029 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form687 x)
    (h7 : 0 < form524 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form515 x)
    (h10 : 0 < form510 x)
    (h11 : 0 < form463 x)
    (h12 : form401 x < 0)
    (h13 : 0 < form375 x)
    (h14 : 0 < form238 x)
    (h15 : form112 x < 0)
    (h16 : 0 < form41 x)
    (h17 : form1028 x ≤ 0)
    (h18 : form1065 x ≤ 0)
    (h19 : form1212 x ≤ 0)
    (h20 : 0 ≤ form1765 x)
    : False := by
  unfold form1497 form1184 form1029 form731 form729 form719 form687 form524 form522 form515 form510 form463 form401 form375 form238 form112 form41 form1028 form1065 form1212 form1765 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 6 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 4 * h7 + 6 * h8 + 4 * h9 + 6 * h10 + 5 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 3 * h15 + 1 * h16 + 7 * h17 + 3 * h18 + 2 * h19 + 2 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1435 would falsify these necessary sign disjuncts. -/
theorem conflict1435 (x : Fin 35 → ℝ)
    (h0 : 0 < form1473 x)
    (h1 : 0 < form1066 x)
    (h2 : form1060 x < 0)
    (h3 : form1020 x < 0)
    (h4 : 0 < form1013 x)
    (h5 : form807 x < 0)
    (h6 : 0 < form731 x)
    (h7 : 0 < form729 x)
    (h8 : 0 < form719 x)
    (h9 : 0 < form717 x)
    (h10 : 0 < form522 x)
    (h11 : 0 < form515 x)
    (h12 : 0 < form463 x)
    (h13 : form62 x < 0)
    (h14 : form60 x < 0)
    (h15 : 0 ≤ form1044 x)
    (h16 : 0 ≤ form1065 x)
    (h17 : form1100 x ≤ 0)
    (h18 : form1212 x ≤ 0)
    (h19 : form1226 x ≤ 0)
    (h20 : 0 ≤ form1313 x)
    : False := by
  unfold form1473 form1066 form1060 form1020 form1013 form807 form731 form729 form719 form717 form522 form515 form463 form62 form60 form1044 form1065 form1100 form1212 form1226 form1313 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 5 * h2 + 8 * h3 + 20 * h4 + 2 * h5 + 5 * h6 + 5 * h7 + 1 * h8 + 3 * h9 + 16 * h10 + 1 * h11 + 2 * h12 + 2 * h13 + 9 * h14 + 1 * h15 + 2 * h16 + 1 * h17 + 3 * h18 + 4 * h19 + 5 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1436 would falsify these necessary sign disjuncts. -/
theorem conflict1436 (x : Fin 35 → ℝ)
    (h0 : 0 < form1417 x)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : form807 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form719 x)
    (h7 : 0 < form717 x)
    (h8 : 0 < form687 x)
    (h9 : 0 < form522 x)
    (h10 : 0 < form519 x)
    (h11 : 0 < form515 x)
    (h12 : 0 < form238 x)
    (h13 : form60 x < 0)
    (h14 : 0 < form41 x)
    (h15 : form1060 x ≤ 0)
    (h16 : form1100 x ≤ 0)
    (h17 : form1159 x ≤ 0)
    (h18 : 0 ≤ form1194 x)
    (h19 : 0 ≤ form1313 x)
    (h20 : form1740 x ≤ 0)
    : False := by
  unfold form1417 form1020 form1013 form807 form731 form729 form719 form717 form687 form522 form519 form515 form238 form60 form41 form1060 form1100 form1159 form1194 form1313 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 6 * h1 + 10 * h2 + 2 * h3 + 3 * h4 + 2 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 6 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 4 * h13 + 3 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 2 * h18 + 1 * h19 + 2 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1437 would falsify these necessary sign disjuncts. -/
theorem conflict1437 (x : Fin 35 → ℝ)
    (h0 : 0 < form1359 x)
    (h1 : 0 < form1159 x)
    (h2 : 0 < form1069 x)
    (h3 : form1020 x < 0)
    (h4 : 0 < form1013 x)
    (h5 : form892 x < 0)
    (h6 : 0 < form734 x)
    (h7 : 0 < form731 x)
    (h8 : 0 < form729 x)
    (h9 : 0 < form717 x)
    (h10 : 0 < form522 x)
    (h11 : 0 < form515 x)
    (h12 : 0 < form129 x)
    (h13 : form60 x < 0)
    (h14 : 0 < form41 x)
    (h15 : 0 ≤ form793 x)
    (h16 : 0 ≤ form851 x)
    (h17 : form1116 x ≤ 0)
    (h18 : form1308 x ≤ 0)
    (h19 : form1375 x ≤ 0)
    (h20 : form1380 x ≤ 0)
    : False := by
  unfold form1359 form1159 form1069 form1020 form1013 form892 form734 form731 form729 form717 form522 form515 form129 form60 form41 form793 form851 form1116 form1308 form1375 form1380 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 4 * h3 + 6 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 2 * h14 + 2 * h15 + 1 * h16 + 1 * h17 + 1 * h18 + 1 * h19 + 1 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1438 would falsify these necessary sign disjuncts. -/
theorem conflict1438 (x : Fin 35 → ℝ)
    (h0 : form1344 x < 0)
    (h1 : form1258 x < 0)
    (h2 : 0 < form866 x)
    (h3 : 0 < form734 x)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form719 x)
    (h7 : 0 < form717 x)
    (h8 : 0 < form689 x)
    (h9 : 0 < form524 x)
    (h10 : 0 < form522 x)
    (h11 : 0 < form515 x)
    (h12 : 0 < form375 x)
    (h13 : 0 < form238 x)
    (h14 : form112 x < 0)
    (h15 : 0 < form41 x)
    (h16 : form1068 x ≤ 0)
    (h17 : 0 ≤ form1116 x)
    (h18 : form1167 x ≤ 0)
    (h19 : 0 ≤ form1313 x)
    (h20 : 0 ≤ form1764 x)
    : False := by
  unfold form1344 form1258 form866 form734 form731 form729 form719 form717 form689 form524 form522 form515 form375 form238 form112 form41 form1068 form1116 form1167 form1313 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 3 * h4 + 2 * h5 + 3 * h6 + 2 * h7 + 3 * h8 + 3 * h9 + 1 * h10 + 3 * h11 + 2 * h12 + 4 * h13 + 5 * h14 + 2 * h15 + 1 * h16 + 1 * h17 + 2 * h18 + 1 * h19 + 4 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1439 would falsify these necessary sign disjuncts. -/
theorem conflict1439 (x : Fin 35 → ℝ)
    (h0 : form1344 x < 0)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form689 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form41 x)
    (h10 : 0 ≤ form943 x)
    (h11 : form1028 x ≤ 0)
    (h12 : form1212 x ≤ 0)
    (h13 : 0 ≤ form1234 x)
    (h14 : form1287 x ≤ 0)
    (h15 : 0 ≤ form1313 x)
    (h16 : 0 ≤ form1384 x)
    (h17 : 0 ≤ form1497 x)
    (h18 : 0 ≤ form1550 x)
    (h19 : 0 ≤ form1644 x)
    (h20 : form1740 x ≤ 0)
    : False := by
  unfold form1344 form1020 form1013 form731 form729 form719 form689 form522 form515 form41 form943 form1028 form1212 form1234 form1287 form1313 form1384 form1497 form1550 form1644 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 3 * h0 + 26 * h1 + 34 * h2 + 1 * h3 + 1 * h4 + 12 * h5 + 5 * h6 + 5 * h7 + 1 * h8 + 15 * h9 + 1 * h10 + 1 * h11 + 10 * h12 + 8 * h13 + 1 * h14 + 2 * h15 + 1 * h16 + 1 * h17 + 1 * h18 + 6 * h19 + 7 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1440 would falsify these necessary sign disjuncts. -/
theorem conflict1440 (x : Fin 35 → ℝ)
    (h0 : 0 < form1288 x)
    (h1 : 0 < form1209 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form689 x)
    (h6 : 0 < form620 x)
    (h7 : 0 < form524 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form515 x)
    (h10 : 0 < form463 x)
    (h11 : form401 x < 0)
    (h12 : 0 < form375 x)
    (h13 : form112 x < 0)
    (h14 : form61 x < 0)
    (h15 : 0 < form53 x)
    (h16 : 0 < form41 x)
    (h17 : 0 ≤ form1092 x)
    (h18 : form1100 x ≤ 0)
    (h19 : 0 ≤ form1289 x)
    (h20 : 0 ≤ form1644 x)
    : False := by
  unfold form1288 form1209 form731 form729 form719 form689 form620 form524 form522 form515 form463 form401 form375 form112 form61 form53 form41 form1092 form1100 form1289 form1644 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 3 * h0 + 2 * h1 + 1 * h2 + 3 * h3 + 8 * h4 + 8 * h5 + 4 * h6 + 6 * h7 + 3 * h8 + 2 * h9 + 2 * h10 + 10 * h11 + 4 * h12 + 14 * h13 + 12 * h14 + 4 * h15 + 2 * h16 + 2 * h17 + 6 * h18 + 1 * h19 + 2 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1441 would falsify these necessary sign disjuncts. -/
theorem conflict1441 (x : Fin 35 → ℝ)
    (h0 : form1212 x < 0)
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
    (h11 : 0 < form519 x)
    (h12 : 0 < form515 x)
    (h13 : 0 < form463 x)
    (h14 : form401 x < 0)
    (h15 : 0 < form375 x)
    (h16 : 0 < form238 x)
    (h17 : 0 < form41 x)
    (h18 : form1100 x ≤ 0)
    (h19 : 0 ≤ form1289 x)
    (h20 : form1740 x ≤ 0)
    : False := by
  unfold form1212 form1020 form1013 form939 form731 form729 form719 form717 form689 form687 form522 form519 form515 form463 form401 form375 form238 form41 form1100 form1289 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 3 * h0 + 10 * h1 + 12 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 4 * h8 + 3 * h9 + 6 * h10 + 1 * h11 + 5 * h12 + 4 * h13 + 2 * h14 + 1 * h15 + 5 * h16 + 6 * h17 + 1 * h18 + 1 * h19 + 3 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1442 would falsify these necessary sign disjuncts. -/
theorem conflict1442 (x : Fin 35 → ℝ)
    (h0 : form1212 x < 0)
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
    (h11 : 0 < form519 x)
    (h12 : 0 < form515 x)
    (h13 : 0 < form463 x)
    (h14 : form401 x < 0)
    (h15 : 0 < form375 x)
    (h16 : 0 < form238 x)
    (h17 : 0 < form41 x)
    (h18 : form1100 x ≤ 0)
    (h19 : 0 ≤ form1376 x)
    (h20 : form1740 x ≤ 0)
    : False := by
  unfold form1212 form1020 form1013 form939 form731 form729 form719 form717 form689 form687 form522 form519 form515 form463 form401 form375 form238 form41 form1100 form1376 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 3 * h0 + 10 * h1 + 10 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 4 * h8 + 3 * h9 + 5 * h10 + 1 * h11 + 5 * h12 + 4 * h13 + 2 * h14 + 1 * h15 + 5 * h16 + 6 * h17 + 1 * h18 + 1 * h19 + 3 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1443 would falsify these necessary sign disjuncts. -/
theorem conflict1443 (x : Fin 35 → ℝ)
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
    (h13 : 0 < form375 x)
    (h14 : 0 < form238 x)
    (h15 : form60 x < 0)
    (h16 : form1028 x ≤ 0)
    (h17 : 0 ≤ form1084 x)
    (h18 : form1226 x ≤ 0)
    (h19 : 0 ≤ form1313 x)
    (h20 : form1510 x ≤ 0)
    : False := by
  unfold form1212 form1020 form1013 form807 form731 form729 form719 form717 form689 form687 form522 form515 form463 form375 form238 form60 form1028 form1084 form1226 form1313 form1510 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 12 * h2 + 2 * h3 + 3 * h4 + 3 * h5 + 1 * h6 + 3 * h7 + 1 * h8 + 3 * h9 + 10 * h10 + 1 * h11 + 2 * h12 + 2 * h13 + 2 * h14 + 4 * h15 + 1 * h16 + 1 * h17 + 2 * h18 + 3 * h19 + 2 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1444 would falsify these necessary sign disjuncts. -/
theorem conflict1444 (x : Fin 35 → ℝ)
    (h0 : form1209 x < 0)
    (h1 : form1020 x < 0)
    (h2 : 0 < form807 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form689 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form463 x)
    (h10 : 0 < form129 x)
    (h11 : form112 x < 0)
    (h12 : form60 x < 0)
    (h13 : 0 < form41 x)
    (h14 : form1013 x ≤ 0)
    (h15 : form1060 x ≤ 0)
    (h16 : 0 ≤ form1092 x)
    (h17 : form1100 x ≤ 0)
    (h18 : form1154 x ≤ 0)
    (h19 : form1204 x ≤ 0)
    (h20 : form1740 x ≤ 0)
    : False := by
  unfold form1209 form1020 form807 form731 form729 form719 form717 form689 form515 form463 form129 form112 form60 form41 form1013 form1060 form1092 form1100 form1154 form1204 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 8 * h1 + 20 * h2 + 19 * h3 + 18 * h4 + 14 * h5 + 18 * h6 + 5 * h7 + 9 * h8 + 4 * h9 + 14 * h10 + 9 * h11 + 7 * h12 + 4 * h13 + 6 * h14 + 18 * h15 + 9 * h16 + 9 * h17 + 5 * h18 + 4 * h19 + 9 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1445 would falsify these necessary sign disjuncts. -/
theorem conflict1445 (x : Fin 35 → ℝ)
    (h0 : 0 < form1101 x)
    (h1 : form1086 x < 0)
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
    (h18 : form1183 x ≤ 0)
    (h19 : 0 ≤ form1497 x)
    (h20 : 0 ≤ form1764 x)
    : False := by
  unfold form1101 form1086 form1020 form731 form729 form719 form717 form522 form515 form463 form129 form60 form41 form39 form890 form1060 form1084 form1100 form1183 form1497 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 5 * h0 + 1 * h1 + 4 * h2 + 3 * h3 + 3 * h4 + 3 * h5 + 3 * h6 + 7 * h7 + 1 * h8 + 8 * h9 + 4 * h10 + 3 * h11 + 9 * h12 + 2 * h13 + 6 * h14 + 3 * h15 + 3 * h16 + 2 * h17 + 1 * h18 + 1 * h19 + 3 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1446 would falsify these necessary sign disjuncts. -/
theorem conflict1446 (x : Fin 35 → ℝ)
    (h0 : 0 < form1101 x)
    (h1 : form1064 x < 0)
    (h2 : form1020 x < 0)
    (h3 : form824 x < 0)
    (h4 : form822 x < 0)
    (h5 : 0 < form731 x)
    (h6 : 0 < form729 x)
    (h7 : 0 < form719 x)
    (h8 : 0 < form717 x)
    (h9 : 0 < form522 x)
    (h10 : 0 < form463 x)
    (h11 : 0 < form375 x)
    (h12 : 0 < form129 x)
    (h13 : form112 x < 0)
    (h14 : 0 < form41 x)
    (h15 : form890 x ≤ 0)
    (h16 : 0 ≤ form996 x)
    (h17 : form1065 x ≤ 0)
    (h18 : form1100 x ≤ 0)
    (h19 : 0 ≤ form1658 x)
    (h20 : 0 ≤ form1764 x)
    : False := by
  unfold form1101 form1064 form1020 form824 form822 form731 form729 form719 form717 form522 form463 form375 form129 form112 form41 form890 form996 form1065 form1100 form1658 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 5 * h0 + 2 * h1 + 2 * h2 + 2 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 4 * h7 + 1 * h8 + 3 * h9 + 8 * h10 + 3 * h11 + 4 * h12 + 4 * h13 + 7 * h14 + 5 * h15 + 2 * h16 + 3 * h17 + 4 * h18 + 3 * h19 + 5 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1447 would falsify these necessary sign disjuncts. -/
theorem conflict1447 (x : Fin 35 → ℝ)
    (h0 : 0 < form1101 x)
    (h1 : form1060 x < 0)
    (h2 : form793 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form238 x)
    (h10 : 0 < form129 x)
    (h11 : form60 x < 0)
    (h12 : 0 < form41 x)
    (h13 : form890 x ≤ 0)
    (h14 : form1044 x ≤ 0)
    (h15 : 0 ≤ form1065 x)
    (h16 : form1100 x ≤ 0)
    (h17 : 0 ≤ form1194 x)
    (h18 : form1406 x ≤ 0)
    (h19 : 0 ≤ form1550 x)
    (h20 : 0 ≤ form1764 x)
    : False := by
  unfold form1101 form1060 form793 form731 form729 form719 form717 form522 form515 form238 form129 form60 form41 form890 form1044 form1065 form1100 form1194 form1406 form1550 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 8 * h1 + 4 * h2 + 8 * h3 + 8 * h4 + 1 * h5 + 8 * h6 + 11 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 4 * h11 + 5 * h12 + 4 * h13 + 3 * h14 + 6 * h15 + 1 * h16 + 7 * h17 + 1 * h18 + 1 * h19 + 3 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1448 would falsify these necessary sign disjuncts. -/
theorem conflict1448 (x : Fin 35 → ℝ)
    (h0 : 0 < form1101 x)
    (h1 : form807 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form689 x)
    (h7 : 0 < form687 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form515 x)
    (h10 : 0 < form463 x)
    (h11 : 0 < form375 x)
    (h12 : 0 < form238 x)
    (h13 : 0 < form39 x)
    (h14 : form890 x ≤ 0)
    (h15 : form1044 x ≤ 0)
    (h16 : 0 ≤ form1092 x)
    (h17 : form1100 x ≤ 0)
    (h18 : form1226 x ≤ 0)
    (h19 : 0 ≤ form1313 x)
    (h20 : form1359 x ≤ 0)
    : False := by
  unfold form1101 form807 form731 form729 form719 form717 form689 form687 form522 form515 form463 form375 form238 form39 form890 form1044 form1092 form1100 form1226 form1313 form1359 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 2 * h3 + 1 * h4 + 2 * h5 + 4 * h6 + 2 * h7 + 4 * h8 + 4 * h9 + 2 * h10 + 2 * h11 + 5 * h12 + 3 * h13 + 1 * h14 + 5 * h15 + 5 * h16 + 1 * h17 + 1 * h18 + 2 * h19 + 2 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1449 would falsify these necessary sign disjuncts. -/
theorem conflict1449 (x : Fin 35 → ℝ)
    (h0 : form1100 x < 0)
    (h1 : 0 < form1065 x)
    (h2 : form1020 x < 0)
    (h3 : 0 < form1013 x)
    (h4 : form939 x < 0)
    (h5 : 0 < form731 x)
    (h6 : 0 < form729 x)
    (h7 : 0 < form719 x)
    (h8 : 0 < form717 x)
    (h9 : 0 < form689 x)
    (h10 : 0 < form522 x)
    (h11 : 0 < form519 x)
    (h12 : 0 < form515 x)
    (h13 : 0 < form463 x)
    (h14 : form401 x < 0)
    (h15 : 0 < form375 x)
    (h16 : form62 x < 0)
    (h17 : 0 < form41 x)
    (h18 : form1060 x ≤ 0)
    (h19 : form1212 x ≤ 0)
    (h20 : 0 ≤ form1289 x)
    : False := by
  unfold form1100 form1065 form1020 form1013 form939 form731 form729 form719 form717 form689 form522 form519 form515 form463 form401 form375 form62 form41 form1060 form1212 form1289 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 14 * h2 + 16 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 2 * h9 + 11 * h10 + 3 * h11 + 2 * h12 + 6 * h13 + 2 * h14 + 1 * h15 + 3 * h16 + 8 * h17 + 3 * h18 + 3 * h19 + 1 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1450 would falsify these necessary sign disjuncts. -/
theorem conflict1450 (x : Fin 35 → ℝ)
    (h0 : form1100 x < 0)
    (h1 : 0 < form1065 x)
    (h2 : form1020 x < 0)
    (h3 : 0 < form1013 x)
    (h4 : form939 x < 0)
    (h5 : 0 < form731 x)
    (h6 : 0 < form729 x)
    (h7 : 0 < form719 x)
    (h8 : 0 < form717 x)
    (h9 : 0 < form689 x)
    (h10 : 0 < form522 x)
    (h11 : 0 < form519 x)
    (h12 : 0 < form515 x)
    (h13 : 0 < form463 x)
    (h14 : form401 x < 0)
    (h15 : 0 < form375 x)
    (h16 : form62 x < 0)
    (h17 : 0 < form41 x)
    (h18 : form1060 x ≤ 0)
    (h19 : form1212 x ≤ 0)
    (h20 : 0 ≤ form1376 x)
    : False := by
  unfold form1100 form1065 form1020 form1013 form939 form731 form729 form719 form717 form689 form522 form519 form515 form463 form401 form375 form62 form41 form1060 form1212 form1376 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 14 * h2 + 14 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 2 * h9 + 10 * h10 + 3 * h11 + 2 * h12 + 6 * h13 + 2 * h14 + 1 * h15 + 3 * h16 + 8 * h17 + 3 * h18 + 3 * h19 + 1 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1451 would falsify these necessary sign disjuncts. -/
theorem conflict1451 (x : Fin 35 → ℝ)
    (h0 : form1100 x < 0)
    (h1 : form1065 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form524 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form510 x)
    (h10 : 0 < form463 x)
    (h11 : 0 < form375 x)
    (h12 : form62 x < 0)
    (h13 : form60 x < 0)
    (h14 : 0 ≤ form892 x)
    (h15 : 0 ≤ form1044 x)
    (h16 : 0 ≤ form1066 x)
    (h17 : form1167 x ≤ 0)
    (h18 : form1212 x ≤ 0)
    (h19 : form1226 x ≤ 0)
    (h20 : 0 ≤ form1313 x)
    : False := by
  unfold form1100 form1065 form1013 form731 form729 form719 form717 form524 form522 form510 form463 form375 form62 form60 form892 form1044 form1066 form1167 form1212 form1226 form1313 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 1 * h18 + 1 * h19 + 1 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1452 would falsify these necessary sign disjuncts. -/
theorem conflict1452 (x : Fin 35 → ℝ)
    (h0 : form1100 x < 0)
    (h1 : form1065 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form524 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form510 x)
    (h10 : 0 < form463 x)
    (h11 : 0 < form375 x)
    (h12 : form62 x < 0)
    (h13 : form60 x < 0)
    (h14 : 0 ≤ form892 x)
    (h15 : 0 ≤ form1044 x)
    (h16 : 0 ≤ form1066 x)
    (h17 : form1167 x ≤ 0)
    (h18 : form1212 x ≤ 0)
    (h19 : 0 ≤ form1313 x)
    (h20 : form1502 x ≤ 0)
    : False := by
  unfold form1100 form1065 form1013 form731 form729 form719 form717 form524 form522 form510 form463 form375 form62 form60 form892 form1044 form1066 form1167 form1212 form1313 form1502 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 1 * h18 + 1 * h19 + 1 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1453 would falsify these necessary sign disjuncts. -/
theorem conflict1453 (x : Fin 35 → ℝ)
    (h0 : 0 < form1070 x)
    (h1 : 0 < form1065 x)
    (h2 : form1063 x < 0)
    (h3 : 0 < form1013 x)
    (h4 : form995 x < 0)
    (h5 : form939 x < 0)
    (h6 : 0 < form731 x)
    (h7 : 0 < form729 x)
    (h8 : 0 < form717 x)
    (h9 : 0 < form680 x)
    (h10 : 0 < form524 x)
    (h11 : 0 < form515 x)
    (h12 : form401 x < 0)
    (h13 : form112 x < 0)
    (h14 : form62 x < 0)
    (h15 : 0 < form41 x)
    (h16 : 0 ≤ form1060 x)
    (h17 : form1068 x ≤ 0)
    (h18 : form1167 x ≤ 0)
    (h19 : 0 ≤ form1313 x)
    (h20 : 0 ≤ form1584 x)
    : False := by
  unfold form1070 form1065 form1063 form1013 form995 form939 form731 form729 form717 form680 form524 form515 form401 form112 form62 form41 form1060 form1068 form1167 form1313 form1584 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 2 * h5 + 3 * h6 + 3 * h7 + 3 * h8 + 1 * h9 + 3 * h10 + 1 * h11 + 4 * h12 + 3 * h13 + 3 * h14 + 3 * h15 + 2 * h16 + 3 * h17 + 4 * h18 + 3 * h19 + 3 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1454 would falsify these necessary sign disjuncts. -/
theorem conflict1454 (x : Fin 35 → ℝ)
    (h0 : 0 < form1070 x)
    (h1 : 0 < form1065 x)
    (h2 : form1063 x < 0)
    (h3 : 0 < form1013 x)
    (h4 : form939 x < 0)
    (h5 : 0 < form731 x)
    (h6 : 0 < form729 x)
    (h7 : 0 < form717 x)
    (h8 : 0 < form680 x)
    (h9 : 0 < form524 x)
    (h10 : 0 < form515 x)
    (h11 : form401 x < 0)
    (h12 : form112 x < 0)
    (h13 : form62 x < 0)
    (h14 : 0 < form41 x)
    (h15 : form995 x ≤ 0)
    (h16 : 0 ≤ form1060 x)
    (h17 : form1068 x ≤ 0)
    (h18 : form1167 x ≤ 0)
    (h19 : 0 ≤ form1313 x)
    (h20 : 0 ≤ form1584 x)
    : False := by
  unfold form1070 form1065 form1063 form1013 form939 form731 form729 form717 form680 form524 form515 form401 form112 form62 form41 form995 form1060 form1068 form1167 form1313 form1584 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 2 * h4 + 3 * h5 + 3 * h6 + 3 * h7 + 1 * h8 + 3 * h9 + 1 * h10 + 4 * h11 + 3 * h12 + 3 * h13 + 3 * h14 + 1 * h15 + 2 * h16 + 3 * h17 + 4 * h18 + 3 * h19 + 3 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1455 would falsify these necessary sign disjuncts. -/
theorem conflict1455 (x : Fin 35 → ℝ)
    (h0 : 0 < form1069 x)
    (h1 : 0 < form1066 x)
    (h2 : 0 < form1065 x)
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
    (h17 : form1060 x ≤ 0)
    (h18 : form1068 x ≤ 0)
    (h19 : 0 ≤ form1239 x)
    (h20 : form1380 x ≤ 0)
    : False := by
  unfold form1069 form1066 form1065 form1020 form1013 form939 form892 form731 form729 form717 form522 form515 form463 form401 form129 form60 form41 form1060 form1068 form1239 form1380 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 3 * h0 + 2 * h1 + 1 * h2 + 12 * h3 + 12 * h4 + 4 * h5 + 3 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 6 * h10 + 1 * h11 + 4 * h12 + 2 * h13 + 1 * h14 + 1 * h15 + 6 * h16 + 3 * h17 + 1 * h18 + 2 * h19 + 2 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1456 would falsify these necessary sign disjuncts. -/
theorem conflict1456 (x : Fin 35 → ℝ)
    (h0 : 0 < form1069 x)
    (h1 : 0 < form1066 x)
    (h2 : form1020 x < 0)
    (h3 : 0 < form1013 x)
    (h4 : form892 x < 0)
    (h5 : 0 < form734 x)
    (h6 : 0 < form731 x)
    (h7 : 0 < form729 x)
    (h8 : 0 < form719 x)
    (h9 : 0 < form717 x)
    (h10 : 0 < form522 x)
    (h11 : 0 < form515 x)
    (h12 : form60 x < 0)
    (h13 : 0 < form41 x)
    (h14 : 0 ≤ form793 x)
    (h15 : 0 ≤ form913 x)
    (h16 : form1060 x ≤ 0)
    (h17 : form1068 x ≤ 0)
    (h18 : form1116 x ≤ 0)
    (h19 : form1380 x ≤ 0)
    (h20 : 0 ≤ form1537 x)
    : False := by
  unfold form1069 form1066 form1020 form1013 form892 form734 form731 form729 form719 form717 form522 form515 form60 form41 form793 form913 form1060 form1068 form1116 form1380 form1537 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 3 * h0 + 2 * h1 + 16 * h2 + 16 * h3 + 3 * h4 + 2 * h5 + 5 * h6 + 3 * h7 + 2 * h8 + 3 * h9 + 6 * h10 + 2 * h11 + 3 * h12 + 7 * h13 + 8 * h14 + 2 * h15 + 3 * h16 + 2 * h17 + 1 * h18 + 3 * h19 + 1 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1457 would falsify these necessary sign disjuncts. -/
theorem conflict1457 (x : Fin 35 → ℝ)
    (h0 : 0 < form1066 x)
    (h1 : form1060 x < 0)
    (h2 : form1020 x < 0)
    (h3 : 0 < form1013 x)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form719 x)
    (h7 : 0 < form717 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form515 x)
    (h10 : 0 < form463 x)
    (h11 : form401 x < 0)
    (h12 : 0 < form375 x)
    (h13 : form112 x < 0)
    (h14 : 0 < form41 x)
    (h15 : form1028 x ≤ 0)
    (h16 : form1065 x ≤ 0)
    (h17 : 0 ≤ form1116 x)
    (h18 : form1167 x ≤ 0)
    (h19 : form1292 x ≤ 0)
    (h20 : 0 ≤ form1313 x)
    : False := by
  unfold form1066 form1060 form1020 form1013 form731 form729 form719 form717 form522 form515 form463 form401 form375 form112 form41 form1028 form1065 form1116 form1167 form1292 form1313 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 6 * h2 + 14 * h3 + 2 * h4 + 2 * h5 + 2 * h6 + 2 * h7 + 7 * h8 + 1 * h9 + 2 * h10 + 2 * h11 + 1 * h12 + 2 * h13 + 6 * h14 + 2 * h15 + 1 * h16 + 2 * h17 + 1 * h18 + 3 * h19 + 2 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1458 would falsify these necessary sign disjuncts. -/
theorem conflict1458 (x : Fin 35 → ℝ)
    (h0 : 0 < form1065 x)
    (h1 : 0 < form1013 x)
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
    (h12 : 0 < form463 x)
    (h13 : form401 x < 0)
    (h14 : 0 < form375 x)
    (h15 : 0 < form41 x)
    (h16 : form1060 x ≤ 0)
    (h17 : form1068 x ≤ 0)
    (h18 : form1212 x ≤ 0)
    (h19 : 0 ≤ form1289 x)
    (h20 : form1380 x ≤ 0)
    : False := by
  unfold form1065 form1013 form939 form731 form729 form719 form717 form689 form524 form522 form519 form515 form463 form401 form375 form41 form1060 form1068 form1212 form1289 form1380 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 2 * h7 + 7 * h8 + 14 * h9 + 6 * h10 + 5 * h11 + 9 * h12 + 2 * h13 + 1 * h14 + 2 * h15 + 3 * h16 + 1 * h17 + 3 * h18 + 1 * h19 + 3 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1459 would falsify these necessary sign disjuncts. -/
theorem conflict1459 (x : Fin 35 → ℝ)
    (h0 : form1065 x < 0)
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
    (h12 : form401 x < 0)
    (h13 : form112 x < 0)
    (h14 : 0 < form41 x)
    (h15 : form1028 x ≤ 0)
    (h16 : 0 ≤ form1066 x)
    (h17 : form1084 x ≤ 0)
    (h18 : 0 ≤ form1234 x)
    (h19 : 0 ≤ form1313 x)
    (h20 : form1644 x ≤ 0)
    : False := by
  unfold form1065 form1060 form1029 form1020 form1013 form892 form731 form729 form719 form717 form522 form515 form401 form112 form41 form1028 form1066 form1084 form1234 form1313 form1644 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 3 * h0 + 1 * h1 + 2 * h2 + 12 * h3 + 12 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 3 * h10 + 1 * h11 + 1 * h12 + 2 * h13 + 5 * h14 + 1 * h15 + 2 * h16 + 1 * h17 + 3 * h18 + 1 * h19 + 2 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1460 would falsify these necessary sign disjuncts. -/
theorem conflict1460 (x : Fin 35 → ℝ)
    (h0 : form1061 x < 0)
    (h1 : form944 x < 0)
    (h2 : form866 x < 0)
    (h3 : 0 < form717 x)
    (h4 : 0 < form620 x)
    (h5 : 0 < form615 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form504 x)
    (h9 : 0 < form463 x)
    (h10 : 0 < form375 x)
    (h11 : 0 < form238 x)
    (h12 : 0 < form129 x)
    (h13 : 0 < form41 x)
    (h14 : 0 < form39 x)
    (h15 : form890 x ≤ 0)
    (h16 : form1060 x ≤ 0)
    (h17 : 0 ≤ form1452 x)
    (h18 : 0 ≤ form1497 x)
    (h19 : form1644 x ≤ 0)
    (h20 : 0 ≤ form1764 x)
    : False := by
  unfold form1061 form944 form866 form717 form620 form615 form522 form515 form504 form463 form375 form238 form129 form41 form39 form890 form1060 form1452 form1497 form1644 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 2 * h13 + 1 * h14 + 2 * h15 + 1 * h16 + 1 * h17 + 1 * h18 + 2 * h19 + 1 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1461 would falsify these necessary sign disjuncts. -/
theorem conflict1461 (x : Fin 35 → ℝ)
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
    (h14 : 0 < form39 x)
    (h15 : form890 x ≤ 0)
    (h16 : 0 ≤ form1060 x)
    (h17 : 0 ≤ form1418 x)
    (h18 : form1644 x ≤ 0)
    (h19 : 0 ≤ form1752 x)
    (h20 : 0 ≤ form1764 x)
    : False := by
  unfold form1061 form866 form731 form729 form719 form717 form620 form615 form522 form504 form463 form375 form129 form41 form39 form890 form1060 form1418 form1644 form1752 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 3 * h0 + 2 * h1 + 2 * h2 + 2 * h3 + 1 * h4 + 2 * h5 + 2 * h6 + 2 * h7 + 3 * h8 + 3 * h9 + 2 * h10 + 2 * h11 + 3 * h12 + 4 * h13 + 1 * h14 + 5 * h15 + 1 * h16 + 1 * h17 + 3 * h18 + 2 * h19 + 2 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1462 would falsify these necessary sign disjuncts. -/
theorem conflict1462 (x : Fin 35 → ℝ)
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
    (h14 : 0 < form39 x)
    (h15 : form890 x ≤ 0)
    (h16 : 0 ≤ form1060 x)
    (h17 : 0 ≤ form1442 x)
    (h18 : form1644 x ≤ 0)
    (h19 : 0 ≤ form1752 x)
    (h20 : 0 ≤ form1764 x)
    : False := by
  unfold form1061 form866 form731 form729 form719 form717 form620 form615 form522 form504 form463 form375 form129 form41 form39 form890 form1060 form1442 form1644 form1752 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 3 * h0 + 2 * h1 + 2 * h2 + 2 * h3 + 1 * h4 + 2 * h5 + 2 * h6 + 2 * h7 + 3 * h8 + 3 * h9 + 1 * h10 + 2 * h11 + 3 * h12 + 4 * h13 + 1 * h14 + 5 * h15 + 1 * h16 + 1 * h17 + 3 * h18 + 2 * h19 + 2 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1463 would falsify these necessary sign disjuncts. -/
theorem conflict1463 (x : Fin 35 → ℝ)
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
    (h14 : 0 < form39 x)
    (h15 : form890 x ≤ 0)
    (h16 : 0 ≤ form1060 x)
    (h17 : 0 ≤ form1466 x)
    (h18 : form1644 x ≤ 0)
    (h19 : 0 ≤ form1752 x)
    (h20 : 0 ≤ form1764 x)
    : False := by
  unfold form1061 form866 form731 form729 form719 form717 form620 form615 form522 form504 form463 form375 form129 form41 form39 form890 form1060 form1466 form1644 form1752 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 3 * h0 + 2 * h1 + 2 * h2 + 2 * h3 + 1 * h4 + 2 * h5 + 2 * h6 + 2 * h7 + 3 * h8 + 3 * h9 + 1 * h10 + 2 * h11 + 2 * h12 + 4 * h13 + 1 * h14 + 5 * h15 + 1 * h16 + 1 * h17 + 3 * h18 + 2 * h19 + 2 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1464 would falsify these necessary sign disjuncts. -/
theorem conflict1464 (x : Fin 35 → ℝ)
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
    (h14 : 0 < form39 x)
    (h15 : form890 x ≤ 0)
    (h16 : 0 ≤ form1218 x)
    (h17 : 0 ≤ form1497 x)
    (h18 : form1644 x ≤ 0)
    (h19 : 0 ≤ form1752 x)
    (h20 : 0 ≤ form1764 x)
    : False := by
  unfold form1061 form866 form731 form729 form719 form717 form620 form615 form522 form504 form463 form375 form129 form41 form39 form890 form1218 form1497 form1644 form1752 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 2 * h2 + 2 * h3 + 1 * h4 + 2 * h5 + 2 * h6 + 2 * h7 + 3 * h8 + 2 * h9 + 1 * h10 + 2 * h11 + 2 * h12 + 3 * h13 + 1 * h14 + 4 * h15 + 1 * h16 + 1 * h17 + 3 * h18 + 1 * h19 + 1 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1465 would falsify these necessary sign disjuncts. -/
theorem conflict1465 (x : Fin 35 → ℝ)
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
    (h12 : 0 < form129 x)
    (h13 : 0 < form41 x)
    (h14 : 0 < form39 x)
    (h15 : form890 x ≤ 0)
    (h16 : 0 ≤ form1295 x)
    (h17 : 0 ≤ form1497 x)
    (h18 : form1644 x ≤ 0)
    (h19 : 0 ≤ form1752 x)
    (h20 : 0 ≤ form1764 x)
    : False := by
  unfold form1061 form866 form731 form729 form717 form620 form615 form522 form515 form504 form463 form375 form129 form41 form39 form890 form1295 form1497 form1644 form1752 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 2 * h13 + 1 * h14 + 3 * h15 + 1 * h16 + 1 * h17 + 3 * h18 + 1 * h19 + 1 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1466 would falsify these necessary sign disjuncts. -/
theorem conflict1466 (x : Fin 35 → ℝ)
    (h0 : form1061 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form620 x)
    (h5 : 0 < form615 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form504 x)
    (h9 : 0 < form463 x)
    (h10 : 0 < form375 x)
    (h11 : 0 < form238 x)
    (h12 : 0 < form129 x)
    (h13 : form112 x < 0)
    (h14 : form60 x < 0)
    (h15 : 0 < form41 x)
    (h16 : form890 x ≤ 0)
    (h17 : 0 ≤ form1092 x)
    (h18 : form1116 x ≤ 0)
    (h19 : 0 ≤ form1752 x)
    (h20 : 0 ≤ form1764 x)
    : False := by
  unfold form1061 form731 form729 form717 form620 form615 form522 form515 form504 form463 form375 form238 form129 form112 form60 form41 form890 form1092 form1116 form1752 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 2 * h16 + 2 * h17 + 2 * h18 + 1 * h19 + 2 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1467 would falsify these necessary sign disjuncts. -/
theorem conflict1467 (x : Fin 35 → ℝ)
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
    (h11 : 0 < form238 x)
    (h12 : 0 < form41 x)
    (h13 : form1028 x ≤ 0)
    (h14 : form1060 x ≤ 0)
    (h15 : form1212 x ≤ 0)
    (h16 : 0 ≤ form1234 x)
    (h17 : form1257 x ≤ 0)
    (h18 : 0 ≤ form1313 x)
    (h19 : 0 ≤ form1384 x)
    (h20 : form1740 x ≤ 0)
    : False := by
  unfold form1029 form1020 form1013 form892 form731 form729 form719 form717 form689 form522 form515 form238 form41 form1028 form1060 form1212 form1234 form1257 form1313 form1384 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 12 * h1 + 14 * h2 + 1 * h3 + 2 * h4 + 2 * h5 + 5 * h6 + 2 * h7 + 3 * h8 + 5 * h9 + 2 * h10 + 1 * h11 + 6 * h12 + 1 * h13 + 2 * h14 + 3 * h15 + 3 * h16 + 1 * h17 + 1 * h18 + 1 * h19 + 3 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1468 would falsify these necessary sign disjuncts. -/
theorem conflict1468 (x : Fin 35 → ℝ)
    (h0 : 0 < form1029 x)
    (h1 : 0 < form1013 x)
    (h2 : form807 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form687 x)
    (h7 : 0 < form524 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form515 x)
    (h10 : 0 < form510 x)
    (h11 : 0 < form238 x)
    (h12 : form60 x < 0)
    (h13 : 0 < form41 x)
    (h14 : form1028 x ≤ 0)
    (h15 : form1159 x ≤ 0)
    (h16 : 0 ≤ form1194 x)
    (h17 : form1212 x ≤ 0)
    (h18 : 0 ≤ form1313 x)
    (h19 : 0 ≤ form1521 x)
    (h20 : 0 ≤ form1765 x)
    : False := by
  unfold form1029 form1013 form807 form731 form729 form717 form687 form524 form522 form515 form510 form238 form60 form41 form1028 form1159 form1194 form1212 form1313 form1521 form1765 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 6 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 6 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 1 * h13 + 2 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 1 * h18 + 1 * h19 + 1 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1469 would falsify these necessary sign disjuncts. -/
theorem conflict1469 (x : Fin 35 → ℝ)
    (h0 : 0 < form1029 x)
    (h1 : 0 < form1013 x)
    (h2 : form807 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form687 x)
    (h7 : 0 < form524 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form515 x)
    (h10 : 0 < form510 x)
    (h11 : 0 < form238 x)
    (h12 : form60 x < 0)
    (h13 : 0 < form41 x)
    (h14 : form1028 x ≤ 0)
    (h15 : form1159 x ≤ 0)
    (h16 : 0 ≤ form1194 x)
    (h17 : form1212 x ≤ 0)
    (h18 : 0 ≤ form1313 x)
    (h19 : 0 ≤ form1584 x)
    (h20 : 0 ≤ form1765 x)
    : False := by
  unfold form1029 form1013 form807 form731 form729 form717 form687 form524 form522 form515 form510 form238 form60 form41 form1028 form1159 form1194 form1212 form1313 form1584 form1765 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 6 * h1 + 2 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 2 * h6 + 1 * h7 + 6 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 3 * h12 + 1 * h13 + 2 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 1 * h18 + 1 * h19 + 1 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1470 would falsify these necessary sign disjuncts. -/
theorem conflict1470 (x : Fin 35 → ℝ)
    (h0 : form1024 x < 0)
    (h1 : form944 x < 0)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form620 x)
    (h5 : 0 < form615 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form463 x)
    (h9 : 0 < form375 x)
    (h10 : 0 < form238 x)
    (h11 : form112 x < 0)
    (h12 : 0 < form41 x)
    (h13 : 0 < form39 x)
    (h14 : form890 x ≤ 0)
    (h15 : form1167 x ≤ 0)
    (h16 : form1368 x ≤ 0)
    (h17 : 0 ≤ form1497 x)
    (h18 : 0 ≤ form1606 x)
    (h19 : form1658 x ≤ 0)
    (h20 : 0 ≤ form1764 x)
    : False := by
  unfold form1024 form944 form719 form717 form620 form615 form522 form515 form463 form375 form238 form112 form41 form39 form890 form1167 form1368 form1497 form1606 form1658 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 3 * h6 + 1 * h7 + 3 * h8 + 2 * h9 + 2 * h10 + 1 * h11 + 3 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 2 * h16 + 1 * h17 + 1 * h18 + 1 * h19 + 2 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1471 would falsify these necessary sign disjuncts. -/
theorem conflict1471 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : form943 x < 0)
    (h3 : form807 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form722 x)
    (h6 : 0 < form719 x)
    (h7 : 0 < form717 x)
    (h8 : 0 < form689 x)
    (h9 : 0 < form522 x)
    (h10 : 0 < form515 x)
    (h11 : 0 < form238 x)
    (h12 : 0 < form41 x)
    (h13 : form1028 x ≤ 0)
    (h14 : 0 ≤ form1084 x)
    (h15 : form1271 x ≤ 0)
    (h16 : 0 ≤ form1313 x)
    (h17 : 0 ≤ form1384 x)
    (h18 : 0 ≤ form1550 x)
    (h19 : form1644 x ≤ 0)
    (h20 : form1740 x ≤ 0)
    : False := by
  unfold form1020 form1013 form943 form807 form731 form722 form719 form717 form689 form522 form515 form238 form41 form1028 form1084 form1271 form1313 form1384 form1550 form1644 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 10 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 4 * h9 + 3 * h10 + 2 * h11 + 3 * h12 + 1 * h13 + 1 * h14 + 2 * h15 + 1 * h16 + 1 * h17 + 2 * h18 + 1 * h19 + 3 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1472 would falsify these necessary sign disjuncts. -/
theorem conflict1472 (x : Fin 35 → ℝ)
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
    (h10 : 0 < form519 x)
    (h11 : 0 < form515 x)
    (h12 : 0 < form463 x)
    (h13 : form401 x < 0)
    (h14 : 0 < form375 x)
    (h15 : 0 < form238 x)
    (h16 : 0 < form41 x)
    (h17 : form1100 x ≤ 0)
    (h18 : form1212 x ≤ 0)
    (h19 : 0 ≤ form1376 x)
    (h20 : form1740 x ≤ 0)
    : False := by
  unfold form1020 form1013 form939 form731 form729 form719 form717 form689 form687 form522 form519 form515 form463 form401 form375 form238 form41 form1100 form1212 form1376 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 10 * h0 + 10 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 4 * h7 + 3 * h8 + 5 * h9 + 1 * h10 + 5 * h11 + 4 * h12 + 2 * h13 + 1 * h14 + 5 * h15 + 6 * h16 + 1 * h17 + 3 * h18 + 1 * h19 + 3 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1473 would falsify these necessary sign disjuncts. -/
theorem conflict1473 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : form939 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form689 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form515 x)
    (h10 : form401 x < 0)
    (h11 : form112 x < 0)
    (h12 : form62 x < 0)
    (h13 : 0 < form41 x)
    (h14 : form1060 x ≤ 0)
    (h15 : 0 ≤ form1092 x)
    (h16 : form1100 x ≤ 0)
    (h17 : form1212 x ≤ 0)
    (h18 : 0 ≤ form1234 x)
    (h19 : 0 ≤ form1313 x)
    (h20 : 0 ≤ form1607 x)
    : False := by
  unfold form1020 form1013 form939 form731 form729 form719 form717 form689 form522 form515 form401 form112 form62 form41 form1060 form1092 form1100 form1212 form1234 form1313 form1607 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 14 * h0 + 18 * h1 + 2 * h2 + 2 * h3 + 2 * h4 + 8 * h5 + 2 * h6 + 7 * h7 + 5 * h8 + 1 * h9 + 3 * h10 + 5 * h11 + 3 * h12 + 7 * h13 + 3 * h14 + 2 * h15 + 2 * h16 + 4 * h17 + 6 * h18 + 2 * h19 + 1 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1474 would falsify these necessary sign disjuncts. -/
theorem conflict1474 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form689 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form375 x)
    (h10 : form112 x < 0)
    (h11 : 0 < form41 x)
    (h12 : form1044 x ≤ 0)
    (h13 : form1060 x ≤ 0)
    (h14 : form1068 x ≤ 0)
    (h15 : 0 ≤ form1124 x)
    (h16 : form1154 x ≤ 0)
    (h17 : form1167 x ≤ 0)
    (h18 : form1212 x ≤ 0)
    (h19 : 0 ≤ form1234 x)
    (h20 : 0 ≤ form1313 x)
    : False := by
  unfold form1020 form1013 form731 form729 form719 form717 form689 form522 form515 form375 form112 form41 form1044 form1060 form1068 form1124 form1154 form1167 form1212 form1234 form1313 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 12 * h0 + 16 * h1 + 4 * h2 + 4 * h3 + 6 * h4 + 4 * h5 + 3 * h6 + 7 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 7 * h11 + 1 * h12 + 3 * h13 + 2 * h14 + 3 * h15 + 2 * h16 + 1 * h17 + 4 * h18 + 4 * h19 + 2 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1475 would falsify these necessary sign disjuncts. -/
theorem conflict1475 (x : Fin 35 → ℝ)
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
    (h17 : form1060 x ≤ 0)
    (h18 : form1159 x ≤ 0)
    (h19 : 0 ≤ form1327 x)
    (h20 : 0 ≤ form1764 x)
    : False := by
  unfold form1020 form731 form729 form719 form717 form620 form615 form522 form515 form463 form375 form238 form112 form60 form41 form39 form890 form1060 form1159 form1327 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 8 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 4 * h5 + 4 * h6 + 3 * h7 + 3 * h8 + 3 * h9 + 4 * h10 + 4 * h11 + 2 * h12 + 2 * h13 + 9 * h14 + 5 * h15 + 4 * h16 + 2 * h17 + 1 * h18 + 1 * h19 + 6 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1476 would falsify these necessary sign disjuncts. -/
theorem conflict1476 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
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
    (h15 : 0 < form41 x)
    (h16 : form1028 x ≤ 0)
    (h17 : 0 ≤ form1052 x)
    (h18 : form1065 x ≤ 0)
    (h19 : 0 ≤ form1313 x)
    (h20 : form1644 x ≤ 0)
    : False := by
  unfold form1013 form731 form729 form719 form717 form689 form687 form524 form522 form519 form515 form463 form401 form112 form62 form41 form1028 form1052 form1065 form1313 form1644 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 4 * h7 + 5 * h8 + 2 * h9 + 3 * h10 + 3 * h11 + 1 * h12 + 1 * h13 + 2 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 4 * h18 + 1 * h19 + 3 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1477 would falsify these necessary sign disjuncts. -/
theorem conflict1477 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form689 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form519 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form463 x)
    (h10 : form401 x < 0)
    (h11 : 0 < form293 x)
    (h12 : 0 < form238 x)
    (h13 : form112 x < 0)
    (h14 : form62 x < 0)
    (h15 : 0 < form53 x)
    (h16 : 0 < form41 x)
    (h17 : form1060 x ≤ 0)
    (h18 : form1068 x ≤ 0)
    (h19 : 0 ≤ form1376 x)
    (h20 : form1644 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form689 form524 form522 form519 form515 form463 form401 form293 form238 form112 form62 form53 form41 form1060 form1068 form1376 form1644 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 4 * h4 + 2 * h5 + 3 * h6 + 1 * h7 + 3 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 2 * h12 + 3 * h13 + 2 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 1 * h18 + 1 * h19 + 3 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1478 would falsify these necessary sign disjuncts. -/
theorem conflict1478 (x : Fin 35 → ℝ)
    (h0 : form1765 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form689 x)
    (h7 : 0 < form524 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form515 x)
    (h10 : 0 < form463 x)
    (h11 : form401 x < 0)
    (h12 : 0 < form375 x)
    (h13 : 0 < form238 x)
    (h14 : form112 x < 0)
    (h15 : form1060 x ≤ 0)
    (h16 : 0 ≤ form1068 x)
    (h17 : form1108 x ≤ 0)
    (h18 : 0 ≤ form1289 x)
    (h19 : form1497 x ≤ 0)
    (h20 : form1644 x ≤ 0)
    (h21 : 0 ≤ form1764 x)
    : False := by
  unfold form1765 form1013 form731 form729 form719 form717 form689 form524 form522 form515 form463 form401 form375 form238 form112 form1060 form1068 form1108 form1289 form1497 form1644 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 8 * h0 + 2 * h1 + 2 * h2 + 2 * h3 + 3 * h4 + 2 * h5 + 6 * h6 + 15 * h7 + 13 * h8 + 12 * h9 + 5 * h10 + 1 * h11 + 1 * h12 + 7 * h13 + 7 * h14 + 3 * h15 + 1 * h16 + 2 * h17 + 1 * h18 + 1 * h19 + 4 * h20 + 12 * h21
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1479 would falsify these necessary sign disjuncts. -/
theorem conflict1479 (x : Fin 35 → ℝ)
    (h0 : 0 < form1764 x)
    (h1 : 0 < form1441 x)
    (h2 : 0 < form1380 x)
    (h3 : 0 < form1065 x)
    (h4 : 0 < form1013 x)
    (h5 : form807 x < 0)
    (h6 : 0 < form731 x)
    (h7 : 0 < form729 x)
    (h8 : 0 < form719 x)
    (h9 : 0 < form717 x)
    (h10 : 0 < form524 x)
    (h11 : 0 < form522 x)
    (h12 : 0 < form515 x)
    (h13 : 0 < form238 x)
    (h14 : 0 < form41 x)
    (h15 : form1060 x ≤ 0)
    (h16 : form1068 x ≤ 0)
    (h17 : form1159 x ≤ 0)
    (h18 : 0 ≤ form1194 x)
    (h19 : form1212 x ≤ 0)
    (h20 : 0 ≤ form1313 x)
    (h21 : 0 ≤ form1765 x)
    : False := by
  unfold form1764 form1441 form1380 form1065 form1013 form807 form731 form729 form719 form717 form524 form522 form515 form238 form41 form1060 form1068 form1159 form1194 form1212 form1313 form1765 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 3 * h0 + 1 * h1 + 3 * h2 + 2 * h3 + 4 * h4 + 2 * h5 + 4 * h6 + 3 * h7 + 1 * h8 + 3 * h9 + 5 * h10 + 10 * h11 + 2 * h12 + 4 * h13 + 1 * h14 + 3 * h15 + 1 * h16 + 1 * h17 + 3 * h18 + 5 * h19 + 1 * h20 + 2 * h21
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1480 would falsify these necessary sign disjuncts. -/
theorem conflict1480 (x : Fin 35 → ℝ)
    (h0 : 0 < form1764 x)
    (h1 : 0 < form1101 x)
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
    (h13 : 0 < form39 x)
    (h14 : form890 x ≤ 0)
    (h15 : form1044 x ≤ 0)
    (h16 : form1092 x ≤ 0)
    (h17 : form1100 x ≤ 0)
    (h18 : form1204 x ≤ 0)
    (h19 : 0 ≤ form1234 x)
    (h20 : 0 ≤ form1313 x)
    (h21 : 0 ≤ form1765 x)
    : False := by
  unfold form1764 form1101 form731 form729 form719 form717 form689 form687 form522 form401 form238 form112 form41 form39 form890 form1044 form1092 form1100 form1204 form1234 form1313 form1765 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 12 * h1 + 3 * h2 + 3 * h3 + 14 * h4 + 3 * h5 + 9 * h6 + 3 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 6 * h11 + 14 * h12 + 5 * h13 + 12 * h14 + 6 * h15 + 5 * h16 + 1 * h17 + 2 * h18 + 11 * h19 + 3 * h20 + 2 * h21
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1481 would falsify these necessary sign disjuncts. -/
theorem conflict1481 (x : Fin 35 → ℝ)
    (h0 : 0 < form1764 x)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form689 x)
    (h7 : 0 < form524 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form515 x)
    (h10 : 0 < form463 x)
    (h11 : form401 x < 0)
    (h12 : 0 < form375 x)
    (h13 : 0 < form238 x)
    (h14 : form112 x < 0)
    (h15 : form1060 x ≤ 0)
    (h16 : 0 ≤ form1068 x)
    (h17 : form1108 x ≤ 0)
    (h18 : 0 ≤ form1289 x)
    (h19 : form1521 x ≤ 0)
    (h20 : form1644 x ≤ 0)
    (h21 : form1765 x ≤ 0)
    : False := by
  unfold form1764 form1013 form731 form729 form719 form717 form689 form524 form522 form515 form463 form401 form375 form238 form112 form1060 form1068 form1108 form1289 form1521 form1644 form1765 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 12 * h0 + 2 * h1 + 2 * h2 + 2 * h3 + 3 * h4 + 2 * h5 + 6 * h6 + 15 * h7 + 13 * h8 + 12 * h9 + 6 * h10 + 1 * h11 + 1 * h12 + 7 * h13 + 7 * h14 + 3 * h15 + 1 * h16 + 2 * h17 + 1 * h18 + 1 * h19 + 4 * h20 + 8 * h21
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1482 would falsify these necessary sign disjuncts. -/
theorem conflict1482 (x : Fin 35 → ℝ)
    (h0 : form1753 x < 0)
    (h1 : 0 < form1101 x)
    (h2 : form929 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form689 x)
    (h6 : 0 < form615 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form238 x)
    (h9 : form112 x < 0)
    (h10 : 0 < form41 x)
    (h11 : form890 x ≤ 0)
    (h12 : form1092 x ≤ 0)
    (h13 : form1100 x ≤ 0)
    (h14 : 0 ≤ form1376 x)
    (h15 : 0 ≤ form1468 x)
    (h16 : 0 ≤ form1497 x)
    (h17 : 0 ≤ form1550 x)
    (h18 : form1630 x ≤ 0)
    (h19 : form1644 x ≤ 0)
    (h20 : form1752 x ≤ 0)
    (h21 : 0 ≤ form1764 x)
    : False := by
  unfold form1753 form1101 form929 form731 form719 form689 form615 form515 form238 form112 form41 form890 form1092 form1100 form1376 form1468 form1497 form1550 form1630 form1644 form1752 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 4 * h1 + 1 * h2 + 1 * h3 + 3 * h4 + 9 * h5 + 1 * h6 + 17 * h7 + 17 * h8 + 13 * h9 + 8 * h10 + 5 * h11 + 4 * h12 + 1 * h13 + 1 * h14 + 6 * h15 + 1 * h16 + 2 * h17 + 3 * h18 + 2 * h19 + 1 * h20 + 12 * h21
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1483 would falsify these necessary sign disjuncts. -/
theorem conflict1483 (x : Fin 35 → ℝ)
    (h0 : form1752 x < 0)
    (h1 : 0 < form1185 x)
    (h2 : form1020 x < 0)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form689 x)
    (h7 : 0 < form687 x)
    (h8 : 0 < form620 x)
    (h9 : 0 < form615 x)
    (h10 : 0 < form515 x)
    (h11 : 0 < form463 x)
    (h12 : form401 x < 0)
    (h13 : 0 < form375 x)
    (h14 : 0 < form238 x)
    (h15 : form112 x < 0)
    (h16 : form60 x < 0)
    (h17 : 0 < form41 x)
    (h18 : 0 < form39 x)
    (h19 : form890 x ≤ 0)
    (h20 : form1100 x ≤ 0)
    (h21 : 0 ≤ form1764 x)
    : False := by
  unfold form1752 form1185 form1020 form729 form719 form717 form689 form687 form620 form615 form515 form463 form401 form375 form238 form112 form60 form41 form39 form890 form1100 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 4 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 3 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 5 * h10 + 1 * h11 + 2 * h12 + 2 * h13 + 6 * h14 + 6 * h15 + 3 * h16 + 4 * h17 + 3 * h18 + 1 * h19 + 1 * h20 + 4 * h21
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1484 would falsify these necessary sign disjuncts. -/
theorem conflict1484 (x : Fin 35 → ℝ)
    (h0 : form1740 x < 0)
    (h1 : 0 < form1657 x)
    (h2 : 0 < form1656 x)
    (h3 : 0 < form1288 x)
    (h4 : form1020 x < 0)
    (h5 : 0 < form731 x)
    (h6 : 0 < form729 x)
    (h7 : 0 < form620 x)
    (h8 : 0 < form615 x)
    (h9 : 0 < form515 x)
    (h10 : 0 < form463 x)
    (h11 : 0 < form238 x)
    (h12 : 0 < form41 x)
    (h13 : 0 < form39 x)
    (h14 : form890 x ≤ 0)
    (h15 : form1100 x ≤ 0)
    (h16 : 0 ≤ form1497 x)
    (h17 : 0 ≤ form1550 x)
    (h18 : form1630 x ≤ 0)
    (h19 : form1644 x ≤ 0)
    (h20 : form1658 x ≤ 0)
    (h21 : 0 ≤ form1764 x)
    : False := by
  unfold form1740 form1657 form1656 form1288 form1020 form731 form729 form620 form615 form515 form463 form238 form41 form39 form890 form1100 form1497 form1550 form1630 form1644 form1658 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 6 * h0 + 3 * h1 + 1 * h2 + 1 * h3 + 8 * h4 + 5 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 14 * h9 + 3 * h10 + 13 * h11 + 6 * h12 + 6 * h13 + 1 * h14 + 1 * h15 + 2 * h16 + 2 * h17 + 4 * h18 + 5 * h19 + 7 * h20 + 2 * h21
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1485 would falsify these necessary sign disjuncts. -/
theorem conflict1485 (x : Fin 35 → ℝ)
    (h0 : form1740 x < 0)
    (h1 : form1497 x < 0)
    (h2 : 0 < form1185 x)
    (h3 : form1060 x < 0)
    (h4 : form1020 x < 0)
    (h5 : 0 < form731 x)
    (h6 : 0 < form729 x)
    (h7 : 0 < form719 x)
    (h8 : 0 < form717 x)
    (h9 : 0 < form522 x)
    (h10 : 0 < form515 x)
    (h11 : 0 < form463 x)
    (h12 : form401 x < 0)
    (h13 : 0 < form375 x)
    (h14 : 0 < form238 x)
    (h15 : 0 < form129 x)
    (h16 : form112 x < 0)
    (h17 : form60 x < 0)
    (h18 : 0 < form41 x)
    (h19 : 0 < form39 x)
    (h20 : 0 ≤ form1044 x)
    (h21 : form1100 x ≤ 0)
    : False := by
  unfold form1740 form1497 form1185 form1060 form1020 form731 form729 form719 form717 form522 form515 form463 form401 form375 form238 form129 form112 form60 form41 form39 form1044 form1100 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 6 * h0 + 1 * h1 + 1 * h2 + 7 * h3 + 8 * h4 + 5 * h5 + 6 * h6 + 5 * h7 + 6 * h8 + 4 * h9 + 4 * h10 + 3 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 4 * h15 + 7 * h16 + 12 * h17 + 4 * h18 + 5 * h19 + 4 * h20 + 5 * h21
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1486 would falsify these necessary sign disjuncts. -/
theorem conflict1486 (x : Fin 35 → ℝ)
    (h0 : form1740 x < 0)
    (h1 : form1020 x < 0)
    (h2 : form944 x < 0)
    (h3 : form866 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form719 x)
    (h7 : 0 < form717 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form463 x)
    (h10 : 0 < form375 x)
    (h11 : 0 < form238 x)
    (h12 : 0 < form129 x)
    (h13 : 0 < form41 x)
    (h14 : 0 < form39 x)
    (h15 : 0 ≤ form1044 x)
    (h16 : form1100 x ≤ 0)
    (h17 : form1167 x ≤ 0)
    (h18 : form1183 x ≤ 0)
    (h19 : 0 ≤ form1497 x)
    (h20 : form1658 x ≤ 0)
    (h21 : 0 ≤ form1764 x)
    : False := by
  unfold form1740 form1020 form944 form866 form731 form729 form719 form717 form515 form463 form375 form238 form129 form41 form39 form1044 form1100 form1167 form1183 form1497 form1658 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 6 * h0 + 10 * h1 + 5 * h2 + 4 * h3 + 2 * h4 + 2 * h5 + 1 * h6 + 7 * h7 + 3 * h8 + 7 * h9 + 8 * h10 + 9 * h11 + 3 * h12 + 14 * h13 + 9 * h14 + 1 * h15 + 2 * h16 + 7 * h17 + 1 * h18 + 2 * h19 + 1 * h20 + 3 * h21
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1487 would falsify these necessary sign disjuncts. -/
theorem conflict1487 (x : Fin 35 → ℝ)
    (h0 : form1700 x < 0)
    (h1 : form1212 x < 0)
    (h2 : form1020 x < 0)
    (h3 : 0 < form1013 x)
    (h4 : form807 x < 0)
    (h5 : 0 < form731 x)
    (h6 : 0 < form729 x)
    (h7 : 0 < form719 x)
    (h8 : 0 < form717 x)
    (h9 : 0 < form689 x)
    (h10 : 0 < form687 x)
    (h11 : 0 < form522 x)
    (h12 : 0 < form515 x)
    (h13 : 0 < form463 x)
    (h14 : 0 < form375 x)
    (h15 : 0 < form238 x)
    (h16 : form60 x < 0)
    (h17 : form1028 x ≤ 0)
    (h18 : 0 ≤ form1084 x)
    (h19 : form1167 x ≤ 0)
    (h20 : form1226 x ≤ 0)
    (h21 : 0 ≤ form1313 x)
    : False := by
  unfold form1700 form1212 form1020 form1013 form807 form731 form729 form719 form717 form689 form687 form522 form515 form463 form375 form238 form60 form1028 form1084 form1167 form1226 form1313 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 1 * h1 + 6 * h2 + 24 * h3 + 2 * h4 + 7 * h5 + 7 * h6 + 1 * h7 + 7 * h8 + 1 * h9 + 5 * h10 + 18 * h11 + 3 * h12 + 2 * h13 + 2 * h14 + 4 * h15 + 8 * h16 + 1 * h17 + 1 * h18 + 2 * h19 + 6 * h20 + 7 * h21
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1488 would falsify these necessary sign disjuncts. -/
theorem conflict1488 (x : Fin 35 → ℝ)
    (h0 : form1700 x < 0)
    (h1 : form1212 x < 0)
    (h2 : form1020 x < 0)
    (h3 : 0 < form1013 x)
    (h4 : form807 x < 0)
    (h5 : 0 < form731 x)
    (h6 : 0 < form729 x)
    (h7 : 0 < form719 x)
    (h8 : 0 < form717 x)
    (h9 : 0 < form689 x)
    (h10 : 0 < form687 x)
    (h11 : 0 < form522 x)
    (h12 : 0 < form515 x)
    (h13 : 0 < form375 x)
    (h14 : 0 < form238 x)
    (h15 : form60 x < 0)
    (h16 : form1028 x ≤ 0)
    (h17 : 0 ≤ form1084 x)
    (h18 : form1226 x ≤ 0)
    (h19 : form1271 x ≤ 0)
    (h20 : 0 ≤ form1313 x)
    (h21 : 0 ≤ form1384 x)
    : False := by
  unfold form1700 form1212 form1020 form1013 form807 form731 form729 form719 form717 form689 form687 form522 form515 form375 form238 form60 form1028 form1084 form1226 form1271 form1313 form1384 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 2 * h2 + 12 * h3 + 2 * h4 + 3 * h5 + 3 * h6 + 3 * h7 + 3 * h8 + 1 * h9 + 1 * h10 + 8 * h11 + 1 * h12 + 2 * h13 + 2 * h14 + 2 * h15 + 1 * h16 + 1 * h17 + 2 * h18 + 2 * h19 + 3 * h20 + 2 * h21
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1489 would falsify these necessary sign disjuncts. -/
theorem conflict1489 (x : Fin 35 → ℝ)
    (h0 : form1700 x < 0)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : form807 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form719 x)
    (h7 : 0 < form717 x)
    (h8 : 0 < form687 x)
    (h9 : 0 < form522 x)
    (h10 : 0 < form519 x)
    (h11 : 0 < form515 x)
    (h12 : 0 < form238 x)
    (h13 : form60 x < 0)
    (h14 : form1060 x ≤ 0)
    (h15 : form1100 x ≤ 0)
    (h16 : form1159 x ≤ 0)
    (h17 : 0 ≤ form1194 x)
    (h18 : form1226 x ≤ 0)
    (h19 : form1228 x ≤ 0)
    (h20 : 0 ≤ form1313 x)
    (h21 : 0 ≤ form1607 x)
    : False := by
  unfold form1700 form1020 form1013 form807 form731 form729 form719 form717 form687 form522 form519 form515 form238 form60 form1060 form1100 form1159 form1194 form1226 form1228 form1313 form1607 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 6 * h1 + 16 * h2 + 2 * h3 + 7 * h4 + 7 * h5 + 1 * h6 + 7 * h7 + 6 * h8 + 14 * h9 + 2 * h10 + 2 * h11 + 1 * h12 + 11 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 3 * h17 + 3 * h18 + 1 * h19 + 4 * h20 + 1 * h21
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1490 would falsify these necessary sign disjuncts. -/
theorem conflict1490 (x : Fin 35 → ℝ)
    (h0 : form1700 x < 0)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : form807 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form719 x)
    (h7 : 0 < form717 x)
    (h8 : 0 < form687 x)
    (h9 : 0 < form522 x)
    (h10 : 0 < form519 x)
    (h11 : 0 < form515 x)
    (h12 : 0 < form238 x)
    (h13 : form60 x < 0)
    (h14 : form1060 x ≤ 0)
    (h15 : form1100 x ≤ 0)
    (h16 : form1159 x ≤ 0)
    (h17 : 0 ≤ form1194 x)
    (h18 : form1226 x ≤ 0)
    (h19 : form1228 x ≤ 0)
    (h20 : 0 ≤ form1313 x)
    (h21 : 0 ≤ form1631 x)
    : False := by
  unfold form1700 form1020 form1013 form807 form731 form729 form719 form717 form687 form522 form519 form515 form238 form60 form1060 form1100 form1159 form1194 form1226 form1228 form1313 form1631 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 6 * h1 + 16 * h2 + 2 * h3 + 6 * h4 + 6 * h5 + 1 * h6 + 6 * h7 + 5 * h8 + 13 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 10 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 2 * h17 + 3 * h18 + 1 * h19 + 4 * h20 + 1 * h21
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1491 would falsify these necessary sign disjuncts. -/
theorem conflict1491 (x : Fin 35 → ℝ)
    (h0 : 0 < form1644 x)
    (h1 : form1109 x < 0)
    (h2 : form1062 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form504 x)
    (h9 : 0 < form463 x)
    (h10 : 0 < form375 x)
    (h11 : 0 < form238 x)
    (h12 : 0 < form129 x)
    (h13 : form112 x < 0)
    (h14 : 0 < form41 x)
    (h15 : form890 x ≤ 0)
    (h16 : 0 ≤ form1060 x)
    (h17 : 0 ≤ form1108 x)
    (h18 : form1167 x ≤ 0)
    (h19 : form1178 x ≤ 0)
    (h20 : 0 ≤ form1497 x)
    (h21 : 0 ≤ form1764 x)
    : False := by
  unfold form1644 form1109 form1062 form731 form729 form719 form717 form515 form504 form463 form375 form238 form129 form112 form41 form890 form1060 form1108 form1167 form1178 form1497 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 2 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 3 * h9 + 3 * h10 + 2 * h11 + 2 * h12 + 3 * h13 + 4 * h14 + 2 * h15 + 2 * h16 + 1 * h17 + 3 * h18 + 1 * h19 + 1 * h20 + 3 * h21
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1492 would falsify these necessary sign disjuncts. -/
theorem conflict1492 (x : Fin 35 → ℝ)
    (h0 : 0 < form1468 x)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form689 x)
    (h6 : 0 < form687 x)
    (h7 : 0 < form524 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form515 x)
    (h10 : form401 x < 0)
    (h11 : 0 < form375 x)
    (h12 : 0 < form238 x)
    (h13 : form112 x < 0)
    (h14 : form62 x < 0)
    (h15 : 0 < form41 x)
    (h16 : 0 < form6 x)
    (h17 : form1100 x ≤ 0)
    (h18 : form1183 x ≤ 0)
    (h19 : 0 ≤ form1313 x)
    (h20 : 0 ≤ form1584 x)
    (h21 : form1644 x ≤ 0)
    : False := by
  unfold form1468 form1013 form731 form729 form717 form689 form687 form524 form522 form515 form401 form375 form238 form112 form62 form41 form6 form1100 form1183 form1313 form1584 form1644 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 6 * h1 + 2 * h2 + 2 * h3 + 2 * h4 + 6 * h5 + 2 * h6 + 2 * h7 + 5 * h8 + 6 * h9 + 3 * h10 + 2 * h11 + 6 * h12 + 1 * h13 + 4 * h14 + 2 * h15 + 2 * h16 + 2 * h17 + 2 * h18 + 2 * h19 + 2 * h20 + 5 * h21
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1493 would falsify these necessary sign disjuncts. -/
theorem conflict1493 (x : Fin 35 → ℝ)
    (h0 : form1442 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form689 x)
    (h7 : 0 < form687 x)
    (h8 : 0 < form524 x)
    (h9 : 0 < form522 x)
    (h10 : 0 < form515 x)
    (h11 : 0 < form463 x)
    (h12 : form401 x < 0)
    (h13 : 0 < form375 x)
    (h14 : 0 < form238 x)
    (h15 : form112 x < 0)
    (h16 : form62 x < 0)
    (h17 : 0 ≤ form1092 x)
    (h18 : form1100 x ≤ 0)
    (h19 : 0 ≤ form1289 x)
    (h20 : 0 ≤ form1313 x)
    (h21 : form1644 x ≤ 0)
    : False := by
  unfold form1442 form1013 form731 form729 form719 form717 form689 form687 form524 form522 form515 form463 form401 form375 form238 form112 form62 form1092 form1100 form1289 form1313 form1644 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 6 * h1 + 5 * h2 + 5 * h3 + 5 * h4 + 5 * h5 + 18 * h6 + 7 * h7 + 2 * h8 + 6 * h9 + 14 * h10 + 1 * h11 + 3 * h12 + 2 * h13 + 15 * h14 + 7 * h15 + 6 * h16 + 1 * h17 + 3 * h18 + 2 * h19 + 1 * h20 + 10 * h21
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1494 would falsify these necessary sign disjuncts. -/
theorem conflict1494 (x : Fin 35 → ℝ)
    (h0 : form1442 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form689 x)
    (h7 : 0 < form687 x)
    (h8 : 0 < form524 x)
    (h9 : 0 < form522 x)
    (h10 : 0 < form515 x)
    (h11 : 0 < form463 x)
    (h12 : form401 x < 0)
    (h13 : 0 < form375 x)
    (h14 : 0 < form238 x)
    (h15 : form112 x < 0)
    (h16 : form62 x < 0)
    (h17 : 0 ≤ form1092 x)
    (h18 : form1100 x ≤ 0)
    (h19 : 0 ≤ form1313 x)
    (h20 : 0 ≤ form1376 x)
    (h21 : form1644 x ≤ 0)
    : False := by
  unfold form1442 form1013 form731 form729 form719 form717 form689 form687 form524 form522 form515 form463 form401 form375 form238 form112 form62 form1092 form1100 form1313 form1376 form1644 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 5 * h2 + 5 * h3 + 5 * h4 + 5 * h5 + 18 * h6 + 7 * h7 + 2 * h8 + 4 * h9 + 14 * h10 + 1 * h11 + 3 * h12 + 2 * h13 + 15 * h14 + 7 * h15 + 6 * h16 + 1 * h17 + 3 * h18 + 1 * h19 + 2 * h20 + 10 * h21
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1495 would falsify these necessary sign disjuncts. -/
theorem conflict1495 (x : Fin 35 → ℝ)
    (h0 : form1344 x < 0)
    (h1 : form1109 x < 0)
    (h2 : 0 < form976 x)
    (h3 : form939 x < 0)
    (h4 : 0 < form866 x)
    (h5 : 0 < form731 x)
    (h6 : 0 < form729 x)
    (h7 : 0 < form523 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form515 x)
    (h10 : 0 < form510 x)
    (h11 : 0 < form504 x)
    (h12 : form401 x < 0)
    (h13 : form112 x < 0)
    (h14 : form1060 x ≤ 0)
    (h15 : form1068 x ≤ 0)
    (h16 : 0 ≤ form1108 x)
    (h17 : form1226 x ≤ 0)
    (h18 : 0 ≤ form1313 x)
    (h19 : 0 ≤ form1468 x)
    (h20 : 0 ≤ form1584 x)
    (h21 : form1644 x ≤ 0)
    : False := by
  unfold form1344 form1109 form976 form939 form866 form731 form729 form523 form522 form515 form510 form504 form401 form112 form1060 form1068 form1108 form1226 form1313 form1468 form1584 form1644 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 4 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 2 * h13 + 3 * h14 + 1 * h15 + 2 * h16 + 1 * h17 + 1 * h18 + 1 * h19 + 2 * h20 + 1 * h21
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1496 would falsify these necessary sign disjuncts. -/
theorem conflict1496 (x : Fin 35 → ℝ)
    (h0 : form1344 x < 0)
    (h1 : form1077 x < 0)
    (h2 : 0 < form1029 x)
    (h3 : form1020 x < 0)
    (h4 : 0 < form1013 x)
    (h5 : form892 x < 0)
    (h6 : 0 < form731 x)
    (h7 : 0 < form729 x)
    (h8 : 0 < form719 x)
    (h9 : 0 < form717 x)
    (h10 : 0 < form689 x)
    (h11 : 0 < form522 x)
    (h12 : 0 < form515 x)
    (h13 : 0 < form504 x)
    (h14 : 0 < form238 x)
    (h15 : 0 < form41 x)
    (h16 : form1060 x ≤ 0)
    (h17 : form1212 x ≤ 0)
    (h18 : 0 ≤ form1234 x)
    (h19 : 0 ≤ form1313 x)
    (h20 : 0 ≤ form1384 x)
    (h21 : form1740 x ≤ 0)
    : False := by
  unfold form1344 form1077 form1029 form1020 form1013 form892 form731 form729 form719 form717 form689 form522 form515 form504 form238 form41 form1060 form1212 form1234 form1313 form1384 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 18 * h3 + 20 * h4 + 2 * h5 + 2 * h6 + 2 * h7 + 7 * h8 + 2 * h9 + 5 * h10 + 5 * h11 + 4 * h12 + 1 * h13 + 3 * h14 + 9 * h15 + 2 * h16 + 4 * h17 + 4 * h18 + 2 * h19 + 1 * h20 + 5 * h21
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1497 would falsify these necessary sign disjuncts. -/
theorem conflict1497 (x : Fin 35 → ℝ)
    (h0 : form1344 x < 0)
    (h1 : 0 < form1029 x)
    (h2 : form1020 x < 0)
    (h3 : 0 < form1013 x)
    (h4 : form892 x < 0)
    (h5 : 0 < form731 x)
    (h6 : 0 < form729 x)
    (h7 : 0 < form719 x)
    (h8 : 0 < form717 x)
    (h9 : 0 < form689 x)
    (h10 : 0 < form522 x)
    (h11 : 0 < form515 x)
    (h12 : 0 < form238 x)
    (h13 : 0 < form41 x)
    (h14 : form1028 x ≤ 0)
    (h15 : form1060 x ≤ 0)
    (h16 : form1212 x ≤ 0)
    (h17 : 0 ≤ form1234 x)
    (h18 : 0 ≤ form1313 x)
    (h19 : 0 ≤ form1384 x)
    (h20 : 0 ≤ form1606 x)
    (h21 : form1740 x ≤ 0)
    : False := by
  unfold form1344 form1029 form1020 form1013 form892 form731 form729 form719 form717 form689 form522 form515 form238 form41 form1028 form1060 form1212 form1234 form1313 form1384 form1606 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 8 * h2 + 10 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 4 * h7 + 1 * h8 + 3 * h9 + 3 * h10 + 3 * h11 + 2 * h12 + 4 * h13 + 1 * h14 + 1 * h15 + 2 * h16 + 1 * h17 + 1 * h18 + 1 * h19 + 1 * h20 + 3 * h21
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1498 would falsify these necessary sign disjuncts. -/
theorem conflict1498 (x : Fin 35 → ℝ)
    (h0 : 0 < form1288 x)
    (h1 : 0 < form1209 x)
    (h2 : form1191 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form689 x)
    (h8 : 0 < form524 x)
    (h9 : 0 < form515 x)
    (h10 : form401 x < 0)
    (h11 : 0 < form375 x)
    (h12 : 0 < form238 x)
    (h13 : form112 x < 0)
    (h14 : form60 x < 0)
    (h15 : 0 < form41 x)
    (h16 : 0 < form36 x)
    (h17 : 0 ≤ form1060 x)
    (h18 : form1068 x ≤ 0)
    (h19 : 0 ≤ form1116 x)
    (h20 : form1497 x ≤ 0)
    (h21 : 0 ≤ form1764 x)
    : False := by
  unfold form1288 form1209 form1191 form731 form729 form719 form717 form689 form524 form515 form401 form375 form238 form112 form60 form41 form36 form1060 form1068 form1116 form1497 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 5 * h2 + 2 * h3 + 4 * h4 + 6 * h5 + 2 * h6 + 11 * h7 + 4 * h8 + 5 * h9 + 3 * h10 + 1 * h11 + 9 * h12 + 12 * h13 + 2 * h14 + 3 * h15 + 1 * h16 + 1 * h17 + 4 * h18 + 3 * h19 + 2 * h20 + 4 * h21
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1499 would falsify these necessary sign disjuncts. -/
theorem conflict1499 (x : Fin 35 → ℝ)
    (h0 : 0 < form1185 x)
    (h1 : form1061 x < 0)
    (h2 : form1020 x < 0)
    (h3 : 0 < form1013 x)
    (h4 : form892 x < 0)
    (h5 : 0 < form731 x)
    (h6 : 0 < form729 x)
    (h7 : 0 < form717 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form519 x)
    (h10 : 0 < form515 x)
    (h11 : 0 < form504 x)
    (h12 : 0 < form463 x)
    (h13 : form401 x < 0)
    (h14 : 0 < form375 x)
    (h15 : 0 < form238 x)
    (h16 : form78 x < 0)
    (h17 : 0 < form41 x)
    (h18 : form1084 x ≤ 0)
    (h19 : 0 ≤ form1124 x)
    (h20 : 0 ≤ form1186 x)
    (h21 : form1212 x ≤ 0)
    : False := by
  unfold form1185 form1061 form1020 form1013 form892 form731 form729 form717 form522 form519 form515 form504 form463 form401 form375 form238 form78 form41 form1084 form1124 form1186 form1212 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 22 * h2 + 26 * h3 + 2 * h4 + 1 * h5 + 2 * h6 + 2 * h7 + 18 * h8 + 8 * h9 + 6 * h10 + 2 * h11 + 10 * h12 + 4 * h13 + 2 * h14 + 2 * h15 + 2 * h16 + 13 * h17 + 4 * h18 + 2 * h19 + 1 * h20 + 4 * h21
  exact (lt_irrefl _ impossible)

#print axioms conflict1499
end E827Upper.Hard34352390144
