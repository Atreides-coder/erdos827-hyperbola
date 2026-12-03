module

public import Proof.HardForms34352390144
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace E827Upper.Hard34352390144
set_option maxHeartbeats 0
set_option maxRecDepth 20000

/-- Falsifying clause 1200 would falsify these necessary sign disjuncts. -/
theorem conflict1200 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form689 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form515 x)
    (h6 : form401 x < 0)
    (h7 : form112 x < 0)
    (h8 : 0 < form41 x)
    (h9 : 0 ≤ form1044 x)
    (h10 : form1092 x ≤ 0)
    (h11 : form1100 x ≤ 0)
    (h12 : 0 ≤ form1178 x)
    (h13 : 0 ≤ form1210 x)
    (h14 : form1212 x ≤ 0)
    (h15 : 0 ≤ form1234 x)
    (h16 : 0 ≤ form1757 x)
    (h17 : 0 ≤ form1764 x)
    : False := by
  unfold form1020 form1013 form719 form689 form522 form515 form401 form112 form41 form1044 form1092 form1100 form1178 form1210 form1212 form1234 form1757 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 6 * h1 + 3 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 3 * h7 + 4 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 3 * h14 + 2 * h15 + 2 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1201 would falsify these necessary sign disjuncts. -/
theorem conflict1201 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : form939 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form689 x)
    (h7 : 0 < form687 x)
    (h8 : 0 < form515 x)
    (h9 : form401 x < 0)
    (h10 : 0 < form238 x)
    (h11 : form112 x < 0)
    (h12 : form62 x < 0)
    (h13 : form60 x < 0)
    (h14 : 0 < form41 x)
    (h15 : 0 < form39 x)
    (h16 : 0 ≤ form1092 x)
    (h17 : 0 ≤ form1327 x)
    : False := by
  unfold form1020 form939 form731 form729 form719 form717 form689 form687 form515 form401 form238 form112 form62 form60 form41 form39 form1092 form1327 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 3 * h6 + 3 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 2 * h13 + 2 * h14 + 2 * h15 + 1 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1202 would falsify these necessary sign disjuncts. -/
theorem conflict1202 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : form892 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form689 x)
    (h7 : 0 < form515 x)
    (h8 : form401 x < 0)
    (h9 : 0 < form238 x)
    (h10 : 0 < form164 x)
    (h11 : form112 x < 0)
    (h12 : form78 x < 0)
    (h13 : form60 x < 0)
    (h14 : 0 < form53 x)
    (h15 : form1100 x ≤ 0)
    (h16 : 0 ≤ form1376 x)
    (h17 : form1740 x ≤ 0)
    : False := by
  unfold form1020 form892 form731 form729 form719 form717 form689 form515 form401 form238 form164 form112 form78 form60 form53 form1100 form1376 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1203 would falsify these necessary sign disjuncts. -/
theorem conflict1203 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form689 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form463 x)
    (h8 : 0 < form238 x)
    (h9 : 0 < form129 x)
    (h10 : form112 x < 0)
    (h11 : 0 < form41 x)
    (h12 : 0 < form39 x)
    (h13 : form1060 x ≤ 0)
    (h14 : 0 ≤ form1092 x)
    (h15 : form1100 x ≤ 0)
    (h16 : form1188 x ≤ 0)
    (h17 : form1740 x ≤ 0)
    : False := by
  unfold form1020 form731 form729 form719 form717 form689 form515 form463 form238 form129 form112 form41 form39 form1060 form1092 form1100 form1188 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1204 would falsify these necessary sign disjuncts. -/
theorem conflict1204 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form620 x)
    (h2 : 0 < form615 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form515 x)
    (h5 : 0 < form463 x)
    (h6 : 0 < form375 x)
    (h7 : 0 < form238 x)
    (h8 : form112 x < 0)
    (h9 : form60 x < 0)
    (h10 : 0 < form41 x)
    (h11 : 0 < form39 x)
    (h12 : form890 x ≤ 0)
    (h13 : form1159 x ≤ 0)
    (h14 : 0 ≤ form1497 x)
    (h15 : 0 ≤ form1542 x)
    (h16 : form1630 x ≤ 0)
    (h17 : 0 ≤ form1764 x)
    : False := by
  unfold form1020 form620 form615 form522 form515 form463 form375 form238 form112 form60 form41 form39 form890 form1159 form1497 form1542 form1630 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 3 * h4 + 2 * h5 + 2 * h6 + 4 * h7 + 1 * h8 + 1 * h9 + 5 * h10 + 3 * h11 + 2 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 4 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1205 would falsify these necessary sign disjuncts. -/
theorem conflict1205 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : form939 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form689 x)
    (h7 : 0 < form687 x)
    (h8 : 0 < form524 x)
    (h9 : 0 < form522 x)
    (h10 : 0 < form463 x)
    (h11 : form401 x < 0)
    (h12 : form62 x < 0)
    (h13 : form60 x < 0)
    (h14 : 0 < form41 x)
    (h15 : 0 ≤ form1084 x)
    (h16 : form1212 x ≤ 0)
    (h17 : 0 ≤ form1327 x)
    : False := by
  unfold form1013 form939 form731 form729 form719 form717 form689 form687 form524 form522 form463 form401 form62 form60 form41 form1084 form1212 form1327 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 3 * h7 + 2 * h8 + 3 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1206 would falsify these necessary sign disjuncts. -/
theorem conflict1206 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : form939 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form689 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form463 x)
    (h9 : form401 x < 0)
    (h10 : 0 < form238 x)
    (h11 : form112 x < 0)
    (h12 : form62 x < 0)
    (h13 : 0 ≤ form1092 x)
    (h14 : form1100 x ≤ 0)
    (h15 : form1191 x ≤ 0)
    (h16 : 0 ≤ form1313 x)
    (h17 : 0 ≤ form1584 x)
    : False := by
  unfold form1013 form939 form731 form729 form717 form689 form524 form522 form463 form401 form238 form112 form62 form1092 form1100 form1191 form1313 form1584 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 2 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 2 * h15 + 1 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1207 would falsify these necessary sign disjuncts. -/
theorem conflict1207 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : form939 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form463 x)
    (h9 : form401 x < 0)
    (h10 : form112 x < 0)
    (h11 : form62 x < 0)
    (h12 : form1060 x ≤ 0)
    (h13 : 0 ≤ form1084 x)
    (h14 : form1100 x ≤ 0)
    (h15 : 0 ≤ form1313 x)
    (h16 : 0 ≤ form1584 x)
    (h17 : form1644 x ≤ 0)
    : False := by
  unfold form1013 form939 form731 form729 form717 form524 form522 form515 form463 form401 form112 form62 form1060 form1084 form1100 form1313 form1584 form1644 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 4 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 2 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1208 would falsify these necessary sign disjuncts. -/
theorem conflict1208 (x : Fin 35 → ℝ)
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
    (h13 : 0 ≤ form1044 x)
    (h14 : form1100 x ≤ 0)
    (h15 : form1212 x ≤ 0)
    (h16 : 0 ≤ form1313 x)
    (h17 : 0 ≤ form1765 x)
    : False := by
  unfold form1013 form731 form729 form719 form717 form689 form687 form524 form522 form515 form463 form401 form238 form1044 form1100 form1212 form1313 form1765 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 3 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 2 * h12 + 1 * h13 + 1 * h14 + 3 * h15 + 1 * h16 + 2 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1209 would falsify these necessary sign disjuncts. -/
theorem conflict1209 (x : Fin 35 → ℝ)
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
    (h13 : 0 < form41 x)
    (h14 : 0 ≤ form1092 x)
    (h15 : form1100 x ≤ 0)
    (h16 : 0 ≤ form1210 x)
    (h17 : form1292 x ≤ 0)
    : False := by
  unfold form1013 form731 form729 form719 form717 form689 form687 form522 form515 form463 form401 form238 form112 form41 form1092 form1100 form1210 form1292 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 2 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 2 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1210 would falsify these necessary sign disjuncts. -/
theorem conflict1210 (x : Fin 35 → ℝ)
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
    (h11 : form112 x < 0)
    (h12 : 0 < form41 x)
    (h13 : form1028 x ≤ 0)
    (h14 : 0 ≤ form1084 x)
    (h15 : form1212 x ≤ 0)
    (h16 : 0 ≤ form1313 x)
    (h17 : 0 ≤ form1757 x)
    : False := by
  unfold form1013 form731 form729 form719 form717 form689 form687 form522 form515 form463 form401 form112 form41 form1028 form1084 form1212 form1313 form1757 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 3 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 2 * h15 + 1 * h16 + 2 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1211 would falsify these necessary sign disjuncts. -/
theorem conflict1211 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form689 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form238 x)
    (h10 : form112 x < 0)
    (h11 : form62 x < 0)
    (h12 : form1060 x ≤ 0)
    (h13 : 0 ≤ form1084 x)
    (h14 : form1100 x ≤ 0)
    (h15 : form1257 x ≤ 0)
    (h16 : 0 ≤ form1313 x)
    (h17 : form1644 x ≤ 0)
    : False := by
  unfold form1013 form731 form729 form719 form717 form689 form524 form522 form515 form238 form112 form62 form1060 form1084 form1100 form1257 form1313 form1644 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 2 * h2 + 2 * h3 + 2 * h4 + 3 * h5 + 2 * h6 + 4 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 3 * h11 + 2 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 3 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1212 would falsify these necessary sign disjuncts. -/
theorem conflict1212 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form689 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form515 x)
    (h8 : form401 x < 0)
    (h9 : 0 < form238 x)
    (h10 : form112 x < 0)
    (h11 : form62 x < 0)
    (h12 : form1060 x ≤ 0)
    (h13 : 0 ≤ form1084 x)
    (h14 : form1100 x ≤ 0)
    (h15 : 0 ≤ form1313 x)
    (h16 : form1644 x ≤ 0)
    (h17 : 0 ≤ form1757 x)
    : False := by
  unfold form1013 form731 form729 form719 form717 form689 form522 form515 form401 form238 form112 form62 form1060 form1084 form1100 form1313 form1644 form1757 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 2 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 2 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1213 would falsify these necessary sign disjuncts. -/
theorem conflict1213 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form689 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form515 x)
    (h8 : form401 x < 0)
    (h9 : 0 < form238 x)
    (h10 : form112 x < 0)
    (h11 : form62 x < 0)
    (h12 : form1060 x ≤ 0)
    (h13 : 0 ≤ form1084 x)
    (h14 : form1100 x ≤ 0)
    (h15 : 0 ≤ form1313 x)
    (h16 : form1644 x ≤ 0)
    (h17 : 0 ≤ form1765 x)
    : False := by
  unfold form1013 form731 form729 form719 form717 form689 form522 form515 form401 form238 form112 form62 form1060 form1084 form1100 form1313 form1644 form1765 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 2 * h6 + 2 * h7 + 1 * h8 + 2 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 2 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1214 would falsify these necessary sign disjuncts. -/
theorem conflict1214 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form689 x)
    (h6 : 0 < form522 x)
    (h7 : form401 x < 0)
    (h8 : 0 < form205 x)
    (h9 : 0 < form130 x)
    (h10 : form112 x < 0)
    (h11 : 0 < form41 x)
    (h12 : 0 ≤ form1092 x)
    (h13 : form1100 x ≤ 0)
    (h14 : 0 ≤ form1210 x)
    (h15 : form1212 x ≤ 0)
    (h16 : 0 ≤ form1234 x)
    (h17 : 0 ≤ form1765 x)
    : False := by
  unfold form1013 form731 form729 form719 form717 form689 form522 form401 form205 form130 form112 form41 form1092 form1100 form1210 form1212 form1234 form1765 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 2 * h15 + 1 * h16 + 2 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1215 would falsify these necessary sign disjuncts. -/
theorem conflict1215 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form519 x)
    (h8 : 0 < form175 x)
    (h9 : form112 x < 0)
    (h10 : form62 x < 0)
    (h11 : 0 < form41 x)
    (h12 : form1065 x ≤ 0)
    (h13 : 0 ≤ form1124 x)
    (h14 : form1191 x ≤ 0)
    (h15 : 0 ≤ form1351 x)
    (h16 : 0 ≤ form1442 x)
    (h17 : form1497 x ≤ 0)
    : False := by
  unfold form1013 form731 form729 form719 form717 form524 form522 form519 form175 form112 form62 form41 form1065 form1124 form1191 form1351 form1442 form1497 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 2 * h2 + 4 * h3 + 2 * h4 + 12 * h5 + 4 * h6 + 2 * h7 + 6 * h8 + 1 * h9 + 6 * h10 + 3 * h11 + 7 * h12 + 7 * h13 + 3 * h14 + 1 * h15 + 2 * h16 + 3 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1216 would falsify these necessary sign disjuncts. -/
theorem conflict1216 (x : Fin 35 → ℝ)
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
    (h12 : form1028 x ≤ 0)
    (h13 : form1084 x ≤ 0)
    (h14 : 0 ≤ form1124 x)
    (h15 : 0 ≤ form1313 x)
    (h16 : form1644 x ≤ 0)
    (h17 : form1692 x ≤ 0)
    : False := by
  unfold form1013 form731 form729 form717 form689 form687 form524 form522 form515 form401 form238 form41 form1028 form1084 form1124 form1313 form1644 form1692 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 3 * h7 + 3 * h8 + 1 * h9 + 3 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 2 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1217 would falsify these necessary sign disjuncts. -/
theorem conflict1217 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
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
    (h11 : 0 < form41 x)
    (h12 : form1084 x ≤ 0)
    (h13 : 0 ≤ form1124 x)
    (h14 : form1183 x ≤ 0)
    (h15 : 0 ≤ form1313 x)
    (h16 : 0 ≤ form1442 x)
    (h17 : form1644 x ≤ 0)
    : False := by
  unfold form1013 form719 form689 form524 form522 form519 form515 form463 form401 form375 form238 form41 form1084 form1124 form1183 form1313 form1442 form1644 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 1 * h1 + 4 * h2 + 4 * h3 + 6 * h4 + 2 * h5 + 7 * h6 + 2 * h7 + 2 * h8 + 1 * h9 + 6 * h10 + 3 * h11 + 5 * h12 + 4 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 2 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1218 would falsify these necessary sign disjuncts. -/
theorem conflict1218 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : 0 < form719 x)
    (h2 : 0 < form689 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form463 x)
    (h7 : form401 x < 0)
    (h8 : 0 < form238 x)
    (h9 : form60 x < 0)
    (h10 : 0 < form41 x)
    (h11 : form1028 x ≤ 0)
    (h12 : form1084 x ≤ 0)
    (h13 : 0 ≤ form1124 x)
    (h14 : 0 ≤ form1313 x)
    (h15 : 0 ≤ form1418 x)
    (h16 : form1584 x ≤ 0)
    (h17 : form1636 x ≤ 0)
    : False := by
  unfold form1013 form719 form689 form524 form522 form515 form463 form401 form238 form60 form41 form1028 form1084 form1124 form1313 form1418 form1584 form1636 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 2 * h1 + 3 * h2 + 2 * h3 + 3 * h4 + 4 * h5 + 1 * h6 + 1 * h7 + 4 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 4 * h12 + 4 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1219 would falsify these necessary sign disjuncts. -/
theorem conflict1219 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : 0 < form719 x)
    (h2 : 0 < form689 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form463 x)
    (h7 : form401 x < 0)
    (h8 : 0 < form238 x)
    (h9 : 0 < form41 x)
    (h10 : form1028 x ≤ 0)
    (h11 : form1084 x ≤ 0)
    (h12 : 0 ≤ form1124 x)
    (h13 : 0 ≤ form1313 x)
    (h14 : 0 ≤ form1418 x)
    (h15 : form1584 x ≤ 0)
    (h16 : form1644 x ≤ 0)
    (h17 : form1692 x ≤ 0)
    : False := by
  unfold form1013 form719 form689 form524 form522 form515 form463 form401 form238 form41 form1028 form1084 form1124 form1313 form1418 form1584 form1644 form1692 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 1 * h1 + 3 * h2 + 2 * h3 + 3 * h4 + 4 * h5 + 1 * h6 + 1 * h7 + 4 * h8 + 2 * h9 + 1 * h10 + 3 * h11 + 3 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1220 would falsify these necessary sign disjuncts. -/
theorem conflict1220 (x : Fin 35 → ℝ)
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
    (h14 : form1060 x ≤ 0)
    (h15 : form1210 x ≤ 0)
    (h16 : 0 ≤ form1289 x)
    (h17 : form1644 x ≤ 0)
    : False := by
  unfold form939 form719 form689 form524 form522 form519 form515 form463 form401 form375 form238 form175 form112 form62 form1060 form1210 form1289 form1644 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 2 * h2 + 4 * h3 + 6 * h4 + 4 * h5 + 3 * h6 + 3 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 2 * h13 + 2 * h14 + 1 * h15 + 1 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1221 would falsify these necessary sign disjuncts. -/
theorem conflict1221 (x : Fin 35 → ℝ)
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
    (h11 : 0 < form375 x)
    (h12 : 0 < form238 x)
    (h13 : form112 x < 0)
    (h14 : form62 x < 0)
    (h15 : form60 x < 0)
    (h16 : 0 < form41 x)
    (h17 : form1113 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form689 form687 form524 form522 form519 form515 form463 form375 form238 form112 form62 form60 form41 form1113 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 2 * h14 + 1 * h15 + 1 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1222 would falsify these necessary sign disjuncts. -/
theorem conflict1222 (x : Fin 35 → ℝ)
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
    (h11 : 0 < form129 x)
    (h12 : form112 x < 0)
    (h13 : form62 x < 0)
    (h14 : form60 x < 0)
    (h15 : 0 < form41 x)
    (h16 : 0 < form39 x)
    (h17 : form1164 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form689 form687 form524 form522 form519 form515 form463 form129 form112 form62 form60 form41 form39 form1164 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1223 would falsify these necessary sign disjuncts. -/
theorem conflict1223 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form689 x)
    (h5 : 0 < form687 x)
    (h6 : 0 < form515 x)
    (h7 : form401 x < 0)
    (h8 : 0 < form238 x)
    (h9 : 0 < form175 x)
    (h10 : form112 x < 0)
    (h11 : 0 < form18 x)
    (h12 : 0 ≤ form1020 x)
    (h13 : form1028 x ≤ 0)
    (h14 : 0 ≤ form1092 x)
    (h15 : form1212 x ≤ 0)
    (h16 : 0 ≤ form1313 x)
    (h17 : 0 ≤ form1765 x)
    : False := by
  unfold form731 form729 form719 form717 form689 form687 form515 form401 form238 form175 form112 form18 form1020 form1028 form1092 form1212 form1313 form1765 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 3 * h4 + 1 * h5 + 3 * h6 + 1 * h7 + 5 * h8 + 1 * h9 + 2 * h10 + 2 * h11 + 2 * h12 + 1 * h13 + 2 * h14 + 2 * h15 + 1 * h16 + 3 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1224 would falsify these necessary sign disjuncts. -/
theorem conflict1224 (x : Fin 35 → ℝ)
    (h0 : 0 < form1764 x)
    (h1 : 0 < form1065 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form129 x)
    (h10 : form60 x < 0)
    (h11 : 0 < form41 x)
    (h12 : form1060 x ≤ 0)
    (h13 : form1068 x ≤ 0)
    (h14 : form1159 x ≤ 0)
    (h15 : 0 ≤ form1194 x)
    (h16 : form1212 x ≤ 0)
    (h17 : 0 ≤ form1631 x)
    (h18 : form1765 x ≤ 0)
    : False := by
  unfold form1764 form1065 form731 form729 form719 form717 form524 form522 form515 form129 form60 form41 form1060 form1068 form1159 form1194 form1212 form1631 form1765 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 3 * h2 + 3 * h3 + 1 * h4 + 3 * h5 + 3 * h6 + 5 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 3 * h12 + 1 * h13 + 1 * h14 + 2 * h15 + 1 * h16 + 1 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1225 would falsify these necessary sign disjuncts. -/
theorem conflict1225 (x : Fin 35 → ℝ)
    (h0 : 0 < form1764 x)
    (h1 : form1060 x < 0)
    (h2 : form995 x < 0)
    (h3 : form879 x < 0)
    (h4 : form793 x < 0)
    (h5 : 0 < form731 x)
    (h6 : 0 < form729 x)
    (h7 : 0 < form719 x)
    (h8 : 0 < form717 x)
    (h9 : 0 < form522 x)
    (h10 : 0 < form515 x)
    (h11 : form60 x < 0)
    (h12 : form1044 x ≤ 0)
    (h13 : 0 ≤ form1065 x)
    (h14 : form1100 x ≤ 0)
    (h15 : 0 ≤ form1194 x)
    (h16 : 0 ≤ form1375 x)
    (h17 : form1637 x ≤ 0)
    (h18 : 0 ≤ form1765 x)
    : False := by
  unfold form1764 form1060 form995 form879 form793 form731 form729 form719 form717 form522 form515 form60 form1044 form1065 form1100 form1194 form1375 form1637 form1765 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 7 * h1 + 1 * h2 + 1 * h3 + 6 * h4 + 7 * h5 + 7 * h6 + 1 * h7 + 7 * h8 + 9 * h9 + 1 * h10 + 5 * h11 + 2 * h12 + 5 * h13 + 1 * h14 + 6 * h15 + 1 * h16 + 3 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1226 would falsify these necessary sign disjuncts. -/
theorem conflict1226 (x : Fin 35 → ℝ)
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
    (h10 : form401 x < 0)
    (h11 : 0 < form238 x)
    (h12 : form112 x < 0)
    (h13 : 0 < form41 x)
    (h14 : 0 ≤ form1092 x)
    (h15 : form1100 x ≤ 0)
    (h16 : 0 ≤ form1210 x)
    (h17 : form1212 x ≤ 0)
    (h18 : 0 ≤ form1234 x)
    : False := by
  unfold form1757 form1013 form731 form729 form719 form717 form689 form687 form522 form515 form401 form238 form112 form41 form1092 form1100 form1210 form1212 form1234 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 3 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 2 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1227 would falsify these necessary sign disjuncts. -/
theorem conflict1227 (x : Fin 35 → ℝ)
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
    (h10 : 0 < form463 x)
    (h11 : 0 < form129 x)
    (h12 : form112 x < 0)
    (h13 : form60 x < 0)
    (h14 : 0 < form41 x)
    (h15 : 0 < form39 x)
    (h16 : 0 ≤ form1044 x)
    (h17 : form1100 x ≤ 0)
    (h18 : 0 ≤ form1327 x)
    : False := by
  unfold form1740 form1497 form1060 form1020 form731 form729 form719 form717 form522 form515 form463 form129 form112 form60 form41 form39 form1044 form1100 form1327 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 6 * h0 + 1 * h1 + 6 * h2 + 8 * h3 + 5 * h4 + 5 * h5 + 5 * h6 + 5 * h7 + 3 * h8 + 3 * h9 + 2 * h10 + 3 * h11 + 4 * h12 + 10 * h13 + 5 * h14 + 5 * h15 + 4 * h16 + 3 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1228 would falsify these necessary sign disjuncts. -/
theorem conflict1228 (x : Fin 35 → ℝ)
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
    (h10 : 0 < form463 x)
    (h11 : 0 < form129 x)
    (h12 : form112 x < 0)
    (h13 : form60 x < 0)
    (h14 : 0 < form41 x)
    (h15 : 0 < form39 x)
    (h16 : 0 ≤ form1044 x)
    (h17 : form1100 x ≤ 0)
    (h18 : 0 ≤ form1450 x)
    : False := by
  unfold form1740 form1497 form1060 form1020 form731 form729 form719 form717 form522 form515 form463 form129 form112 form60 form41 form39 form1044 form1100 form1450 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 1 * h1 + 4 * h2 + 6 * h3 + 3 * h4 + 3 * h5 + 3 * h6 + 3 * h7 + 2 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 6 * h13 + 4 * h14 + 4 * h15 + 2 * h16 + 2 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1229 would falsify these necessary sign disjuncts. -/
theorem conflict1229 (x : Fin 35 → ℝ)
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
    (h10 : 0 < form463 x)
    (h11 : 0 < form129 x)
    (h12 : form112 x < 0)
    (h13 : form60 x < 0)
    (h14 : 0 < form41 x)
    (h15 : 0 < form39 x)
    (h16 : 0 ≤ form1044 x)
    (h17 : form1100 x ≤ 0)
    (h18 : 0 ≤ form1529 x)
    : False := by
  unfold form1740 form1497 form1060 form1020 form731 form729 form719 form717 form522 form515 form463 form129 form112 form60 form41 form39 form1044 form1100 form1529 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 1 * h1 + 4 * h2 + 6 * h3 + 3 * h4 + 3 * h5 + 3 * h6 + 3 * h7 + 2 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 6 * h13 + 3 * h14 + 4 * h15 + 2 * h16 + 2 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1230 would falsify these necessary sign disjuncts. -/
theorem conflict1230 (x : Fin 35 → ℝ)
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
    (h13 : form112 x < 0)
    (h14 : form60 x < 0)
    (h15 : 0 < form41 x)
    (h16 : 0 < form39 x)
    (h17 : form890 x ≤ 0)
    (h18 : 0 ≤ form1044 x)
    : False := by
  unfold form1740 form1109 form1060 form1020 form731 form729 form719 form717 form522 form515 form504 form463 form129 form112 form60 form41 form39 form890 form1044 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 2 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 2 * h6 + 2 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 2 * h12 + 1 * h13 + 3 * h14 + 2 * h15 + 1 * h16 + 1 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1231 would falsify these necessary sign disjuncts. -/
theorem conflict1231 (x : Fin 35 → ℝ)
    (h0 : form1740 x < 0)
    (h1 : form1109 x < 0)
    (h2 : form1020 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form504 x)
    (h10 : 0 < form463 x)
    (h11 : 0 < form129 x)
    (h12 : form112 x < 0)
    (h13 : form60 x < 0)
    (h14 : 0 < form41 x)
    (h15 : 0 < form39 x)
    (h16 : form890 x ≤ 0)
    (h17 : 0 ≤ form1044 x)
    (h18 : form1060 x ≤ 0)
    : False := by
  unfold form1740 form1109 form1020 form731 form729 form719 form717 form522 form515 form504 form463 form129 form112 form60 form41 form39 form890 form1044 form1060 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 2 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 2 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 2 * h11 + 1 * h12 + 3 * h13 + 2 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 2 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1232 would falsify these necessary sign disjuncts. -/
theorem conflict1232 (x : Fin 35 → ℝ)
    (h0 : form1740 x < 0)
    (h1 : form1109 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form504 x)
    (h7 : 0 < form463 x)
    (h8 : 0 < form375 x)
    (h9 : 0 < form238 x)
    (h10 : 0 < form129 x)
    (h11 : 0 < form41 x)
    (h12 : 0 < form39 x)
    (h13 : form890 x ≤ 0)
    (h14 : 0 ≤ form1108 x)
    (h15 : form1167 x ≤ 0)
    (h16 : form1645 x ≤ 0)
    (h17 : form1658 x ≤ 0)
    (h18 : 0 ≤ form1752 x)
    : False := by
  unfold form1740 form1109 form731 form729 form717 form522 form504 form463 form375 form238 form129 form41 form39 form890 form1108 form1167 form1645 form1658 form1752 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 2 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 2 * h8 + 2 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 2 * h15 + 1 * h16 + 1 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1233 would falsify these necessary sign disjuncts. -/
theorem conflict1233 (x : Fin 35 → ℝ)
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
    (h12 : 0 < form41 x)
    (h13 : 0 ≤ form1092 x)
    (h14 : form1100 x ≤ 0)
    (h15 : form1191 x ≤ 0)
    (h16 : 0 ≤ form1218 x)
    (h17 : 0 ≤ form1644 x)
    (h18 : 0 ≤ form1752 x)
    : False := by
  unfold form1740 form1024 form939 form731 form729 form719 form717 form689 form463 form238 form129 form112 form41 form1092 form1100 form1191 form1218 form1644 form1752 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 4 * h1 + 2 * h2 + 5 * h3 + 5 * h4 + 4 * h5 + 5 * h6 + 6 * h7 + 1 * h8 + 3 * h9 + 3 * h10 + 5 * h11 + 1 * h12 + 3 * h13 + 3 * h14 + 6 * h15 + 2 * h16 + 1 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1234 would falsify these necessary sign disjuncts. -/
theorem conflict1234 (x : Fin 35 → ℝ)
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
    (h11 : form401 x < 0)
    (h12 : 0 < form238 x)
    (h13 : form112 x < 0)
    (h14 : 0 < form41 x)
    (h15 : 0 ≤ form1092 x)
    (h16 : form1212 x ≤ 0)
    (h17 : 0 ≤ form1234 x)
    (h18 : 0 ≤ form1542 x)
    : False := by
  unfold form1740 form1020 form1013 form731 form729 form719 form717 form689 form687 form522 form515 form401 form238 form112 form41 form1092 form1212 form1234 form1542 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 6 * h1 + 8 * h2 + 1 * h3 + 1 * h4 + 3 * h5 + 1 * h6 + 4 * h7 + 1 * h8 + 2 * h9 + 3 * h10 + 1 * h11 + 3 * h12 + 1 * h13 + 4 * h14 + 1 * h15 + 2 * h16 + 2 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1235 would falsify these necessary sign disjuncts. -/
theorem conflict1235 (x : Fin 35 → ℝ)
    (h0 : form1740 x < 0)
    (h1 : form944 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form463 x)
    (h7 : 0 < form375 x)
    (h8 : 0 < form238 x)
    (h9 : 0 < form129 x)
    (h10 : form112 x < 0)
    (h11 : 0 < form41 x)
    (h12 : 0 < form39 x)
    (h13 : form1100 x ≤ 0)
    (h14 : 0 ≤ form1116 x)
    (h15 : form1167 x ≤ 0)
    (h16 : 0 ≤ form1468 x)
    (h17 : form1658 x ≤ 0)
    (h18 : 0 ≤ form1752 x)
    : False := by
  unfold form1740 form944 form731 form729 form717 form522 form463 form375 form238 form129 form112 form41 form39 form1100 form1116 form1167 form1468 form1658 form1752 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 2 * h3 + 3 * h4 + 1 * h5 + 1 * h6 + 3 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 3 * h15 + 1 * h16 + 1 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1236 would falsify these necessary sign disjuncts. -/
theorem conflict1236 (x : Fin 35 → ℝ)
    (h0 : form1740 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form689 x)
    (h5 : 0 < form687 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form463 x)
    (h9 : 0 < form238 x)
    (h10 : 0 < form39 x)
    (h11 : 0 < form19 x)
    (h12 : 0 ≤ form1044 x)
    (h13 : 0 ≤ form1497 x)
    (h14 : 0 ≤ form1542 x)
    (h15 : form1630 x ≤ 0)
    (h16 : form1644 x ≤ 0)
    (h17 : form1658 x ≤ 0)
    (h18 : 0 ≤ form1764 x)
    : False := by
  unfold form1740 form731 form729 form717 form689 form687 form522 form515 form463 form238 form39 form19 form1044 form1497 form1542 form1630 form1644 form1658 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 3 * h4 + 1 * h5 + 1 * h6 + 7 * h7 + 1 * h8 + 7 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 2 * h15 + 4 * h16 + 1 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1237 would falsify these necessary sign disjuncts. -/
theorem conflict1237 (x : Fin 35 → ℝ)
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
    (h12 : 0 < form375 x)
    (h13 : form112 x < 0)
    (h14 : 0 < form41 x)
    (h15 : 0 ≤ form979 x)
    (h16 : form1060 x ≤ 0)
    (h17 : 0 ≤ form1084 x)
    (h18 : 0 ≤ form1218 x)
    : False := by
  unfold form1700 form1226 form1066 form1020 form1013 form913 form734 form731 form729 form719 form717 form522 form375 form112 form41 form979 form1060 form1084 form1218 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 3 * h7 + 2 * h8 + 2 * h9 + 2 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 2 * h15 + 2 * h16 + 1 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1238 would falsify these necessary sign disjuncts. -/
theorem conflict1238 (x : Fin 35 → ℝ)
    (h0 : form1700 x < 0)
    (h1 : form1077 x < 0)
    (h2 : form1020 x < 0)
    (h3 : 0 < form1013 x)
    (h4 : form892 x < 0)
    (h5 : 0 < form731 x)
    (h6 : 0 < form729 x)
    (h7 : 0 < form717 x)
    (h8 : 0 < form687 x)
    (h9 : 0 < form522 x)
    (h10 : 0 < form515 x)
    (h11 : 0 < form504 x)
    (h12 : 0 < form463 x)
    (h13 : form401 x < 0)
    (h14 : 0 < form238 x)
    (h15 : form60 x < 0)
    (h16 : 0 < form41 x)
    (h17 : 0 ≤ form1028 x)
    (h18 : 0 ≤ form1313 x)
    : False := by
  unfold form1700 form1077 form1020 form1013 form892 form731 form729 form717 form687 form522 form515 form504 form463 form401 form238 form60 form41 form1028 form1313 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 4 * h2 + 4 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 2 * h16 + 1 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1239 would falsify these necessary sign disjuncts. -/
theorem conflict1239 (x : Fin 35 → ℝ)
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
    (h12 : 0 < form463 x)
    (h13 : 0 < form129 x)
    (h14 : form60 x < 0)
    (h15 : 0 < form41 x)
    (h16 : form1028 x ≤ 0)
    (h17 : 0 ≤ form1065 x)
    (h18 : form1636 x ≤ 0)
    : False := by
  unfold form1700 form1060 form1029 form1020 form1013 form892 form731 form729 form719 form717 form522 form515 form463 form129 form60 form41 form1028 form1065 form1636 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 3 * h1 + 1 * h2 + 4 * h3 + 8 * h4 + 1 * h5 + 3 * h6 + 3 * h7 + 2 * h8 + 3 * h9 + 7 * h10 + 1 * h11 + 2 * h12 + 3 * h13 + 1 * h14 + 4 * h15 + 3 * h16 + 1 * h17 + 2 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1240 would falsify these necessary sign disjuncts. -/
theorem conflict1240 (x : Fin 35 → ℝ)
    (h0 : form1645 x < 0)
    (h1 : 0 < form1066 x)
    (h2 : form1060 x < 0)
    (h3 : form1020 x < 0)
    (h4 : 0 < form1013 x)
    (h5 : 0 < form731 x)
    (h6 : 0 < form729 x)
    (h7 : 0 < form719 x)
    (h8 : 0 < form717 x)
    (h9 : 0 < form522 x)
    (h10 : form401 x < 0)
    (h11 : 0 < form388 x)
    (h12 : form112 x < 0)
    (h13 : 0 < form41 x)
    (h14 : form1028 x ≤ 0)
    (h15 : form1065 x ≤ 0)
    (h16 : 0 ≤ form1116 x)
    (h17 : form1292 x ≤ 0)
    (h18 : 0 ≤ form1313 x)
    : False := by
  unfold form1645 form1066 form1060 form1020 form1013 form731 form729 form719 form717 form522 form401 form388 form112 form41 form1028 form1065 form1116 form1292 form1313 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 6 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 2 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1241 would falsify these necessary sign disjuncts. -/
theorem conflict1241 (x : Fin 35 → ℝ)
    (h0 : form1645 x < 0)
    (h1 : 0 < form1065 x)
    (h2 : form1020 x < 0)
    (h3 : 0 < form1013 x)
    (h4 : form807 x < 0)
    (h5 : 0 < form731 x)
    (h6 : 0 < form729 x)
    (h7 : 0 < form719 x)
    (h8 : 0 < form717 x)
    (h9 : 0 < form522 x)
    (h10 : 0 < form463 x)
    (h11 : form62 x < 0)
    (h12 : form60 x < 0)
    (h13 : form1060 x ≤ 0)
    (h14 : form1068 x ≤ 0)
    (h15 : 0 ≤ form1124 x)
    (h16 : form1212 x ≤ 0)
    (h17 : form1226 x ≤ 0)
    (h18 : 0 ≤ form1313 x)
    : False := by
  unfold form1645 form1065 form1020 form1013 form807 form731 form729 form719 form717 form522 form463 form62 form60 form1060 form1068 form1124 form1212 form1226 form1313 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 3 * h1 + 6 * h2 + 18 * h3 + 2 * h4 + 5 * h5 + 5 * h6 + 1 * h7 + 5 * h8 + 17 * h9 + 2 * h10 + 1 * h11 + 9 * h12 + 5 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 4 * h17 + 5 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1242 would falsify these necessary sign disjuncts. -/
theorem conflict1242 (x : Fin 35 → ℝ)
    (h0 : 0 < form1644 x)
    (h1 : form1024 x < 0)
    (h2 : form944 x < 0)
    (h3 : form866 x < 0)
    (h4 : 0 < form717 x)
    (h5 : 0 < form620 x)
    (h6 : 0 < form615 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form463 x)
    (h9 : 0 < form375 x)
    (h10 : 0 < form238 x)
    (h11 : 0 < form41 x)
    (h12 : 0 < form39 x)
    (h13 : form890 x ≤ 0)
    (h14 : form1167 x ≤ 0)
    (h15 : form1228 x ≤ 0)
    (h16 : 0 ≤ form1452 x)
    (h17 : 0 ≤ form1630 x)
    (h18 : 0 ≤ form1764 x)
    : False := by
  unfold form1644 form1024 form944 form866 form717 form620 form615 form522 form463 form375 form238 form41 form39 form890 form1167 form1228 form1452 form1630 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 6 * h1 + 2 * h2 + 2 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 3 * h7 + 3 * h8 + 4 * h9 + 3 * h10 + 7 * h11 + 1 * h12 + 1 * h13 + 3 * h14 + 2 * h15 + 1 * h16 + 1 * h17 + 3 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1243 would falsify these necessary sign disjuncts. -/
theorem conflict1243 (x : Fin 35 → ℝ)
    (h0 : form1637 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form689 x)
    (h7 : 0 < form524 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form510 x)
    (h10 : 0 < form463 x)
    (h11 : form401 x < 0)
    (h12 : form62 x < 0)
    (h13 : form60 x < 0)
    (h14 : 0 ≤ form892 x)
    (h15 : form1100 x ≤ 0)
    (h16 : form1191 x ≤ 0)
    (h17 : 0 ≤ form1313 x)
    (h18 : form1636 x ≤ 0)
    : False := by
  unfold form1637 form1013 form731 form729 form719 form717 form689 form524 form522 form510 form463 form401 form62 form60 form892 form1100 form1191 form1313 form1636 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 2 * h6 + 2 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 3 * h12 + 1 * h13 + 1 * h14 + 2 * h15 + 1 * h16 + 1 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1244 would falsify these necessary sign disjuncts. -/
theorem conflict1244 (x : Fin 35 → ℝ)
    (h0 : 0 < form1606 x)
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
    (h13 : form112 x < 0)
    (h14 : form60 x < 0)
    (h15 : 0 < form41 x)
    (h16 : 0 ≤ form1092 x)
    (h17 : form1100 x ≤ 0)
    (h18 : 0 ≤ form1210 x)
    : False := by
  unfold form1606 form1013 form731 form729 form719 form717 form689 form687 form522 form515 form463 form401 form238 form112 form60 form41 form1092 form1100 form1210 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 2 * h8 + 2 * h9 + 1 * h10 + 3 * h11 + 1 * h12 + 3 * h13 + 2 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1245 would falsify these necessary sign disjuncts. -/
theorem conflict1245 (x : Fin 35 → ℝ)
    (h0 : form1584 x < 0)
    (h1 : form1065 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form687 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form463 x)
    (h9 : form401 x < 0)
    (h10 : form62 x < 0)
    (h11 : 0 < form41 x)
    (h12 : form1028 x ≤ 0)
    (h13 : 0 ≤ form1066 x)
    (h14 : 0 ≤ form1084 x)
    (h15 : form1212 x ≤ 0)
    (h16 : 0 ≤ form1313 x)
    (h17 : 0 ≤ form1442 x)
    (h18 : 0 ≤ form1532 x)
    : False := by
  unfold form1584 form1065 form1013 form719 form687 form524 form522 form515 form463 form401 form62 form41 form1028 form1066 form1084 form1212 form1313 form1442 form1532 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 7 * h1 + 4 * h2 + 4 * h3 + 2 * h4 + 11 * h5 + 4 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 6 * h10 + 2 * h11 + 1 * h12 + 5 * h13 + 1 * h14 + 3 * h15 + 1 * h16 + 1 * h17 + 2 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1246 would falsify these necessary sign disjuncts. -/
theorem conflict1246 (x : Fin 35 → ℝ)
    (h0 : 0 < form1532 x)
    (h1 : 0 < form1069 x)
    (h2 : 0 < form1065 x)
    (h3 : form1020 x < 0)
    (h4 : 0 < form1013 x)
    (h5 : form892 x < 0)
    (h6 : form793 x < 0)
    (h7 : 0 < form731 x)
    (h8 : 0 < form729 x)
    (h9 : 0 < form717 x)
    (h10 : 0 < form522 x)
    (h11 : 0 < form515 x)
    (h12 : 0 < form129 x)
    (h13 : form60 x < 0)
    (h14 : form1060 x ≤ 0)
    (h15 : form1068 x ≤ 0)
    (h16 : form1116 x ≤ 0)
    (h17 : 0 ≤ form1194 x)
    (h18 : form1380 x ≤ 0)
    : False := by
  unfold form1532 form1069 form1065 form1020 form1013 form892 form793 form731 form729 form717 form522 form515 form129 form60 form1060 form1068 form1116 form1194 form1380 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 4 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 2 * h6 + 4 * h7 + 4 * h8 + 4 * h9 + 6 * h10 + 1 * h11 + 1 * h12 + 5 * h13 + 5 * h14 + 1 * h15 + 1 * h16 + 3 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1247 would falsify these necessary sign disjuncts. -/
theorem conflict1247 (x : Fin 35 → ℝ)
    (h0 : 0 < form1473 x)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form689 x)
    (h7 : form401 x < 0)
    (h8 : 0 < form375 x)
    (h9 : form112 x < 0)
    (h10 : form62 x < 0)
    (h11 : 0 < form41 x)
    (h12 : 0 ≤ form1044 x)
    (h13 : form1065 x ≤ 0)
    (h14 : form1068 x ≤ 0)
    (h15 : form1167 x ≤ 0)
    (h16 : form1212 x ≤ 0)
    (h17 : 0 ≤ form1234 x)
    (h18 : 0 ≤ form1313 x)
    : False := by
  unfold form1473 form1020 form1013 form731 form729 form719 form689 form401 form375 form112 form62 form41 form1044 form1065 form1068 form1167 form1212 form1234 form1313 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 6 * h1 + 8 * h2 + 1 * h3 + 1 * h4 + 3 * h5 + 3 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 3 * h10 + 5 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 2 * h16 + 2 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1248 would falsify these necessary sign disjuncts. -/
theorem conflict1248 (x : Fin 35 → ℝ)
    (h0 : 0 < form1380 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form293 x)
    (h8 : form279 x < 0)
    (h9 : 0 < form169 x)
    (h10 : form112 x < 0)
    (h11 : form80 x < 0)
    (h12 : form62 x < 0)
    (h13 : 0 < form41 x)
    (h14 : form1060 x ≤ 0)
    (h15 : form1068 x ≤ 0)
    (h16 : form1212 x ≤ 0)
    (h17 : 0 ≤ form1376 x)
    (h18 : 0 ≤ form1765 x)
    : False := by
  unfold form1380 form731 form729 form719 form717 form524 form522 form293 form279 form169 form112 form80 form62 form41 form1060 form1068 form1212 form1376 form1765 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 2 * h5 + 2 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1249 would falsify these necessary sign disjuncts. -/
theorem conflict1249 (x : Fin 35 → ℝ)
    (h0 : form1344 x < 0)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : form939 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form719 x)
    (h7 : 0 < form717 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form375 x)
    (h10 : 0 ≤ form1044 x)
    (h11 : form1100 x ≤ 0)
    (h12 : form1212 x ≤ 0)
    (h13 : form1271 x ≤ 0)
    (h14 : 0 ≤ form1313 x)
    (h15 : 0 ≤ form1384 x)
    (h16 : 0 ≤ form1550 x)
    (h17 : form1740 x ≤ 0)
    (h18 : 0 ≤ form1752 x)
    : False := by
  unfold form1344 form1020 form1013 form939 form731 form729 form719 form717 form522 form375 form1044 form1100 form1212 form1271 form1313 form1384 form1550 form1740 form1752 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 4 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 2 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1250 would falsify these necessary sign disjuncts. -/
theorem conflict1250 (x : Fin 35 → ℝ)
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
    (h11 : form93 x < 0)
    (h12 : 0 < form41 x)
    (h13 : form1060 x ≤ 0)
    (h14 : 0 ≤ form1092 x)
    (h15 : form1100 x ≤ 0)
    (h16 : form1188 x ≤ 0)
    (h17 : 0 ≤ form1313 x)
    (h18 : form1740 x ≤ 0)
    : False := by
  unfold form1344 form1020 form1013 form731 form729 form719 form717 form689 form522 form515 form238 form93 form41 form1060 form1092 form1100 form1188 form1313 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 4 * h1 + 6 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 2 * h7 + 2 * h8 + 4 * h9 + 3 * h10 + 1 * h11 + 2 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 3 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1251 would falsify these necessary sign disjuncts. -/
theorem conflict1251 (x : Fin 35 → ℝ)
    (h0 : 0 < form1296 x)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form689 x)
    (h7 : 0 < form524 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form515 x)
    (h10 : form401 x < 0)
    (h11 : 0 < form238 x)
    (h12 : form112 x < 0)
    (h13 : form62 x < 0)
    (h14 : form1060 x ≤ 0)
    (h15 : 0 ≤ form1084 x)
    (h16 : form1100 x ≤ 0)
    (h17 : 0 ≤ form1313 x)
    (h18 : form1644 x ≤ 0)
    : False := by
  unfold form1296 form1013 form731 form729 form719 form717 form689 form524 form522 form515 form401 form238 form112 form62 form1060 form1084 form1100 form1313 form1644 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 2 * h5 + 3 * h6 + 2 * h7 + 3 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 3 * h13 + 2 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 3 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1252 would falsify these necessary sign disjuncts. -/
theorem conflict1252 (x : Fin 35 → ℝ)
    (h0 : form1282 x < 0)
    (h1 : form1061 x < 0)
    (h2 : 0 < form734 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form620 x)
    (h8 : 0 < form615 x)
    (h9 : 0 < form522 x)
    (h10 : 0 < form504 x)
    (h11 : 0 < form463 x)
    (h12 : 0 < form375 x)
    (h13 : 0 < form129 x)
    (h14 : 0 < form41 x)
    (h15 : form890 x ≤ 0)
    (h16 : 0 ≤ form1497 x)
    (h17 : form1644 x ≤ 0)
    (h18 : 0 ≤ form1764 x)
    : False := by
  unfold form1282 form1061 form734 form731 form729 form719 form717 form620 form615 form522 form504 form463 form375 form129 form41 form890 form1497 form1644 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 2 * h15 + 1 * h16 + 1 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1253 would falsify these necessary sign disjuncts. -/
theorem conflict1253 (x : Fin 35 → ℝ)
    (h0 : form1258 x < 0)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : 0 < form734 x)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form719 x)
    (h7 : 0 < form717 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form515 x)
    (h10 : 0 < form463 x)
    (h11 : form60 x < 0)
    (h12 : 0 < form41 x)
    (h13 : form1044 x ≤ 0)
    (h14 : form1060 x ≤ 0)
    (h15 : form1068 x ≤ 0)
    (h16 : 0 ≤ form1124 x)
    (h17 : form1212 x ≤ 0)
    (h18 : 0 ≤ form1313 x)
    : False := by
  unfold form1258 form1020 form1013 form734 form731 form729 form719 form717 form522 form515 form463 form60 form41 form1044 form1060 form1068 form1124 form1212 form1313 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 6 * h1 + 8 * h2 + 1 * h3 + 3 * h4 + 2 * h5 + 2 * h6 + 2 * h7 + 5 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 3 * h12 + 1 * h13 + 2 * h14 + 1 * h15 + 2 * h16 + 1 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1254 would falsify these necessary sign disjuncts. -/
theorem conflict1254 (x : Fin 35 → ℝ)
    (h0 : form1226 x < 0)
    (h1 : form1024 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form689 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form129 x)
    (h9 : form112 x < 0)
    (h10 : form60 x < 0)
    (h11 : 0 < form18 x)
    (h12 : form1013 x ≤ 0)
    (h13 : form1060 x ≤ 0)
    (h14 : 0 ≤ form1092 x)
    (h15 : form1100 x ≤ 0)
    (h16 : 0 ≤ form1234 x)
    (h17 : 0 ≤ form1313 x)
    (h18 : form1740 x ≤ 0)
    : False := by
  unfold form1226 form1024 form731 form729 form719 form717 form689 form515 form129 form112 form60 form18 form1013 form1060 form1092 form1100 form1234 form1313 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 3 * h10 + 3 * h11 + 1 * h12 + 2 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1255 would falsify these necessary sign disjuncts. -/
theorem conflict1255 (x : Fin 35 → ℝ)
    (h0 : form1212 x < 0)
    (h1 : 0 < form1185 x)
    (h2 : form1020 x < 0)
    (h3 : 0 < form1013 x)
    (h4 : form939 x < 0)
    (h5 : 0 < form729 x)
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
    (h18 : form1740 x ≤ 0)
    : False := by
  unfold form1212 form1185 form1020 form1013 form939 form729 form717 form689 form687 form522 form519 form515 form463 form401 form375 form238 form41 form1100 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 3 * h0 + 1 * h1 + 8 * h2 + 10 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 3 * h8 + 6 * h9 + 1 * h10 + 3 * h11 + 4 * h12 + 2 * h13 + 1 * h14 + 3 * h15 + 4 * h16 + 1 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1256 would falsify these necessary sign disjuncts. -/
theorem conflict1256 (x : Fin 35 → ℝ)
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
    (h13 : form60 x < 0)
    (h14 : form1028 x ≤ 0)
    (h15 : 0 ≤ form1084 x)
    (h16 : form1226 x ≤ 0)
    (h17 : 0 ≤ form1313 x)
    (h18 : 0 ≤ form1757 x)
    : False := by
  unfold form1212 form1020 form1013 form807 form731 form729 form719 form717 form689 form687 form522 form515 form463 form60 form1028 form1084 form1226 form1313 form1757 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 3 * h0 + 2 * h1 + 12 * h2 + 2 * h3 + 3 * h4 + 3 * h5 + 1 * h6 + 3 * h7 + 1 * h8 + 3 * h9 + 10 * h10 + 1 * h11 + 2 * h12 + 4 * h13 + 1 * h14 + 1 * h15 + 2 * h16 + 3 * h17 + 2 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1257 would falsify these necessary sign disjuncts. -/
theorem conflict1257 (x : Fin 35 → ℝ)
    (h0 : form1212 x < 0)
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
    (h11 : 0 < form463 x)
    (h12 : form401 x < 0)
    (h13 : form60 x < 0)
    (h14 : 0 < form41 x)
    (h15 : 0 ≤ form1084 x)
    (h16 : form1100 x ≤ 0)
    (h17 : 0 ≤ form1313 x)
    (h18 : form1380 x ≤ 0)
    : False := by
  unfold form1212 form1020 form1013 form731 form729 form719 form717 form689 form687 form522 form515 form463 form401 form60 form41 form1084 form1100 form1313 form1380 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 4 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 3 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 2 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1258 would falsify these necessary sign disjuncts. -/
theorem conflict1258 (x : Fin 35 → ℝ)
    (h0 : 0 < form1193 x)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : form866 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form719 x)
    (h7 : 0 < form717 x)
    (h8 : 0 < form689 x)
    (h9 : 0 < form522 x)
    (h10 : 0 < form515 x)
    (h11 : 0 < form41 x)
    (h12 : form1044 x ≤ 0)
    (h13 : form1060 x ≤ 0)
    (h14 : form1068 x ≤ 0)
    (h15 : 0 ≤ form1124 x)
    (h16 : form1212 x ≤ 0)
    (h17 : 0 ≤ form1234 x)
    (h18 : 0 ≤ form1313 x)
    : False := by
  unfold form1193 form1020 form1013 form866 form731 form729 form719 form717 form689 form522 form515 form41 form1044 form1060 form1068 form1124 form1212 form1234 form1313 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 6 * h1 + 10 * h2 + 2 * h3 + 1 * h4 + 2 * h5 + 3 * h6 + 2 * h7 + 1 * h8 + 5 * h9 + 1 * h10 + 4 * h11 + 1 * h12 + 2 * h13 + 1 * h14 + 2 * h15 + 3 * h16 + 2 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1259 would falsify these necessary sign disjuncts. -/
theorem conflict1259 (x : Fin 35 → ℝ)
    (h0 : 0 < form1193 x)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form689 x)
    (h7 : 0 < form524 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form515 x)
    (h10 : form401 x < 0)
    (h11 : 0 < form238 x)
    (h12 : form112 x < 0)
    (h13 : form62 x < 0)
    (h14 : form1060 x ≤ 0)
    (h15 : 0 ≤ form1084 x)
    (h16 : form1100 x ≤ 0)
    (h17 : 0 ≤ form1313 x)
    (h18 : form1644 x ≤ 0)
    : False := by
  unfold form1193 form1013 form731 form729 form719 form717 form689 form524 form522 form515 form401 form238 form112 form62 form1060 form1084 form1100 form1313 form1644 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 2 * h5 + 2 * h6 + 1 * h7 + 4 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 2 * h13 + 2 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 3 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1260 would falsify these necessary sign disjuncts. -/
theorem conflict1260 (x : Fin 35 → ℝ)
    (h0 : 0 < form1185 x)
    (h1 : 0 < form1029 x)
    (h2 : 0 < form1013 x)
    (h3 : form939 x < 0)
    (h4 : 0 < form729 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form687 x)
    (h7 : 0 < form524 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form515 x)
    (h10 : 0 < form510 x)
    (h11 : 0 < form463 x)
    (h12 : form401 x < 0)
    (h13 : 0 < form375 x)
    (h14 : 0 < form41 x)
    (h15 : form1028 x ≤ 0)
    (h16 : form1065 x ≤ 0)
    (h17 : form1212 x ≤ 0)
    (h18 : form1380 x ≤ 0)
    : False := by
  unfold form1185 form1029 form1013 form939 form729 form717 form687 form524 form522 form515 form510 form463 form401 form375 form41 form1028 form1065 form1212 form1380 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 4 * h1 + 4 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 3 * h6 + 6 * h7 + 10 * h8 + 3 * h9 + 4 * h10 + 7 * h11 + 2 * h12 + 1 * h13 + 1 * h14 + 5 * h15 + 2 * h16 + 3 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1261 would falsify these necessary sign disjuncts. -/
theorem conflict1261 (x : Fin 35 → ℝ)
    (h0 : form1109 x < 0)
    (h1 : 0 < form1101 x)
    (h2 : 0 < form1066 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form510 x)
    (h10 : 0 < form504 x)
    (h11 : 0 < form463 x)
    (h12 : 0 < form129 x)
    (h13 : form62 x < 0)
    (h14 : form60 x < 0)
    (h15 : 0 < form41 x)
    (h16 : form890 x ≤ 0)
    (h17 : form1060 x ≤ 0)
    (h18 : form1108 x ≤ 0)
    : False := by
  unfold form1109 form1101 form1066 form731 form729 form719 form717 form522 form515 form510 form504 form463 form129 form62 form60 form41 form890 form1060 form1108 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1262 would falsify these necessary sign disjuncts. -/
theorem conflict1262 (x : Fin 35 → ℝ)
    (h0 : form1109 x < 0)
    (h1 : 0 < form1036 x)
    (h2 : form1020 x < 0)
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
    (h16 : form1065 x ≤ 0)
    (h17 : form1167 x ≤ 0)
    (h18 : 0 ≤ form1764 x)
    : False := by
  unfold form1109 form1036 form1020 form731 form729 form719 form717 form515 form504 form463 form375 form238 form129 form112 form41 form890 form1065 form1167 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 2 * h13 + 2 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 2 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1263 would falsify these necessary sign disjuncts. -/
theorem conflict1263 (x : Fin 35 → ℝ)
    (h0 : form1109 x < 0)
    (h1 : form1020 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form504 x)
    (h9 : 0 < form463 x)
    (h10 : 0 < form129 x)
    (h11 : form112 x < 0)
    (h12 : form60 x < 0)
    (h13 : 0 < form41 x)
    (h14 : 0 < form39 x)
    (h15 : form890 x ≤ 0)
    (h16 : form1060 x ≤ 0)
    (h17 : 0 ≤ form1084 x)
    (h18 : 0 ≤ form1764 x)
    : False := by
  unfold form1109 form1020 form731 form729 form719 form717 form522 form515 form504 form463 form129 form112 form60 form41 form39 form890 form1060 form1084 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 2 * h10 + 3 * h11 + 2 * h12 + 2 * h13 + 1 * h14 + 1 * h15 + 2 * h16 + 1 * h17 + 2 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1264 would falsify these necessary sign disjuncts. -/
theorem conflict1264 (x : Fin 35 → ℝ)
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
    (h14 : form890 x ≤ 0)
    (h15 : 0 ≤ form1036 x)
    (h16 : form1065 x ≤ 0)
    (h17 : form1167 x ≤ 0)
    (h18 : 0 ≤ form1764 x)
    : False := by
  unfold form1109 form1020 form731 form729 form719 form717 form515 form504 form463 form375 form238 form129 form112 form41 form890 form1036 form1065 form1167 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 2 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 2 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1265 would falsify these necessary sign disjuncts. -/
theorem conflict1265 (x : Fin 35 → ℝ)
    (h0 : 0 < form1101 x)
    (h1 : form1024 x < 0)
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
    (h13 : form890 x ≤ 0)
    (h14 : form1060 x ≤ 0)
    (h15 : form1100 x ≤ 0)
    (h16 : 0 ≤ form1234 x)
    (h17 : 0 ≤ form1321 x)
    (h18 : form1740 x ≤ 0)
    : False := by
  unfold form1101 form1024 form731 form729 form719 form717 form689 form522 form515 form129 form112 form60 form41 form890 form1060 form1100 form1234 form1321 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 2 * h3 + 3 * h4 + 2 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 2 * h11 + 2 * h12 + 1 * h13 + 2 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 2 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1266 would falsify these necessary sign disjuncts. -/
theorem conflict1266 (x : Fin 35 → ℝ)
    (h0 : 0 < form1101 x)
    (h1 : form1020 x < 0)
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
    (h13 : form890 x ≤ 0)
    (h14 : form1060 x ≤ 0)
    (h15 : form1084 x ≤ 0)
    (h16 : form1100 x ≤ 0)
    (h17 : 0 ≤ form1297 x)
    (h18 : 0 ≤ form1764 x)
    : False := by
  unfold form1101 form1020 form731 form729 form719 form717 form522 form515 form463 form129 form60 form41 form39 form890 form1060 form1084 form1100 form1297 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 3 * h0 + 2 * h1 + 2 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 4 * h6 + 1 * h7 + 3 * h8 + 1 * h9 + 2 * h10 + 4 * h11 + 1 * h12 + 3 * h13 + 2 * h14 + 2 * h15 + 1 * h16 + 1 * h17 + 2 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1267 would falsify these necessary sign disjuncts. -/
theorem conflict1267 (x : Fin 35 → ℝ)
    (h0 : 0 < form1101 x)
    (h1 : form1020 x < 0)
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
    (h13 : form890 x ≤ 0)
    (h14 : form1060 x ≤ 0)
    (h15 : form1084 x ≤ 0)
    (h16 : form1100 x ≤ 0)
    (h17 : 0 ≤ form1733 x)
    (h18 : 0 ≤ form1764 x)
    : False := by
  unfold form1101 form1020 form731 form729 form719 form717 form522 form515 form463 form129 form60 form41 form39 form890 form1060 form1084 form1100 form1733 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 2 * h1 + 2 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 5 * h6 + 1 * h7 + 4 * h8 + 1 * h9 + 2 * h10 + 5 * h11 + 1 * h12 + 4 * h13 + 2 * h14 + 2 * h15 + 1 * h16 + 1 * h17 + 2 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1268 would falsify these necessary sign disjuncts. -/
theorem conflict1268 (x : Fin 35 → ℝ)
    (h0 : 0 < form1101 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form689 x)
    (h6 : 0 < form687 x)
    (h7 : form401 x < 0)
    (h8 : 0 < form238 x)
    (h9 : form112 x < 0)
    (h10 : 0 < form41 x)
    (h11 : 0 < form39 x)
    (h12 : form890 x ≤ 0)
    (h13 : form1092 x ≤ 0)
    (h14 : form1100 x ≤ 0)
    (h15 : form1212 x ≤ 0)
    (h16 : 0 ≤ form1234 x)
    (h17 : 0 ≤ form1313 x)
    (h18 : 0 ≤ form1765 x)
    : False := by
  unfold form1101 form731 form729 form719 form717 form689 form687 form401 form238 form112 form41 form39 form890 form1092 form1100 form1212 form1234 form1313 form1765 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 4 * h3 + 1 * h4 + 3 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 2 * h10 + 1 * h11 + 2 * h12 + 1 * h13 + 1 * h14 + 2 * h15 + 3 * h16 + 1 * h17 + 2 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1269 would falsify these necessary sign disjuncts. -/
theorem conflict1269 (x : Fin 35 → ℝ)
    (h0 : form1100 x < 0)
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
    (h11 : 0 < form129 x)
    (h12 : form60 x < 0)
    (h13 : 0 < form41 x)
    (h14 : form1060 x ≤ 0)
    (h15 : form1159 x ≤ 0)
    (h16 : 0 ≤ form1194 x)
    (h17 : form1212 x ≤ 0)
    (h18 : 0 ≤ form1631 x)
    : False := by
  unfold form1100 form1065 form1020 form1013 form731 form729 form719 form717 form522 form519 form515 form129 form60 form41 form1060 form1159 form1194 form1212 form1631 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 4 * h2 + 4 * h3 + 3 * h4 + 3 * h5 + 1 * h6 + 3 * h7 + 5 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 2 * h13 + 3 * h14 + 1 * h15 + 2 * h16 + 1 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1270 would falsify these necessary sign disjuncts. -/
theorem conflict1270 (x : Fin 35 → ℝ)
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
    (h10 : 0 < form463 x)
    (h11 : form401 x < 0)
    (h12 : 0 < form375 x)
    (h13 : form62 x < 0)
    (h14 : form60 x < 0)
    (h15 : 0 ≤ form1044 x)
    (h16 : form1212 x ≤ 0)
    (h17 : 0 ≤ form1313 x)
    (h18 : form1510 x ≤ 0)
    : False := by
  unfold form1100 form1065 form1013 form731 form729 form719 form717 form687 form524 form522 form463 form401 form375 form62 form60 form1044 form1212 form1313 form1510 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 3 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1271 would falsify these necessary sign disjuncts. -/
theorem conflict1271 (x : Fin 35 → ℝ)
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
    (h15 : form1167 x ≤ 0)
    (h16 : form1212 x ≤ 0)
    (h17 : 0 ≤ form1313 x)
    (h18 : form1700 x ≤ 0)
    : False := by
  unfold form1100 form1065 form1013 form731 form729 form719 form717 form524 form522 form463 form401 form375 form62 form41 form1044 form1167 form1212 form1313 form1700 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 3 * h7 + 3 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1272 would falsify these necessary sign disjuncts. -/
theorem conflict1272 (x : Fin 35 → ℝ)
    (h0 : form1100 x < 0)
    (h1 : form1060 x < 0)
    (h2 : form1020 x < 0)
    (h3 : 0 < form1013 x)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form719 x)
    (h7 : 0 < form717 x)
    (h8 : 0 < form689 x)
    (h9 : 0 < form522 x)
    (h10 : 0 < form515 x)
    (h11 : 0 < form41 x)
    (h12 : 0 ≤ form1044 x)
    (h13 : form1154 x ≤ 0)
    (h14 : form1212 x ≤ 0)
    (h15 : 0 ≤ form1234 x)
    (h16 : 0 ≤ form1313 x)
    (h17 : 0 ≤ form1384 x)
    (h18 : form1740 x ≤ 0)
    : False := by
  unfold form1100 form1060 form1020 form1013 form731 form729 form719 form717 form689 form522 form515 form41 form1044 form1154 form1212 form1234 form1313 form1384 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 10 * h2 + 12 * h3 + 2 * h4 + 2 * h5 + 5 * h6 + 2 * h7 + 3 * h8 + 4 * h9 + 1 * h10 + 4 * h11 + 1 * h12 + 1 * h13 + 4 * h14 + 3 * h15 + 1 * h16 + 1 * h17 + 2 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1273 would falsify these necessary sign disjuncts. -/
theorem conflict1273 (x : Fin 35 → ℝ)
    (h0 : form1077 x < 0)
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
    (h15 : 0 < form41 x)
    (h16 : 0 ≤ form1028 x)
    (h17 : 0 ≤ form1313 x)
    (h18 : form1740 x ≤ 0)
    : False := by
  unfold form1077 form1020 form1013 form892 form731 form729 form717 form687 form522 form515 form504 form463 form401 form238 form60 form41 form1028 form1313 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 4 * h1 + 4 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 2 * h14 + 2 * h15 + 1 * h16 + 1 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1274 would falsify these necessary sign disjuncts. -/
theorem conflict1274 (x : Fin 35 → ℝ)
    (h0 : 0 < form1069 x)
    (h1 : 0 < form1066 x)
    (h2 : 0 < form1065 x)
    (h3 : form1024 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form719 x)
    (h7 : 0 < form717 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form515 x)
    (h10 : 0 < form129 x)
    (h11 : form60 x < 0)
    (h12 : 0 < form41 x)
    (h13 : form890 x ≤ 0)
    (h14 : form1060 x ≤ 0)
    (h15 : form1068 x ≤ 0)
    (h16 : 0 ≤ form1194 x)
    (h17 : form1380 x ≤ 0)
    (h18 : form1636 x ≤ 0)
    : False := by
  unfold form1069 form1066 form1065 form1024 form731 form729 form719 form717 form522 form515 form129 form60 form41 form890 form1060 form1068 form1194 form1380 form1636 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 4 * h3 + 4 * h4 + 4 * h5 + 2 * h6 + 4 * h7 + 5 * h8 + 1 * h9 + 2 * h10 + 4 * h11 + 4 * h12 + 1 * h13 + 4 * h14 + 2 * h15 + 2 * h16 + 2 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1275 would falsify these necessary sign disjuncts. -/
theorem conflict1275 (x : Fin 35 → ℝ)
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
    (h12 : 0 < form41 x)
    (h13 : 0 ≤ form793 x)
    (h14 : 0 ≤ form913 x)
    (h15 : form1060 x ≤ 0)
    (h16 : form1068 x ≤ 0)
    (h17 : form1188 x ≤ 0)
    (h18 : form1380 x ≤ 0)
    : False := by
  unfold form1069 form1066 form1020 form1013 form892 form734 form731 form729 form719 form717 form522 form515 form41 form793 form913 form1060 form1068 form1188 form1380 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 8 * h2 + 8 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 4 * h12 + 4 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1276 would falsify these necessary sign disjuncts. -/
theorem conflict1276 (x : Fin 35 → ℝ)
    (h0 : 0 < form1069 x)
    (h1 : 0 < form1065 x)
    (h2 : form1020 x < 0)
    (h3 : 0 < form1013 x)
    (h4 : form892 x < 0)
    (h5 : 0 < form731 x)
    (h6 : 0 < form729 x)
    (h7 : 0 < form717 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form515 x)
    (h10 : 0 < form463 x)
    (h11 : form401 x < 0)
    (h12 : 0 < form129 x)
    (h13 : form60 x < 0)
    (h14 : 0 < form41 x)
    (h15 : form1060 x ≤ 0)
    (h16 : form1068 x ≤ 0)
    (h17 : form1380 x ≤ 0)
    (h18 : 0 ≤ form1478 x)
    : False := by
  unfold form1069 form1065 form1020 form1013 form892 form731 form729 form717 form522 form515 form463 form401 form129 form60 form41 form1060 form1068 form1380 form1478 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 3 * h0 + 1 * h1 + 8 * h2 + 8 * h3 + 3 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 4 * h8 + 1 * h9 + 4 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 4 * h14 + 1 * h15 + 1 * h16 + 2 * h17 + 2 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1277 would falsify these necessary sign disjuncts. -/
theorem conflict1277 (x : Fin 35 → ℝ)
    (h0 : 0 < form1069 x)
    (h1 : 0 < form1065 x)
    (h2 : form1020 x < 0)
    (h3 : 0 < form1013 x)
    (h4 : form892 x < 0)
    (h5 : 0 < form731 x)
    (h6 : 0 < form729 x)
    (h7 : 0 < form717 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form515 x)
    (h10 : 0 < form463 x)
    (h11 : form401 x < 0)
    (h12 : 0 < form129 x)
    (h13 : form60 x < 0)
    (h14 : 0 < form41 x)
    (h15 : form1060 x ≤ 0)
    (h16 : form1068 x ≤ 0)
    (h17 : form1380 x ≤ 0)
    (h18 : 0 ≤ form1542 x)
    : False := by
  unfold form1069 form1065 form1020 form1013 form892 form731 form729 form717 form522 form515 form463 form401 form129 form60 form41 form1060 form1068 form1380 form1542 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 3 * h0 + 3 * h1 + 8 * h2 + 12 * h3 + 3 * h4 + 3 * h5 + 3 * h6 + 3 * h7 + 10 * h8 + 1 * h9 + 4 * h10 + 2 * h11 + 1 * h12 + 5 * h13 + 4 * h14 + 3 * h15 + 1 * h16 + 2 * h17 + 2 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1278 would falsify these necessary sign disjuncts. -/
theorem conflict1278 (x : Fin 35 → ℝ)
    (h0 : 0 < form1069 x)
    (h1 : form1020 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form689 x)
    (h7 : 0 < form687 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form463 x)
    (h10 : 0 < form238 x)
    (h11 : 0 < form129 x)
    (h12 : form112 x < 0)
    (h13 : form60 x < 0)
    (h14 : 0 < form41 x)
    (h15 : 0 < form39 x)
    (h16 : form890 x ≤ 0)
    (h17 : form1108 x ≤ 0)
    (h18 : 0 ≤ form1764 x)
    : False := by
  unfold form1069 form1020 form731 form729 form719 form717 form689 form687 form515 form463 form238 form129 form112 form60 form41 form39 form890 form1108 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1279 would falsify these necessary sign disjuncts. -/
theorem conflict1279 (x : Fin 35 → ℝ)
    (h0 : 0 < form1066 x)
    (h1 : form1060 x < 0)
    (h2 : 0 < form1029 x)
    (h3 : form1020 x < 0)
    (h4 : 0 < form1013 x)
    (h5 : 0 < form913 x)
    (h6 : form892 x < 0)
    (h7 : 0 < form734 x)
    (h8 : 0 < form731 x)
    (h9 : 0 < form729 x)
    (h10 : 0 < form719 x)
    (h11 : 0 < form717 x)
    (h12 : 0 < form522 x)
    (h13 : form112 x < 0)
    (h14 : form60 x < 0)
    (h15 : 0 < form41 x)
    (h16 : form1028 x ≤ 0)
    (h17 : 0 ≤ form1218 x)
    (h18 : 0 ≤ form1765 x)
    : False := by
  unfold form1066 form1060 form1029 form1020 form1013 form913 form892 form734 form731 form729 form719 form717 form522 form112 form60 form41 form1028 form1218 form1765 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 2 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 3 * h8 + 2 * h9 + 2 * h10 + 2 * h11 + 3 * h12 + 2 * h13 + 2 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1280 would falsify these necessary sign disjuncts. -/
theorem conflict1280 (x : Fin 35 → ℝ)
    (h0 : 0 < form1066 x)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form689 x)
    (h8 : 0 < form522 x)
    (h9 : form401 x < 0)
    (h10 : form112 x < 0)
    (h11 : form62 x < 0)
    (h12 : 0 < form41 x)
    (h13 : form1060 x ≤ 0)
    (h14 : form1076 x ≤ 0)
    (h15 : 0 ≤ form1116 x)
    (h16 : form1212 x ≤ 0)
    (h17 : 0 ≤ form1234 x)
    (h18 : 0 ≤ form1313 x)
    : False := by
  unfold form1066 form1020 form1013 form731 form729 form719 form717 form689 form522 form401 form112 form62 form41 form1060 form1076 form1116 form1212 form1234 form1313 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 8 * h1 + 10 * h2 + 1 * h3 + 1 * h4 + 3 * h5 + 1 * h6 + 2 * h7 + 3 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 5 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 2 * h16 + 2 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1281 would falsify these necessary sign disjuncts. -/
theorem conflict1281 (x : Fin 35 → ℝ)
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
    (h10 : form62 x < 0)
    (h11 : form60 x < 0)
    (h12 : form1060 x ≤ 0)
    (h13 : form1068 x ≤ 0)
    (h14 : 0 ≤ form1124 x)
    (h15 : form1212 x ≤ 0)
    (h16 : form1226 x ≤ 0)
    (h17 : 0 ≤ form1313 x)
    (h18 : form1645 x ≤ 0)
    : False := by
  unfold form1065 form1020 form1013 form807 form731 form729 form719 form717 form522 form463 form62 form60 form1060 form1068 form1124 form1212 form1226 form1313 form1645 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 3 * h0 + 6 * h1 + 18 * h2 + 2 * h3 + 5 * h4 + 5 * h5 + 1 * h6 + 5 * h7 + 17 * h8 + 2 * h9 + 1 * h10 + 9 * h11 + 5 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 4 * h16 + 5 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1282 would falsify these necessary sign disjuncts. -/
theorem conflict1282 (x : Fin 35 → ℝ)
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
    (h10 : 0 < form375 x)
    (h11 : 0 < form238 x)
    (h12 : 0 < form129 x)
    (h13 : 0 < form41 x)
    (h14 : 0 < form39 x)
    (h15 : form890 x ≤ 0)
    (h16 : 0 ≤ form1584 x)
    (h17 : form1644 x ≤ 0)
    (h18 : 0 ≤ form1764 x)
    : False := by
  unfold form1061 form866 form731 form729 form717 form620 form615 form522 form515 form504 form375 form238 form129 form41 form39 form890 form1584 form1644 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 2 * h13 + 1 * h14 + 2 * h15 + 1 * h16 + 2 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1283 would falsify these necessary sign disjuncts. -/
theorem conflict1283 (x : Fin 35 → ℝ)
    (h0 : form1060 x < 0)
    (h1 : 0 < form1029 x)
    (h2 : form1020 x < 0)
    (h3 : 0 < form1013 x)
    (h4 : form892 x < 0)
    (h5 : 0 < form731 x)
    (h6 : 0 < form729 x)
    (h7 : 0 < form719 x)
    (h8 : 0 < form717 x)
    (h9 : 0 < form522 x)
    (h10 : 0 < form463 x)
    (h11 : 0 < form129 x)
    (h12 : form112 x < 0)
    (h13 : form60 x < 0)
    (h14 : 0 < form41 x)
    (h15 : form1028 x ≤ 0)
    (h16 : 0 ≤ form1065 x)
    (h17 : form1159 x ≤ 0)
    (h18 : 0 ≤ form1607 x)
    : False := by
  unfold form1060 form1029 form1020 form1013 form892 form731 form729 form719 form717 form522 form463 form129 form112 form60 form41 form1028 form1065 form1159 form1607 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 2 * h2 + 4 * h3 + 1 * h4 + 2 * h5 + 2 * h6 + 1 * h7 + 2 * h8 + 5 * h9 + 2 * h10 + 2 * h11 + 1 * h12 + 2 * h13 + 2 * h14 + 2 * h15 + 1 * h16 + 1 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1284 would falsify these necessary sign disjuncts. -/
theorem conflict1284 (x : Fin 35 → ℝ)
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
    (h11 : form60 x < 0)
    (h12 : 0 < form41 x)
    (h13 : 0 ≤ form1044 x)
    (h14 : form1100 x ≤ 0)
    (h15 : form1212 x ≤ 0)
    (h16 : form1292 x ≤ 0)
    (h17 : 0 ≤ form1313 x)
    (h18 : form1740 x ≤ 0)
    : False := by
  unfold form1060 form1020 form1013 form731 form729 form719 form717 form522 form515 form463 form401 form60 form41 form1044 form1100 form1212 form1292 form1313 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 4 * h1 + 6 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 4 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1285 would falsify these necessary sign disjuncts. -/
theorem conflict1285 (x : Fin 35 → ℝ)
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
    (h11 : form60 x < 0)
    (h12 : 0 < form41 x)
    (h13 : 0 ≤ form1044 x)
    (h14 : form1100 x ≤ 0)
    (h15 : form1212 x ≤ 0)
    (h16 : 0 ≤ form1313 x)
    (h17 : 0 ≤ form1606 x)
    (h18 : form1740 x ≤ 0)
    : False := by
  unfold form1060 form1020 form1013 form731 form729 form719 form717 form522 form515 form463 form401 form60 form41 form1044 form1100 form1212 form1313 form1606 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 6 * h1 + 8 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 5 * h7 + 1 * h8 + 3 * h9 + 2 * h10 + 1 * h11 + 3 * h12 + 1 * h13 + 1 * h14 + 2 * h15 + 1 * h16 + 1 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1286 would falsify these necessary sign disjuncts. -/
theorem conflict1286 (x : Fin 35 → ℝ)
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
    (h11 : form60 x < 0)
    (h12 : 0 < form41 x)
    (h13 : 0 ≤ form1044 x)
    (h14 : form1100 x ≤ 0)
    (h15 : form1212 x ≤ 0)
    (h16 : 0 ≤ form1313 x)
    (h17 : form1740 x ≤ 0)
    (h18 : 0 ≤ form1757 x)
    : False := by
  unfold form1060 form1020 form1013 form731 form729 form719 form717 form522 form515 form463 form401 form60 form41 form1044 form1100 form1212 form1313 form1740 form1757 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 4 * h1 + 6 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 4 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 1 * h13 + 1 * h14 + 2 * h15 + 1 * h16 + 1 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1287 would falsify these necessary sign disjuncts. -/
theorem conflict1287 (x : Fin 35 → ℝ)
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
    (h10 : 0 < form238 x)
    (h11 : form60 x < 0)
    (h12 : 0 < form41 x)
    (h13 : 0 ≤ form1044 x)
    (h14 : form1100 x ≤ 0)
    (h15 : form1212 x ≤ 0)
    (h16 : form1257 x ≤ 0)
    (h17 : 0 ≤ form1313 x)
    (h18 : form1740 x ≤ 0)
    : False := by
  unfold form1060 form1020 form1013 form731 form729 form719 form717 form522 form515 form463 form238 form60 form41 form1044 form1100 form1212 form1257 form1313 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 6 * h1 + 8 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 2 * h6 + 5 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 3 * h11 + 3 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 3 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1288 would falsify these necessary sign disjuncts. -/
theorem conflict1288 (x : Fin 35 → ℝ)
    (h0 : form1046 x < 0)
    (h1 : form1024 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form620 x)
    (h7 : 0 < form615 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form238 x)
    (h10 : 0 < form41 x)
    (h11 : 0 < form39 x)
    (h12 : form890 x ≤ 0)
    (h13 : form1044 x ≤ 0)
    (h14 : form1065 x ≤ 0)
    (h15 : 0 ≤ form1124 x)
    (h16 : form1191 x ≤ 0)
    (h17 : 0 ≤ form1212 x)
    (h18 : 0 ≤ form1313 x)
    : False := by
  unfold form1046 form1024 form731 form729 form719 form717 form620 form615 form522 form238 form41 form39 form890 form1044 form1065 form1124 form1191 form1212 form1313 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 2 * h12 + 1 * h13 + 1 * h14 + 2 * h15 + 1 * h16 + 1 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1289 would falsify these necessary sign disjuncts. -/
theorem conflict1289 (x : Fin 35 → ℝ)
    (h0 : form1044 x < 0)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : 0 < form913 x)
    (h4 : 0 < form734 x)
    (h5 : 0 < form731 x)
    (h6 : 0 < form729 x)
    (h7 : 0 < form719 x)
    (h8 : 0 < form717 x)
    (h9 : 0 < form689 x)
    (h10 : 0 < form522 x)
    (h11 : 0 < form515 x)
    (h12 : form112 x < 0)
    (h13 : form60 x < 0)
    (h14 : 0 < form41 x)
    (h15 : form1060 x ≤ 0)
    (h16 : form1068 x ≤ 0)
    (h17 : 0 ≤ form1124 x)
    (h18 : 0 ≤ form1218 x)
    : False := by
  unfold form1044 form1020 form1013 form913 form734 form731 form729 form719 form717 form689 form522 form515 form112 form60 form41 form1060 form1068 form1124 form1218 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 3 * h5 + 2 * h6 + 3 * h7 + 2 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 2 * h12 + 1 * h13 + 2 * h14 + 2 * h15 + 1 * h16 + 2 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1290 would falsify these necessary sign disjuncts. -/
theorem conflict1290 (x : Fin 35 → ℝ)
    (h0 : form1024 x < 0)
    (h1 : form1020 x < 0)
    (h2 : form994 x < 0)
    (h3 : form820 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form719 x)
    (h7 : 0 < form717 x)
    (h8 : 0 < form689 x)
    (h9 : form112 x < 0)
    (h10 : form62 x < 0)
    (h11 : 0 < form41 x)
    (h12 : 0 < form39 x)
    (h13 : form1060 x ≤ 0)
    (h14 : 0 ≤ form1092 x)
    (h15 : form1100 x ≤ 0)
    (h16 : form1212 x ≤ 0)
    (h17 : 0 ≤ form1234 x)
    (h18 : 0 ≤ form1375 x)
    : False := by
  unfold form1024 form1020 form994 form820 form731 form729 form719 form717 form689 form112 form62 form41 form39 form1060 form1092 form1100 form1212 form1234 form1375 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 3 * h8 + 1 * h9 + 2 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1291 would falsify these necessary sign disjuncts. -/
theorem conflict1291 (x : Fin 35 → ℝ)
    (h0 : form1024 x < 0)
    (h1 : form1020 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form689 x)
    (h7 : 0 < form515 x)
    (h8 : form112 x < 0)
    (h9 : 0 < form41 x)
    (h10 : 0 < form39 x)
    (h11 : form1060 x ≤ 0)
    (h12 : 0 ≤ form1092 x)
    (h13 : form1100 x ≤ 0)
    (h14 : form1154 x ≤ 0)
    (h15 : form1212 x ≤ 0)
    (h16 : 0 ≤ form1234 x)
    (h17 : 0 ≤ form1313 x)
    (h18 : form1740 x ≤ 0)
    : False := by
  unfold form1024 form1020 form731 form729 form719 form717 form689 form515 form112 form41 form39 form1060 form1092 form1100 form1154 form1212 form1234 form1313 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 6 * h1 + 2 * h2 + 2 * h3 + 4 * h4 + 2 * h5 + 3 * h6 + 1 * h7 + 1 * h8 + 3 * h9 + 4 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 3 * h15 + 3 * h16 + 1 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1292 would falsify these necessary sign disjuncts. -/
theorem conflict1292 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : form807 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form689 x)
    (h8 : 0 < form687 x)
    (h9 : 0 < form522 x)
    (h10 : 0 < form515 x)
    (h11 : form60 x < 0)
    (h12 : 0 < form41 x)
    (h13 : form1028 x ≤ 0)
    (h14 : 0 ≤ form1084 x)
    (h15 : 0 ≤ form1194 x)
    (h16 : form1212 x ≤ 0)
    (h17 : 0 ≤ form1313 x)
    (h18 : 0 ≤ form1757 x)
    : False := by
  unfold form1020 form1013 form807 form731 form729 form719 form717 form689 form687 form522 form515 form60 form41 form1028 form1084 form1194 form1212 form1313 form1757 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 8 * h1 + 2 * h2 + 3 * h3 + 3 * h4 + 1 * h5 + 3 * h6 + 1 * h7 + 3 * h8 + 6 * h9 + 1 * h10 + 2 * h11 + 2 * h12 + 1 * h13 + 1 * h14 + 2 * h15 + 3 * h16 + 1 * h17 + 2 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1293 would falsify these necessary sign disjuncts. -/
theorem conflict1293 (x : Fin 35 → ℝ)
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
    (h14 : form60 x < 0)
    (h15 : 0 < form41 x)
    (h16 : 0 ≤ form1092 x)
    (h17 : form1108 x ≤ 0)
    (h18 : 0 ≤ form1210 x)
    : False := by
  unfold form1020 form1013 form731 form729 form719 form717 form689 form687 form522 form515 form401 form238 form112 form62 form60 form41 form1092 form1108 form1210 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 4 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 2 * h13 + 2 * h14 + 2 * h15 + 1 * h16 + 1 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1294 would falsify these necessary sign disjuncts. -/
theorem conflict1294 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form689 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form238 x)
    (h10 : 0 < form129 x)
    (h11 : form112 x < 0)
    (h12 : form60 x < 0)
    (h13 : 0 < form41 x)
    (h14 : form1060 x ≤ 0)
    (h15 : 0 ≤ form1092 x)
    (h16 : form1100 x ≤ 0)
    (h17 : 0 ≤ form1321 x)
    (h18 : form1740 x ≤ 0)
    : False := by
  unfold form1020 form1013 form731 form729 form719 form717 form689 form522 form515 form238 form129 form112 form60 form41 form1060 form1092 form1100 form1321 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 2 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 1 * h6 + 2 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 2 * h12 + 1 * h13 + 2 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 2 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1295 would falsify these necessary sign disjuncts. -/
theorem conflict1295 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form689 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form41 x)
    (h10 : form1028 x ≤ 0)
    (h11 : form1060 x ≤ 0)
    (h12 : 0 ≤ form1084 x)
    (h13 : form1154 x ≤ 0)
    (h14 : form1212 x ≤ 0)
    (h15 : 0 ≤ form1234 x)
    (h16 : 0 ≤ form1313 x)
    (h17 : 0 ≤ form1384 x)
    (h18 : form1740 x ≤ 0)
    : False := by
  unfold form1020 form1013 form731 form729 form719 form717 form689 form522 form515 form41 form1028 form1060 form1084 form1154 form1212 form1234 form1313 form1384 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 8 * h0 + 12 * h1 + 2 * h2 + 2 * h3 + 4 * h4 + 2 * h5 + 2 * h6 + 5 * h7 + 1 * h8 + 4 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 3 * h14 + 2 * h15 + 1 * h16 + 1 * h17 + 2 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1296 would falsify these necessary sign disjuncts. -/
theorem conflict1296 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form689 x)
    (h7 : 0 < form522 x)
    (h8 : form401 x < 0)
    (h9 : 0 < form375 x)
    (h10 : form112 x < 0)
    (h11 : form62 x < 0)
    (h12 : 0 < form41 x)
    (h13 : form1100 x ≤ 0)
    (h14 : 0 ≤ form1210 x)
    (h15 : form1212 x ≤ 0)
    (h16 : 0 ≤ form1234 x)
    (h17 : form1375 x ≤ 0)
    (h18 : 0 ≤ form1752 x)
    : False := by
  unfold form1020 form1013 form731 form729 form719 form717 form689 form522 form401 form375 form112 form62 form41 form1100 form1210 form1212 form1234 form1375 form1752 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 8 * h0 + 12 * h1 + 1 * h2 + 1 * h3 + 4 * h4 + 1 * h5 + 3 * h6 + 3 * h7 + 2 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 6 * h12 + 1 * h13 + 2 * h14 + 3 * h15 + 4 * h16 + 1 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1297 would falsify these necessary sign disjuncts. -/
theorem conflict1297 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form689 x)
    (h7 : 0 < form522 x)
    (h8 : form401 x < 0)
    (h9 : form112 x < 0)
    (h10 : form62 x < 0)
    (h11 : 0 < form41 x)
    (h12 : form1060 x ≤ 0)
    (h13 : 0 ≤ form1092 x)
    (h14 : form1100 x ≤ 0)
    (h15 : form1212 x ≤ 0)
    (h16 : 0 ≤ form1234 x)
    (h17 : 0 ≤ form1313 x)
    (h18 : form1383 x ≤ 0)
    : False := by
  unfold form1020 form1013 form731 form729 form719 form717 form689 form522 form401 form112 form62 form41 form1060 form1092 form1100 form1212 form1234 form1313 form1383 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 6 * h0 + 8 * h1 + 1 * h2 + 1 * h3 + 4 * h4 + 1 * h5 + 3 * h6 + 2 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 3 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 2 * h15 + 3 * h16 + 1 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1298 would falsify these necessary sign disjuncts. -/
theorem conflict1298 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form463 x)
    (h8 : form401 x < 0)
    (h9 : 0 < form375 x)
    (h10 : form112 x < 0)
    (h11 : form62 x < 0)
    (h12 : form60 x < 0)
    (h13 : 0 < form41 x)
    (h14 : form1028 x ≤ 0)
    (h15 : form1065 x ≤ 0)
    (h16 : 0 ≤ form1124 x)
    (h17 : form1167 x ≤ 0)
    (h18 : 0 ≤ form1313 x)
    : False := by
  unfold form1020 form1013 form731 form729 form719 form717 form522 form463 form401 form375 form112 form62 form60 form41 form1028 form1065 form1124 form1167 form1313 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 8 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 3 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 4 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1299 would falsify these necessary sign disjuncts. -/
theorem conflict1299 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : form807 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form689 x)
    (h6 : 0 < form687 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form463 x)
    (h10 : 0 < form238 x)
    (h11 : 0 < form39 x)
    (h12 : form1044 x ≤ 0)
    (h13 : 0 ≤ form1092 x)
    (h14 : form1226 x ≤ 0)
    (h15 : 0 ≤ form1313 x)
    (h16 : 0 ≤ form1630 x)
    (h17 : form1637 x ≤ 0)
    (h18 : 0 ≤ form1740 x)
    : False := by
  unfold form1020 form807 form731 form729 form717 form689 form687 form522 form515 form463 form238 form39 form1044 form1092 form1226 form1313 form1630 form1637 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 3 * h11 + 3 * h12 + 2 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

#print axioms conflict1299
end E827Upper.Hard34352390144
