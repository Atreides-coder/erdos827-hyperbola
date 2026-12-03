module

public import Proof.HardForms34352390144
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace E827Upper.Hard34352390144
set_option maxHeartbeats 0
set_option maxRecDepth 20000

/-- Falsifying clause 700 would falsify these necessary sign disjuncts. -/
theorem conflict700 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form687 x)
    (h7 : 0 < form522 x)
    (h8 : form80 x < 0)
    (h9 : 0 < form41 x)
    (h10 : form1212 x ≤ 0)
    (h11 : 0 ≤ form1321 x)
    : False := by
  unfold form1020 form1013 form731 form729 form719 form717 form687 form522 form80 form41 form1212 form1321 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 701 would falsify these necessary sign disjuncts. -/
theorem conflict701 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form519 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form41 x)
    (h9 : form1060 x ≤ 0)
    (h10 : 0 ≤ form1194 x)
    (h11 : form1644 x ≤ 0)
    : False := by
  unfold form1020 form1013 form731 form729 form717 form522 form519 form515 form41 form1060 form1194 form1644 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 702 would falsify these necessary sign disjuncts. -/
theorem conflict702 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form463 x)
    (h6 : form401 x < 0)
    (h7 : form60 x < 0)
    (h8 : 0 ≤ form832 x)
    (h9 : form1226 x ≤ 0)
    (h10 : form1228 x ≤ 0)
    (h11 : 0 ≤ form1313 x)
    : False := by
  unfold form1020 form1013 form731 form729 form522 form463 form401 form60 form832 form1226 form1228 form1313 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 703 would falsify these necessary sign disjuncts. -/
theorem conflict703 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form689 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form463 x)
    (h6 : form401 x < 0)
    (h7 : form62 x < 0)
    (h8 : 0 < form41 x)
    (h9 : 0 ≤ form1044 x)
    (h10 : form1212 x ≤ 0)
    (h11 : 0 ≤ form1478 x)
    : False := by
  unfold form1020 form1013 form719 form689 form522 form463 form401 form62 form41 form1044 form1212 form1478 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 4 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 3 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 704 would falsify these necessary sign disjuncts. -/
theorem conflict704 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form41 x)
    (h5 : form1100 x ≤ 0)
    (h6 : 0 ≤ form1210 x)
    (h7 : form1212 x ≤ 0)
    (h8 : 0 ≤ form1234 x)
    (h9 : form1263 x ≤ 0)
    (h10 : form1344 x ≤ 0)
    (h11 : 0 ≤ form1497 x)
    : False := by
  unfold form1020 form1013 form719 form522 form41 form1100 form1210 form1212 form1234 form1263 form1344 form1497 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 4 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 705 would falsify these necessary sign disjuncts. -/
theorem conflict705 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form41 x)
    (h5 : form1100 x ≤ 0)
    (h6 : 0 ≤ form1210 x)
    (h7 : form1212 x ≤ 0)
    (h8 : 0 ≤ form1234 x)
    (h9 : form1263 x ≤ 0)
    (h10 : 0 ≤ form1497 x)
    (h11 : form1630 x ≤ 0)
    : False := by
  unfold form1020 form1013 form719 form522 form41 form1100 form1210 form1212 form1234 form1263 form1497 form1630 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 4 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 706 would falsify these necessary sign disjuncts. -/
theorem conflict706 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form719 x)
    (h3 : form401 x < 0)
    (h4 : 0 < form41 x)
    (h5 : 0 ≤ form1044 x)
    (h6 : form1092 x ≤ 0)
    (h7 : 0 ≤ form1154 x)
    (h8 : 0 ≤ form1194 x)
    (h9 : form1212 x ≤ 0)
    (h10 : 0 ≤ form1234 x)
    (h11 : form1740 x ≤ 0)
    : False := by
  unfold form1020 form1013 form719 form401 form41 form1044 form1092 form1154 form1194 form1212 form1234 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 4 * h1 + 1 * h2 + 1 * h3 + 3 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 707 would falsify these necessary sign disjuncts. -/
theorem conflict707 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form519 x)
    (h4 : 0 < form515 x)
    (h5 : 0 < form463 x)
    (h6 : form401 x < 0)
    (h7 : 0 < form41 x)
    (h8 : form1292 x ≤ 0)
    (h9 : 0 ≤ form1313 x)
    (h10 : form1444 x ≤ 0)
    (h11 : 0 ≤ form1497 x)
    : False := by
  unfold form1020 form1013 form522 form519 form515 form463 form401 form41 form1292 form1313 form1444 form1497 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 6 * h1 + 4 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 708 would falsify these necessary sign disjuncts. -/
theorem conflict708 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form519 x)
    (h4 : 0 < form515 x)
    (h5 : 0 < form463 x)
    (h6 : form401 x < 0)
    (h7 : 0 < form41 x)
    (h8 : form1292 x ≤ 0)
    (h9 : 0 ≤ form1313 x)
    (h10 : form1460 x ≤ 0)
    (h11 : 0 ≤ form1497 x)
    : False := by
  unfold form1020 form1013 form522 form519 form515 form463 form401 form41 form1292 form1313 form1460 form1497 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 4 * h1 + 3 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 709 would falsify these necessary sign disjuncts. -/
theorem conflict709 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form689 x)
    (h2 : 0 < form515 x)
    (h3 : 0 < form238 x)
    (h4 : 0 < form39 x)
    (h5 : 0 ≤ form793 x)
    (h6 : form1044 x ≤ 0)
    (h7 : 0 ≤ form1092 x)
    (h8 : form1226 x ≤ 0)
    (h9 : 0 ≤ form1257 x)
    (h10 : 0 ≤ form1313 x)
    (h11 : form1368 x ≤ 0)
    : False := by
  unfold form1020 form689 form515 form238 form39 form793 form1044 form1092 form1226 form1257 form1313 form1368 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 710 would falsify these necessary sign disjuncts. -/
theorem conflict710 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : form807 x < 0)
    (h2 : 0 < form689 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form238 x)
    (h7 : form62 x < 0)
    (h8 : 0 < form41 x)
    (h9 : 0 ≤ form1584 x)
    (h10 : form1644 x ≤ 0)
    (h11 : form1752 x ≤ 0)
    : False := by
  unfold form1013 form807 form689 form524 form522 form515 form238 form62 form41 form1584 form1644 form1752 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 711 would falsify these necessary sign disjuncts. -/
theorem conflict711 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : form807 x < 0)
    (h2 : 0 < form689 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form515 x)
    (h5 : 0 < form238 x)
    (h6 : form1028 x ≤ 0)
    (h7 : form1263 x ≤ 0)
    (h8 : 0 ≤ form1313 x)
    (h9 : 0 ≤ form1384 x)
    (h10 : 0 ≤ form1497 x)
    (h11 : form1644 x ≤ 0)
    : False := by
  unfold form1013 form807 form689 form522 form515 form238 form1028 form1263 form1313 form1384 form1497 form1644 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 6 * h0 + 2 * h1 + 1 * h2 + 4 * h3 + 2 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 2 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 712 would falsify these necessary sign disjuncts. -/
theorem conflict712 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form687 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form129 x)
    (h7 : form60 x < 0)
    (h8 : 0 < form41 x)
    (h9 : form1028 x ≤ 0)
    (h10 : form1159 x ≤ 0)
    (h11 : 0 ≤ form1584 x)
    : False := by
  unfold form1013 form731 form729 form717 form687 form522 form129 form60 form41 form1028 form1159 form1584 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 713 would falsify these necessary sign disjuncts. -/
theorem conflict713 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form375 x)
    (h6 : 0 < form205 x)
    (h7 : form62 x < 0)
    (h8 : form60 x < 0)
    (h9 : form1226 x ≤ 0)
    (h10 : 0 ≤ form1313 x)
    (h11 : form1406 x ≤ 0)
    : False := by
  unfold form1013 form731 form729 form717 form522 form375 form205 form62 form60 form1226 form1313 form1406 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 714 would falsify these necessary sign disjuncts. -/
theorem conflict714 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : 0 < form689 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form515 x)
    (h5 : form401 x < 0)
    (h6 : 0 < form238 x)
    (h7 : form62 x < 0)
    (h8 : form1100 x ≤ 0)
    (h9 : 0 ≤ form1313 x)
    (h10 : form1644 x ≤ 0)
    (h11 : form1732 x ≤ 0)
    : False := by
  unfold form1013 form689 form524 form522 form515 form401 form238 form62 form1100 form1313 form1644 form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 715 would falsify these necessary sign disjuncts. -/
theorem conflict715 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : 0 < form524 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form515 x)
    (h4 : form401 x < 0)
    (h5 : 0 < form238 x)
    (h6 : form60 x < 0)
    (h7 : 0 < form41 x)
    (h8 : form1084 x ≤ 0)
    (h9 : 0 ≤ form1124 x)
    (h10 : 0 ≤ form1442 x)
    (h11 : form1658 x ≤ 0)
    : False := by
  unfold form1013 form524 form522 form515 form401 form238 form60 form41 form1084 form1124 form1442 form1658 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 716 would falsify these necessary sign disjuncts. -/
theorem conflict716 (x : Fin 35 → ℝ)
    (h0 : form996 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form689 x)
    (h6 : 0 < form524 x)
    (h7 : form112 x < 0)
    (h8 : form62 x < 0)
    (h9 : form1100 x ≤ 0)
    (h10 : form1167 x ≤ 0)
    (h11 : 0 ≤ form1313 x)
    : False := by
  unfold form996 form731 form729 form719 form717 form689 form524 form112 form62 form1100 form1167 form1313 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 717 would falsify these necessary sign disjuncts. -/
theorem conflict717 (x : Fin 35 → ℝ)
    (h0 : form944 x < 0)
    (h1 : form866 x < 0)
    (h2 : 0 < form717 x)
    (h3 : 0 < form375 x)
    (h4 : 0 < form238 x)
    (h5 : form112 x < 0)
    (h6 : 0 < form41 x)
    (h7 : 0 < form39 x)
    (h8 : form1167 x ≤ 0)
    (h9 : 0 ≤ form1191 x)
    (h10 : 0 ≤ form1630 x)
    (h11 : 0 ≤ form1764 x)
    : False := by
  unfold form944 form866 form717 form375 form238 form112 form41 form39 form1167 form1191 form1630 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 718 would falsify these necessary sign disjuncts. -/
theorem conflict718 (x : Fin 35 → ℝ)
    (h0 : form939 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form689 x)
    (h5 : 0 < form687 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form238 x)
    (h9 : form1257 x ≤ 0)
    (h10 : 0 ≤ form1560 x)
    (h11 : form1644 x ≤ 0)
    : False := by
  unfold form939 form731 form729 form717 form689 form687 form522 form515 form238 form1257 form1560 form1644 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 719 would falsify these necessary sign disjuncts. -/
theorem conflict719 (x : Fin 35 → ℝ)
    (h0 : form939 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form687 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form463 x)
    (h7 : 0 < form129 x)
    (h8 : form60 x < 0)
    (h9 : 0 < form41 x)
    (h10 : form1220 x ≤ 0)
    (h11 : 0 ≤ form1560 x)
    : False := by
  unfold form939 form731 form729 form717 form687 form522 form463 form129 form60 form41 form1220 form1560 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 720 would falsify these necessary sign disjuncts. -/
theorem conflict720 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form689 x)
    (h5 : 0 < form687 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form463 x)
    (h9 : form62 x < 0)
    (h10 : form60 x < 0)
    (h11 : form1305 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form689 form687 form524 form522 form463 form62 form60 form1305 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 721 would falsify these necessary sign disjuncts. -/
theorem conflict721 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form689 x)
    (h5 : 0 < form687 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : form62 x < 0)
    (h9 : 0 ≤ form1084 x)
    (h10 : form1212 x ≤ 0)
    (h11 : 0 ≤ form1733 x)
    : False := by
  unfold form731 form729 form719 form717 form689 form687 form524 form522 form62 form1084 form1212 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 722 would falsify these necessary sign disjuncts. -/
theorem conflict722 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form689 x)
    (h5 : 0 < form687 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form519 x)
    (h8 : 0 < form515 x)
    (h9 : form60 x < 0)
    (h10 : 0 ≤ form1297 x)
    (h11 : form1380 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form689 form687 form522 form519 form515 form60 form1297 form1380 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 723 would falsify these necessary sign disjuncts. -/
theorem conflict723 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form689 x)
    (h5 : 0 < form687 x)
    (h6 : 0 < form129 x)
    (h7 : form112 x < 0)
    (h8 : form62 x < 0)
    (h9 : form60 x < 0)
    (h10 : 0 ≤ form1044 x)
    (h11 : form1108 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form689 form687 form129 form112 form62 form60 form1044 form1108 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 724 would falsify these necessary sign disjuncts. -/
theorem conflict724 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form689 x)
    (h5 : 0 < form687 x)
    (h6 : 0 < form129 x)
    (h7 : form112 x < 0)
    (h8 : form62 x < 0)
    (h9 : form60 x < 0)
    (h10 : 0 ≤ form1084 x)
    (h11 : form1108 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form689 form687 form129 form112 form62 form60 form1084 form1108 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 725 would falsify these necessary sign disjuncts. -/
theorem conflict725 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form689 x)
    (h5 : 0 < form687 x)
    (h6 : 0 < form129 x)
    (h7 : form112 x < 0)
    (h8 : form60 x < 0)
    (h9 : 0 < form41 x)
    (h10 : 0 < form39 x)
    (h11 : form1244 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form689 form687 form129 form112 form60 form41 form39 form1244 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 726 would falsify these necessary sign disjuncts. -/
theorem conflict726 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form689 x)
    (h5 : 0 < form687 x)
    (h6 : 0 < form129 x)
    (h7 : form62 x < 0)
    (h8 : form60 x < 0)
    (h9 : 0 < form41 x)
    (h10 : form1068 x ≤ 0)
    (h11 : form1636 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form689 form687 form129 form62 form60 form41 form1068 form1636 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 727 would falsify these necessary sign disjuncts. -/
theorem conflict727 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form689 x)
    (h5 : 0 < form524 x)
    (h6 : form112 x < 0)
    (h7 : form62 x < 0)
    (h8 : form996 x ≤ 0)
    (h9 : form1100 x ≤ 0)
    (h10 : form1167 x ≤ 0)
    (h11 : 0 ≤ form1313 x)
    : False := by
  unfold form731 form729 form719 form717 form689 form524 form112 form62 form996 form1100 form1167 form1313 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 728 would falsify these necessary sign disjuncts. -/
theorem conflict728 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form129 x)
    (h5 : form112 x < 0)
    (h6 : 0 < form92 x)
    (h7 : form80 x < 0)
    (h8 : form78 x < 0)
    (h9 : form60 x < 0)
    (h10 : 0 ≤ form1052 x)
    (h11 : form1108 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form129 form112 form92 form80 form78 form60 form1052 form1108 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 729 would falsify these necessary sign disjuncts. -/
theorem conflict729 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form717 x)
    (h3 : 0 < form689 x)
    (h4 : 0 < form687 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form238 x)
    (h7 : 0 < form129 x)
    (h8 : form1044 x ≤ 0)
    (h9 : 0 ≤ form1092 x)
    (h10 : form1100 x ≤ 0)
    (h11 : form1692 x ≤ 0)
    : False := by
  unfold form731 form729 form717 form689 form687 form515 form238 form129 form1044 form1092 form1100 form1692 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 730 would falsify these necessary sign disjuncts. -/
theorem conflict730 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form689 x)
    (h2 : 0 < form687 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form515 x)
    (h5 : form401 x < 0)
    (h6 : 0 < form238 x)
    (h7 : form112 x < 0)
    (h8 : form62 x < 0)
    (h9 : form60 x < 0)
    (h10 : 0 < form41 x)
    (h11 : 0 ≤ form1724 x)
    : False := by
  unfold form719 form689 form687 form524 form515 form401 form238 form112 form62 form60 form41 form1724 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 731 would falsify these necessary sign disjuncts. -/
theorem conflict731 (x : Fin 35 → ℝ)
    (h0 : 0 < form689 x)
    (h1 : 0 < form687 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form519 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form463 x)
    (h7 : form401 x < 0)
    (h8 : 0 < form238 x)
    (h9 : form112 x < 0)
    (h10 : form60 x < 0)
    (h11 : 0 ≤ form1780 x)
    : False := by
  unfold form689 form687 form524 form522 form519 form515 form463 form401 form238 form112 form60 form1780 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 732 would falsify these necessary sign disjuncts. -/
theorem conflict732 (x : Fin 35 → ℝ)
    (h0 : 0 < form689 x)
    (h1 : 0 < form687 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form519 x)
    (h5 : 0 < form463 x)
    (h6 : 0 < form375 x)
    (h7 : form62 x < 0)
    (h8 : form60 x < 0)
    (h9 : 0 < form41 x)
    (h10 : 0 < form39 x)
    (h11 : form1279 x ≤ 0)
    : False := by
  unfold form689 form687 form524 form522 form519 form463 form375 form62 form60 form41 form39 form1279 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 733 would falsify these necessary sign disjuncts. -/
theorem conflict733 (x : Fin 35 → ℝ)
    (h0 : 0 < form689 x)
    (h1 : 0 < form524 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form519 x)
    (h4 : 0 < form515 x)
    (h5 : 0 < form463 x)
    (h6 : 0 < form375 x)
    (h7 : 0 < form238 x)
    (h8 : form112 x < 0)
    (h9 : form62 x < 0)
    (h10 : 0 < form41 x)
    (h11 : form1041 x ≤ 0)
    : False := by
  unfold form689 form524 form522 form519 form515 form463 form375 form238 form112 form62 form41 form1041 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 734 would falsify these necessary sign disjuncts. -/
theorem conflict734 (x : Fin 35 → ℝ)
    (h0 : 0 < form620 x)
    (h1 : 0 < form615 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form515 x)
    (h4 : 0 < form463 x)
    (h5 : 0 < form375 x)
    (h6 : 0 < form238 x)
    (h7 : 0 < form41 x)
    (h8 : form890 x ≤ 0)
    (h9 : form1630 x ≤ 0)
    (h10 : 0 ≤ form1764 x)
    (h11 : 0 ≤ form1766 x)
    : False := by
  unfold form620 form615 form522 form515 form463 form375 form238 form41 form890 form1630 form1764 form1766 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 735 would falsify these necessary sign disjuncts. -/
theorem conflict735 (x : Fin 35 → ℝ)
    (h0 : 0 < form1765 x)
    (h1 : 0 < form1154 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form463 x)
    (h4 : form401 x < 0)
    (h5 : 0 < form238 x)
    (h6 : 0 < form129 x)
    (h7 : form112 x < 0)
    (h8 : 0 < form41 x)
    (h9 : 0 ≤ form1044 x)
    (h10 : form1100 x ≤ 0)
    (h11 : form1468 x ≤ 0)
    (h12 : form1644 x ≤ 0)
    : False := by
  unfold form1765 form1154 form719 form463 form401 form238 form129 form112 form41 form1044 form1100 form1468 form1644 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 736 would falsify these necessary sign disjuncts. -/
theorem conflict736 (x : Fin 35 → ℝ)
    (h0 : 0 < form1764 x)
    (h1 : form1752 x < 0)
    (h2 : 0 < form620 x)
    (h3 : 0 < form615 x)
    (h4 : 0 < form515 x)
    (h5 : form401 x < 0)
    (h6 : 0 < form375 x)
    (h7 : 0 < form238 x)
    (h8 : form112 x < 0)
    (h9 : 0 < form41 x)
    (h10 : form890 x ≤ 0)
    (h11 : 0 ≤ form1584 x)
    (h12 : 0 ≤ form1765 x)
    : False := by
  unfold form1764 form1752 form620 form615 form515 form401 form375 form238 form112 form41 form890 form1584 form1765 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 737 would falsify these necessary sign disjuncts. -/
theorem conflict737 (x : Fin 35 → ℝ)
    (h0 : 0 < form1757 x)
    (h1 : form1740 x < 0)
    (h2 : 0 < form1154 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form515 x)
    (h5 : 0 < form463 x)
    (h6 : 0 < form129 x)
    (h7 : 0 < form41 x)
    (h8 : 0 ≤ form1044 x)
    (h9 : form1100 x ≤ 0)
    (h10 : form1468 x ≤ 0)
    (h11 : form1630 x ≤ 0)
    (h12 : form1644 x ≤ 0)
    : False := by
  unfold form1757 form1740 form1154 form719 form515 form463 form129 form41 form1044 form1100 form1468 form1630 form1644 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 738 would falsify these necessary sign disjuncts. -/
theorem conflict738 (x : Fin 35 → ℝ)
    (h0 : form1700 x < 0)
    (h1 : 0 < form1383 x)
    (h2 : form1020 x < 0)
    (h3 : 0 < form1013 x)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form515 x)
    (h9 : form60 x < 0)
    (h10 : form1060 x ≤ 0)
    (h11 : form1226 x ≤ 0)
    (h12 : 0 ≤ form1313 x)
    : False := by
  unfold form1700 form1383 form1020 form1013 form731 form729 form717 form522 form515 form60 form1060 form1226 form1313 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 4 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 3 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 739 would falsify these necessary sign disjuncts. -/
theorem conflict739 (x : Fin 35 → ℝ)
    (h0 : form1645 x < 0)
    (h1 : form1060 x < 0)
    (h2 : 0 < form1029 x)
    (h3 : form1020 x < 0)
    (h4 : 0 < form1013 x)
    (h5 : 0 < form731 x)
    (h6 : 0 < form729 x)
    (h7 : 0 < form717 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form510 x)
    (h10 : 0 < form41 x)
    (h11 : form1028 x ≤ 0)
    (h12 : 0 ≤ form1194 x)
    : False := by
  unfold form1645 form1060 form1029 form1020 form1013 form731 form729 form717 form522 form510 form41 form1028 form1194 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 740 would falsify these necessary sign disjuncts. -/
theorem conflict740 (x : Fin 35 → ℝ)
    (h0 : 0 < form1644 x)
    (h1 : form1020 x < 0)
    (h2 : form925 x < 0)
    (h3 : 0 < form615 x)
    (h4 : 0 < form463 x)
    (h5 : 0 < form375 x)
    (h6 : 0 < form238 x)
    (h7 : form112 x < 0)
    (h8 : 0 < form41 x)
    (h9 : 0 < form39 x)
    (h10 : form890 x ≤ 0)
    (h11 : form1167 x ≤ 0)
    (h12 : 0 ≤ form1764 x)
    : False := by
  unfold form1644 form1020 form925 form615 form463 form375 form238 form112 form41 form39 form890 form1167 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 2 * h6 + 1 * h7 + 3 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 2 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 741 would falsify these necessary sign disjuncts. -/
theorem conflict741 (x : Fin 35 → ℝ)
    (h0 : 0 < form1644 x)
    (h1 : form1020 x < 0)
    (h2 : 0 < form615 x)
    (h3 : 0 < form463 x)
    (h4 : 0 < form375 x)
    (h5 : 0 < form238 x)
    (h6 : form112 x < 0)
    (h7 : 0 < form41 x)
    (h8 : 0 < form39 x)
    (h9 : form890 x ≤ 0)
    (h10 : form925 x ≤ 0)
    (h11 : form1167 x ≤ 0)
    (h12 : 0 ≤ form1764 x)
    : False := by
  unfold form1644 form1020 form615 form463 form375 form238 form112 form41 form39 form890 form925 form1167 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 2 * h5 + 1 * h6 + 3 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 2 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 742 would falsify these necessary sign disjuncts. -/
theorem conflict742 (x : Fin 35 → ℝ)
    (h0 : 0 < form1644 x)
    (h1 : 0 < form719 x)
    (h2 : 0 < form689 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : form401 x < 0)
    (h6 : 0 < form41 x)
    (h7 : form1084 x ≤ 0)
    (h8 : 0 ≤ form1124 x)
    (h9 : form1212 x ≤ 0)
    (h10 : 0 ≤ form1442 x)
    (h11 : form1497 x ≤ 0)
    (h12 : 0 ≤ form1630 x)
    : False := by
  unfold form1644 form719 form689 form524 form522 form401 form41 form1084 form1124 form1212 form1442 form1497 form1630 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 743 would falsify these necessary sign disjuncts. -/
theorem conflict743 (x : Fin 35 → ℝ)
    (h0 : form1644 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form689 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form515 x)
    (h6 : form401 x < 0)
    (h7 : 0 < form238 x)
    (h8 : 0 < form41 x)
    (h9 : form1084 x ≤ 0)
    (h10 : 0 ≤ form1124 x)
    (h11 : 0 ≤ form1442 x)
    (h12 : form1658 x ≤ 0)
    : False := by
  unfold form1644 form1013 form689 form524 form522 form515 form401 form238 form41 form1084 form1124 form1442 form1658 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 2 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 744 would falsify these necessary sign disjuncts. -/
theorem conflict744 (x : Fin 35 → ℝ)
    (h0 : 0 < form1606 x)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form689 x)
    (h5 : 0 < form519 x)
    (h6 : 0 < form515 x)
    (h7 : form401 x < 0)
    (h8 : 0 < form238 x)
    (h9 : 0 < form41 x)
    (h10 : form1228 x ≤ 0)
    (h11 : 0 ≤ form1384 x)
    (h12 : form1740 x ≤ 0)
    : False := by
  unfold form1606 form1020 form1013 form719 form689 form519 form515 form401 form238 form41 form1228 form1384 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 2 * h3 + 2 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 745 would falsify these necessary sign disjuncts. -/
theorem conflict745 (x : Fin 35 → ℝ)
    (h0 : form1497 x < 0)
    (h1 : 0 < form1417 x)
    (h2 : 0 < form1101 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form689 x)
    (h6 : 0 < form41 x)
    (h7 : form890 x ≤ 0)
    (h8 : form1044 x ≤ 0)
    (h9 : form1092 x ≤ 0)
    (h10 : 0 ≤ form1212 x)
    (h11 : 0 ≤ form1234 x)
    (h12 : form1740 x ≤ 0)
    : False := by
  unfold form1497 form1417 form1101 form731 form719 form689 form41 form890 form1044 form1092 form1212 form1234 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 2 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 746 would falsify these necessary sign disjuncts. -/
theorem conflict746 (x : Fin 35 → ℝ)
    (h0 : 0 < form1457 x)
    (h1 : form1024 x < 0)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form689 x)
    (h6 : 0 < form687 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form41 x)
    (h9 : 0 ≤ form1044 x)
    (h10 : form1092 x ≤ 0)
    (h11 : form1212 x ≤ 0)
    (h12 : 0 ≤ form1234 x)
    : False := by
  unfold form1457 form1024 form729 form719 form717 form689 form687 form522 form41 form1044 form1092 form1212 form1234 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 747 would falsify these necessary sign disjuncts. -/
theorem conflict747 (x : Fin 35 → ℝ)
    (h0 : form1383 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form689 x)
    (h6 : 0 < form463 x)
    (h7 : 0 < form238 x)
    (h8 : 0 < form129 x)
    (h9 : form112 x < 0)
    (h10 : 0 ≤ form1092 x)
    (h11 : form1100 x ≤ 0)
    (h12 : form1191 x ≤ 0)
    : False := by
  unfold form1383 form731 form729 form719 form717 form689 form463 form238 form129 form112 form1092 form1100 form1191 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 748 would falsify these necessary sign disjuncts. -/
theorem conflict748 (x : Fin 35 → ℝ)
    (h0 : form1344 x < 0)
    (h1 : form1109 x < 0)
    (h2 : 0 < form866 x)
    (h3 : form824 x < 0)
    (h4 : 0 < form522 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form510 x)
    (h7 : 0 < form504 x)
    (h8 : form112 x < 0)
    (h9 : form1060 x ≤ 0)
    (h10 : 0 ≤ form1108 x)
    (h11 : 0 ≤ form1468 x)
    (h12 : 0 ≤ form1584 x)
    : False := by
  unfold form1344 form1109 form866 form824 form522 form515 form510 form504 form112 form1060 form1108 form1468 form1584 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 749 would falsify these necessary sign disjuncts. -/
theorem conflict749 (x : Fin 35 → ℝ)
    (h0 : form1344 x < 0)
    (h1 : form1109 x < 0)
    (h2 : 0 < form866 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form515 x)
    (h5 : 0 < form510 x)
    (h6 : 0 < form504 x)
    (h7 : form112 x < 0)
    (h8 : form824 x ≤ 0)
    (h9 : form1060 x ≤ 0)
    (h10 : 0 ≤ form1108 x)
    (h11 : 0 ≤ form1468 x)
    (h12 : 0 ≤ form1584 x)
    : False := by
  unfold form1344 form1109 form866 form522 form515 form510 form504 form112 form824 form1060 form1108 form1468 form1584 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 750 would falsify these necessary sign disjuncts. -/
theorem conflict750 (x : Fin 35 → ℝ)
    (h0 : form1344 x < 0)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form689 x)
    (h5 : 0 < form41 x)
    (h6 : 0 ≤ form1044 x)
    (h7 : form1092 x ≤ 0)
    (h8 : 0 ≤ form1154 x)
    (h9 : form1212 x ≤ 0)
    (h10 : 0 ≤ form1234 x)
    (h11 : 0 ≤ form1733 x)
    (h12 : form1740 x ≤ 0)
    : False := by
  unfold form1344 form1020 form1013 form719 form689 form41 form1044 form1092 form1154 form1212 form1234 form1733 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 10 * h1 + 10 * h2 + 5 * h3 + 2 * h4 + 6 * h5 + 4 * h6 + 3 * h7 + 1 * h8 + 4 * h9 + 3 * h10 + 1 * h11 + 3 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 751 would falsify these necessary sign disjuncts. -/
theorem conflict751 (x : Fin 35 → ℝ)
    (h0 : form1258 x < 0)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : 0 < form734 x)
    (h4 : 0 < form731 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form41 x)
    (h8 : 0 ≤ form1044 x)
    (h9 : form1092 x ≤ 0)
    (h10 : 0 ≤ form1178 x)
    (h11 : form1212 x ≤ 0)
    (h12 : 0 ≤ form1764 x)
    : False := by
  unfold form1258 form1020 form1013 form734 form731 form719 form522 form41 form1044 form1092 form1178 form1212 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 4 * h1 + 4 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 752 would falsify these necessary sign disjuncts. -/
theorem conflict752 (x : Fin 35 → ℝ)
    (h0 : 0 < form1226 x)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form515 x)
    (h5 : form401 x < 0)
    (h6 : form112 x < 0)
    (h7 : 0 < form41 x)
    (h8 : form1028 x ≤ 0)
    (h9 : form1065 x ≤ 0)
    (h10 : form1084 x ≤ 0)
    (h11 : 0 ≤ form1124 x)
    (h12 : 0 ≤ form1234 x)
    : False := by
  unfold form1226 form1020 form1013 form719 form515 form401 form112 form41 form1028 form1065 form1084 form1124 form1234 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 4 * h1 + 6 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 4 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 2 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 753 would falsify these necessary sign disjuncts. -/
theorem conflict753 (x : Fin 35 → ℝ)
    (h0 : form1212 x < 0)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form687 x)
    (h7 : 0 < form522 x)
    (h8 : form60 x < 0)
    (h9 : 0 ≤ form943 x)
    (h10 : 0 ≤ form1194 x)
    (h11 : form1226 x ≤ 0)
    (h12 : 0 ≤ form1313 x)
    : False := by
  unfold form1212 form1020 form1013 form731 form729 form717 form687 form522 form60 form943 form1194 form1226 form1313 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 4 * h2 + 2 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 3 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 754 would falsify these necessary sign disjuncts. -/
theorem conflict754 (x : Fin 35 → ℝ)
    (h0 : 0 < form1153 x)
    (h1 : form1020 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form689 x)
    (h4 : 0 < form515 x)
    (h5 : 0 < form463 x)
    (h6 : form401 x < 0)
    (h7 : 0 < form238 x)
    (h8 : 0 < form39 x)
    (h9 : form1044 x ≤ 0)
    (h10 : 0 ≤ form1092 x)
    (h11 : form1226 x ≤ 0)
    (h12 : 0 ≤ form1313 x)
    : False := by
  unfold form1153 form1020 form731 form689 form515 form463 form401 form238 form39 form1044 form1092 form1226 form1313 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 755 would falsify these necessary sign disjuncts. -/
theorem conflict755 (x : Fin 35 → ℝ)
    (h0 : form1120 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form689 x)
    (h3 : 0 < form687 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form519 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form463 x)
    (h9 : 0 < form238 x)
    (h10 : form112 x < 0)
    (h11 : form62 x < 0)
    (h12 : form60 x < 0)
    : False := by
  unfold form1120 form719 form689 form687 form524 form522 form519 form515 form463 form238 form112 form62 form60 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 756 would falsify these necessary sign disjuncts. -/
theorem conflict756 (x : Fin 35 → ℝ)
    (h0 : 0 < form1101 x)
    (h1 : form892 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form689 x)
    (h6 : 0 < form687 x)
    (h7 : 0 < form522 x)
    (h8 : form1044 x ≤ 0)
    (h9 : 0 ≤ form1092 x)
    (h10 : 0 ≤ form1218 x)
    (h11 : form1234 x ≤ 0)
    (h12 : 0 ≤ form1740 x)
    : False := by
  unfold form1101 form892 form731 form729 form717 form689 form687 form522 form1044 form1092 form1218 form1234 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 2 * h3 + 2 * h4 + 1 * h5 + 2 * h6 + 2 * h7 + 2 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 757 would falsify these necessary sign disjuncts. -/
theorem conflict757 (x : Fin 35 → ℝ)
    (h0 : 0 < form1101 x)
    (h1 : 0 < form719 x)
    (h2 : 0 < form689 x)
    (h3 : form112 x < 0)
    (h4 : 0 < form39 x)
    (h5 : form890 x ≤ 0)
    (h6 : form1044 x ≤ 0)
    (h7 : form1100 x ≤ 0)
    (h8 : 0 ≤ form1234 x)
    (h9 : form1263 x ≤ 0)
    (h10 : 0 ≤ form1313 x)
    (h11 : form1368 x ≤ 0)
    (h12 : 0 ≤ form1497 x)
    : False := by
  unfold form1101 form719 form689 form112 form39 form890 form1044 form1100 form1234 form1263 form1313 form1368 form1497 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 758 would falsify these necessary sign disjuncts. -/
theorem conflict758 (x : Fin 35 → ℝ)
    (h0 : 0 < form1101 x)
    (h1 : 0 < form515 x)
    (h2 : 0 < form238 x)
    (h3 : form112 x < 0)
    (h4 : 0 < form41 x)
    (h5 : form890 x ≤ 0)
    (h6 : form1092 x ≤ 0)
    (h7 : 0 ≤ form1194 x)
    (h8 : 0 ≤ form1468 x)
    (h9 : 0 ≤ form1497 x)
    (h10 : form1630 x ≤ 0)
    (h11 : form1752 x ≤ 0)
    (h12 : 0 ≤ form1764 x)
    : False := by
  unfold form1101 form515 form238 form112 form41 form890 form1092 form1194 form1468 form1497 form1630 form1752 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 2 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 759 would falsify these necessary sign disjuncts. -/
theorem conflict759 (x : Fin 35 → ℝ)
    (h0 : form1100 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form687 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : form401 x < 0)
    (h9 : form62 x < 0)
    (h10 : form60 x < 0)
    (h11 : 0 ≤ form1313 x)
    (h12 : form1692 x ≤ 0)
    : False := by
  unfold form1100 form1013 form731 form729 form717 form687 form524 form522 form401 form62 form60 form1313 form1692 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 760 would falsify these necessary sign disjuncts. -/
theorem conflict760 (x : Fin 35 → ℝ)
    (h0 : form1086 x < 0)
    (h1 : form995 x < 0)
    (h2 : form879 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form522 x)
    (h7 : form60 x < 0)
    (h8 : 0 < form41 x)
    (h9 : form890 x ≤ 0)
    (h10 : 0 ≤ form1100 x)
    (h11 : 0 ≤ form1566 x)
    (h12 : 0 ≤ form1752 x)
    : False := by
  unfold form1086 form995 form879 form731 form729 form717 form522 form60 form41 form890 form1100 form1566 form1752 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 761 would falsify these necessary sign disjuncts. -/
theorem conflict761 (x : Fin 35 → ℝ)
    (h0 : form1077 x < 0)
    (h1 : form1020 x < 0)
    (h2 : form892 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form687 x)
    (h7 : 0 < form504 x)
    (h8 : 0 < form463 x)
    (h9 : 0 < form129 x)
    (h10 : form60 x < 0)
    (h11 : 0 < form41 x)
    (h12 : 0 ≤ form1028 x)
    : False := by
  unfold form1077 form1020 form892 form731 form729 form717 form687 form504 form463 form129 form60 form41 form1028 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 762 would falsify these necessary sign disjuncts. -/
theorem conflict762 (x : Fin 35 → ℝ)
    (h0 : form1072 x < 0)
    (h1 : 0 < form689 x)
    (h2 : 0 < form687 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form519 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form375 x)
    (h7 : 0 < form238 x)
    (h8 : form112 x < 0)
    (h9 : form62 x < 0)
    (h10 : form60 x < 0)
    (h11 : 0 < form41 x)
    (h12 : 0 < form39 x)
    : False := by
  unfold form1072 form689 form687 form522 form519 form515 form375 form238 form112 form62 form60 form41 form39 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 763 would falsify these necessary sign disjuncts. -/
theorem conflict763 (x : Fin 35 → ℝ)
    (h0 : 0 < form1066 x)
    (h1 : form1060 x < 0)
    (h2 : form1020 x < 0)
    (h3 : 0 < form1013 x)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form719 x)
    (h7 : 0 < form717 x)
    (h8 : 0 < form522 x)
    (h9 : form61 x < 0)
    (h10 : 0 < form41 x)
    (h11 : form1220 x ≤ 0)
    (h12 : 0 ≤ form1313 x)
    : False := by
  unfold form1066 form1060 form1020 form1013 form731 form729 form719 form717 form522 form61 form41 form1220 form1313 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 4 * h2 + 6 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 3 * h8 + 2 * h9 + 3 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 764 would falsify these necessary sign disjuncts. -/
theorem conflict764 (x : Fin 35 → ℝ)
    (h0 : 0 < form1066 x)
    (h1 : form1024 x < 0)
    (h2 : 0 < form719 x)
    (h3 : form401 x < 0)
    (h4 : form62 x < 0)
    (h5 : form60 x < 0)
    (h6 : 0 < form41 x)
    (h7 : 0 < form39 x)
    (h8 : form1065 x ≤ 0)
    (h9 : 0 ≤ form1313 x)
    (h10 : 0 ≤ form1384 x)
    (h11 : form1444 x ≤ 0)
    (h12 : 0 ≤ form1497 x)
    : False := by
  unfold form1066 form1024 form719 form401 form62 form60 form41 form39 form1065 form1313 form1384 form1444 form1497 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 4 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 3 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 765 would falsify these necessary sign disjuncts. -/
theorem conflict765 (x : Fin 35 → ℝ)
    (h0 : 0 < form1066 x)
    (h1 : form1024 x < 0)
    (h2 : 0 < form719 x)
    (h3 : form401 x < 0)
    (h4 : form62 x < 0)
    (h5 : form60 x < 0)
    (h6 : 0 < form41 x)
    (h7 : 0 < form39 x)
    (h8 : form1065 x ≤ 0)
    (h9 : 0 ≤ form1313 x)
    (h10 : 0 ≤ form1384 x)
    (h11 : form1460 x ≤ 0)
    (h12 : 0 ≤ form1497 x)
    : False := by
  unfold form1066 form1024 form719 form401 form62 form60 form41 form39 form1065 form1313 form1384 form1460 form1497 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 4 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 3 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 766 would falsify these necessary sign disjuncts. -/
theorem conflict766 (x : Fin 35 → ℝ)
    (h0 : form1065 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : form401 x < 0)
    (h6 : form62 x < 0)
    (h7 : form60 x < 0)
    (h8 : 0 < form41 x)
    (h9 : 0 ≤ form1066 x)
    (h10 : 0 ≤ form1313 x)
    (h11 : 0 ≤ form1442 x)
    (h12 : form1444 x ≤ 0)
    : False := by
  unfold form1065 form1013 form719 form524 form522 form401 form62 form60 form41 form1066 form1313 form1442 form1444 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 4 * h1 + 1 * h2 + 4 * h3 + 3 * h4 + 1 * h5 + 3 * h6 + 1 * h7 + 2 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 767 would falsify these necessary sign disjuncts. -/
theorem conflict767 (x : Fin 35 → ℝ)
    (h0 : form1060 x < 0)
    (h1 : 0 < form1029 x)
    (h2 : form1020 x < 0)
    (h3 : form892 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form463 x)
    (h9 : 0 < form129 x)
    (h10 : form60 x < 0)
    (h11 : 0 ≤ form1065 x)
    (h12 : form1108 x ≤ 0)
    : False := by
  unfold form1060 form1029 form1020 form892 form731 form729 form717 form522 form463 form129 form60 form1065 form1108 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 768 would falsify these necessary sign disjuncts. -/
theorem conflict768 (x : Fin 35 → ℝ)
    (h0 : form1060 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form129 x)
    (h7 : form60 x < 0)
    (h8 : 0 < form41 x)
    (h9 : form1028 x ≤ 0)
    (h10 : 0 ≤ form1065 x)
    (h11 : form1159 x ≤ 0)
    (h12 : 0 ≤ form1584 x)
    : False := by
  unfold form1060 form1013 form731 form729 form717 form522 form129 form60 form41 form1028 form1065 form1159 form1584 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 769 would falsify these necessary sign disjuncts. -/
theorem conflict769 (x : Fin 35 → ℝ)
    (h0 : form1046 x < 0)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : form892 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form238 x)
    (h9 : 0 < form41 x)
    (h10 : 0 ≤ form1124 x)
    (h11 : form1167 x ≤ 0)
    (h12 : 0 ≤ form1313 x)
    : False := by
  unfold form1046 form1020 form1013 form892 form731 form729 form717 form522 form238 form41 form1124 form1167 form1313 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 4 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 770 would falsify these necessary sign disjuncts. -/
theorem conflict770 (x : Fin 35 → ℝ)
    (h0 : 0 < form1044 x)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : 0 < form890 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form689 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form510 x)
    (h8 : 0 < form463 x)
    (h9 : 0 < form58 x)
    (h10 : form1108 x ≤ 0)
    (h11 : form1212 x ≤ 0)
    (h12 : 0 ≤ form1234 x)
    : False := by
  unfold form1044 form1020 form1013 form890 form719 form689 form515 form510 form463 form58 form1108 form1212 form1234 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 3 * h0 + 4 * h1 + 4 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 3 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 771 would falsify these necessary sign disjuncts. -/
theorem conflict771 (x : Fin 35 → ℝ)
    (h0 : form1037 x < 0)
    (h1 : 0 < form1028 x)
    (h2 : form1020 x < 0)
    (h3 : 0 < form1013 x)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form504 x)
    (h9 : form78 x < 0)
    (h10 : 0 < form41 x)
    (h11 : 0 < form21 x)
    (h12 : 0 ≤ form1194 x)
    : False := by
  unfold form1037 form1028 form1020 form1013 form731 form729 form717 form522 form504 form78 form41 form21 form1194 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 2 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 772 would falsify these necessary sign disjuncts. -/
theorem conflict772 (x : Fin 35 → ℝ)
    (h0 : 0 < form1029 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form687 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form510 x)
    (h9 : form1028 x ≤ 0)
    (h10 : form1065 x ≤ 0)
    (h11 : 0 ≤ form1194 x)
    (h12 : form1644 x ≤ 0)
    : False := by
  unfold form1029 form731 form729 form717 form687 form524 form522 form515 form510 form1028 form1065 form1194 form1644 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 773 would falsify these necessary sign disjuncts. -/
theorem conflict773 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : form939 x < 0)
    (h3 : 0 < form689 x)
    (h4 : 0 < form687 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form519 x)
    (h7 : 0 < form515 x)
    (h8 : form401 x < 0)
    (h9 : 0 < form41 x)
    (h10 : 0 ≤ form1194 x)
    (h11 : form1380 x ≤ 0)
    (h12 : 0 ≤ form1442 x)
    : False := by
  unfold form1020 form1013 form939 form689 form687 form522 form519 form515 form401 form41 form1194 form1380 form1442 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 774 would falsify these necessary sign disjuncts. -/
theorem conflict774 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : form807 x < 0)
    (h3 : 0 < form522 x)
    (h4 : 0 < form515 x)
    (h5 : 0 < form238 x)
    (h6 : form60 x < 0)
    (h7 : 0 < form41 x)
    (h8 : form1100 x ≤ 0)
    (h9 : form1159 x ≤ 0)
    (h10 : 0 ≤ form1313 x)
    (h11 : 0 ≤ form1521 x)
    (h12 : form1740 x ≤ 0)
    : False := by
  unfold form1020 form1013 form807 form522 form515 form238 form60 form41 form1100 form1159 form1313 form1521 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 6 * h1 + 2 * h2 + 4 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 775 would falsify these necessary sign disjuncts. -/
theorem conflict775 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form689 x)
    (h7 : 0 < form687 x)
    (h8 : 0 < form522 x)
    (h9 : form62 x < 0)
    (h10 : 0 < form41 x)
    (h11 : form1212 x ≤ 0)
    (h12 : 0 ≤ form1321 x)
    : False := by
  unfold form1020 form1013 form731 form729 form719 form717 form689 form687 form522 form62 form41 form1212 form1321 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 776 would falsify these necessary sign disjuncts. -/
theorem conflict776 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form519 x)
    (h7 : 0 < form463 x)
    (h8 : form60 x < 0)
    (h9 : form1060 x ≤ 0)
    (h10 : form1226 x ≤ 0)
    (h11 : 0 ≤ form1313 x)
    (h12 : form1645 x ≤ 0)
    : False := by
  unfold form1020 form1013 form731 form729 form717 form522 form519 form463 form60 form1060 form1226 form1313 form1645 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 4 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 3 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 777 would falsify these necessary sign disjuncts. -/
theorem conflict777 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form689 x)
    (h4 : 0 < form522 x)
    (h5 : form401 x < 0)
    (h6 : form112 x < 0)
    (h7 : form62 x < 0)
    (h8 : 0 < form41 x)
    (h9 : form1212 x ≤ 0)
    (h10 : 0 ≤ form1234 x)
    (h11 : 0 ≤ form1497 x)
    (h12 : form1713 x ≤ 0)
    : False := by
  unfold form1020 form1013 form719 form689 form522 form401 form112 form62 form41 form1212 form1234 form1497 form1713 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 6 * h1 + 2 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 3 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 778 would falsify these necessary sign disjuncts. -/
theorem conflict778 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form689 x)
    (h4 : form401 x < 0)
    (h5 : 0 < form41 x)
    (h6 : 0 ≤ form1044 x)
    (h7 : form1092 x ≤ 0)
    (h8 : 0 ≤ form1154 x)
    (h9 : form1212 x ≤ 0)
    (h10 : 0 ≤ form1234 x)
    (h11 : 0 ≤ form1297 x)
    (h12 : form1740 x ≤ 0)
    : False := by
  unfold form1020 form1013 form719 form689 form401 form41 form1044 form1092 form1154 form1212 form1234 form1297 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 6 * h0 + 6 * h1 + 3 * h2 + 1 * h3 + 1 * h4 + 4 * h5 + 2 * h6 + 2 * h7 + 1 * h8 + 2 * h9 + 2 * h10 + 1 * h11 + 2 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 779 would falsify these necessary sign disjuncts. -/
theorem conflict779 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form522 x)
    (h4 : form401 x < 0)
    (h5 : 0 < form41 x)
    (h6 : form1100 x ≤ 0)
    (h7 : 0 ≤ form1210 x)
    (h8 : form1212 x ≤ 0)
    (h9 : 0 ≤ form1234 x)
    (h10 : form1263 x ≤ 0)
    (h11 : 0 ≤ form1497 x)
    (h12 : form1756 x ≤ 0)
    : False := by
  unfold form1020 form1013 form719 form522 form401 form41 form1100 form1210 form1212 form1234 form1263 form1497 form1756 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 4 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 780 would falsify these necessary sign disjuncts. -/
theorem conflict780 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form41 x)
    (h5 : form1100 x ≤ 0)
    (h6 : 0 ≤ form1154 x)
    (h7 : 0 ≤ form1210 x)
    (h8 : form1212 x ≤ 0)
    (h9 : 0 ≤ form1234 x)
    (h10 : form1263 x ≤ 0)
    (h11 : form1630 x ≤ 0)
    (h12 : 0 ≤ form1752 x)
    : False := by
  unfold form1020 form1013 form719 form522 form41 form1100 form1154 form1210 form1212 form1234 form1263 form1630 form1752 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 4 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 781 would falsify these necessary sign disjuncts. -/
theorem conflict781 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form687 x)
    (h5 : form401 x < 0)
    (h6 : form62 x < 0)
    (h7 : form60 x < 0)
    (h8 : 0 < form41 x)
    (h9 : 0 < form39 x)
    (h10 : 0 ≤ form1313 x)
    (h11 : form1444 x ≤ 0)
    (h12 : 0 ≤ form1584 x)
    : False := by
  unfold form1020 form731 form729 form717 form687 form401 form62 form60 form41 form39 form1313 form1444 form1584 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 2 * h8 + 3 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 782 would falsify these necessary sign disjuncts. -/
theorem conflict782 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form687 x)
    (h5 : form401 x < 0)
    (h6 : form62 x < 0)
    (h7 : form60 x < 0)
    (h8 : 0 < form41 x)
    (h9 : 0 < form39 x)
    (h10 : 0 ≤ form1313 x)
    (h11 : form1460 x ≤ 0)
    (h12 : 0 ≤ form1584 x)
    : False := by
  unfold form1020 form731 form729 form717 form687 form401 form62 form60 form41 form39 form1313 form1460 form1584 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 2 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 783 would falsify these necessary sign disjuncts. -/
theorem conflict783 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form689 x)
    (h2 : 0 < form515 x)
    (h3 : 0 < form463 x)
    (h4 : 0 < form238 x)
    (h5 : form112 x < 0)
    (h6 : 0 < form41 x)
    (h7 : 0 < form39 x)
    (h8 : 0 ≤ form1497 x)
    (h9 : form1630 x ≤ 0)
    (h10 : form1644 x ≤ 0)
    (h11 : form1713 x ≤ 0)
    (h12 : 0 ≤ form1764 x)
    : False := by
  unfold form1020 form689 form515 form463 form238 form112 form41 form39 form1497 form1630 form1644 form1713 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 3 * h2 + 1 * h3 + 3 * h4 + 1 * h5 + 2 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 2 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 784 would falsify these necessary sign disjuncts. -/
theorem conflict784 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form515 x)
    (h2 : 0 < form463 x)
    (h3 : 0 < form238 x)
    (h4 : form112 x < 0)
    (h5 : form60 x < 0)
    (h6 : 0 < form41 x)
    (h7 : 0 < form39 x)
    (h8 : form1159 x ≤ 0)
    (h9 : 0 ≤ form1497 x)
    (h10 : 0 ≤ form1566 x)
    (h11 : form1630 x ≤ 0)
    (h12 : 0 ≤ form1764 x)
    : False := by
  unfold form1020 form515 form463 form238 form112 form60 form41 form39 form1159 form1497 form1566 form1630 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 2 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 785 would falsify these necessary sign disjuncts. -/
theorem conflict785 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form687 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form129 x)
    (h7 : form60 x < 0)
    (h8 : 0 < form41 x)
    (h9 : form1028 x ≤ 0)
    (h10 : form1159 x ≤ 0)
    (h11 : 0 ≤ form1194 x)
    (h12 : 0 ≤ form1560 x)
    : False := by
  unfold form1013 form731 form729 form717 form687 form522 form129 form60 form41 form1028 form1159 form1194 form1560 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 2 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 786 would falsify these necessary sign disjuncts. -/
theorem conflict786 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : 0 < form689 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form515 x)
    (h5 : form401 x < 0)
    (h6 : 0 < form238 x)
    (h7 : form62 x < 0)
    (h8 : form1212 x ≤ 0)
    (h9 : 0 ≤ form1313 x)
    (h10 : 0 ≤ form1442 x)
    (h11 : form1466 x ≤ 0)
    (h12 : 0 ≤ form1468 x)
    : False := by
  unfold form1013 form689 form524 form522 form515 form401 form238 form62 form1212 form1313 form1442 form1466 form1468 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 787 would falsify these necessary sign disjuncts. -/
theorem conflict787 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : 0 < form689 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form515 x)
    (h5 : form401 x < 0)
    (h6 : 0 < form238 x)
    (h7 : 0 < form41 x)
    (h8 : form1084 x ≤ 0)
    (h9 : 0 ≤ form1124 x)
    (h10 : 0 ≤ form1442 x)
    (h11 : form1644 x ≤ 0)
    (h12 : form1658 x ≤ 0)
    : False := by
  unfold form1013 form689 form524 form522 form515 form401 form238 form41 form1084 form1124 form1442 form1644 form1658 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 2 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 788 would falsify these necessary sign disjuncts. -/
theorem conflict788 (x : Fin 35 → ℝ)
    (h0 : 0 < form1006 x)
    (h1 : 0 < form881 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form689 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form238 x)
    (h7 : form112 x < 0)
    (h8 : 0 < form41 x)
    (h9 : 0 ≤ form1044 x)
    (h10 : form1167 x ≤ 0)
    (h11 : form1752 x ≤ 0)
    (h12 : 0 ≤ form1764 x)
    : False := by
  unfold form1006 form881 form719 form689 form524 form515 form238 form112 form41 form1044 form1167 form1752 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 3 * h3 + 2 * h4 + 3 * h5 + 4 * h6 + 4 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 4 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 789 would falsify these necessary sign disjuncts. -/
theorem conflict789 (x : Fin 35 → ℝ)
    (h0 : form939 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form689 x)
    (h3 : 0 < form687 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form463 x)
    (h7 : form401 x < 0)
    (h8 : form62 x < 0)
    (h9 : 0 < form41 x)
    (h10 : 0 ≤ form1044 x)
    (h11 : form1212 x ≤ 0)
    (h12 : 0 ≤ form1239 x)
    : False := by
  unfold form939 form719 form689 form687 form524 form522 form463 form401 form62 form41 form1044 form1212 form1239 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 790 would falsify these necessary sign disjuncts. -/
theorem conflict790 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form689 x)
    (h5 : 0 < form687 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form238 x)
    (h10 : form62 x < 0)
    (h11 : form1212 x ≤ 0)
    (h12 : 0 ≤ form1537 x)
    : False := by
  unfold form731 form729 form719 form717 form689 form687 form524 form522 form515 form238 form62 form1212 form1537 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 791 would falsify these necessary sign disjuncts. -/
theorem conflict791 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form689 x)
    (h5 : 0 < form687 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form463 x)
    (h9 : 0 < form129 x)
    (h10 : form62 x < 0)
    (h11 : form60 x < 0)
    (h12 : form1628 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form689 form687 form524 form522 form463 form129 form62 form60 form1628 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 792 would falsify these necessary sign disjuncts. -/
theorem conflict792 (x : Fin 35 → ℝ)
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
    (h10 : form112 x < 0)
    (h11 : form60 x < 0)
    (h12 : form1098 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form689 form687 form522 form519 form515 form463 form112 form60 form1098 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 793 would falsify these necessary sign disjuncts. -/
theorem conflict793 (x : Fin 35 → ℝ)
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
    (h10 : form60 x < 0)
    (h11 : 0 < form41 x)
    (h12 : form1548 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form689 form687 form515 form238 form129 form112 form60 form41 form1548 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 794 would falsify these necessary sign disjuncts. -/
theorem conflict794 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form689 x)
    (h5 : 0 < form687 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form238 x)
    (h8 : form112 x < 0)
    (h9 : 0 < form110 x)
    (h10 : form60 x < 0)
    (h11 : form1076 x ≤ 0)
    (h12 : 0 ≤ form1124 x)
    : False := by
  unfold form731 form729 form719 form717 form689 form687 form515 form238 form112 form110 form60 form1076 form1124 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 795 would falsify these necessary sign disjuncts. -/
theorem conflict795 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form689 x)
    (h5 : 0 < form687 x)
    (h6 : 0 < form129 x)
    (h7 : form112 x < 0)
    (h8 : form62 x < 0)
    (h9 : form60 x < 0)
    (h10 : 0 < form41 x)
    (h11 : 0 < form39 x)
    (h12 : form1140 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form689 form687 form129 form112 form62 form60 form41 form39 form1140 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 796 would falsify these necessary sign disjuncts. -/
theorem conflict796 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : form401 x < 0)
    (h5 : form93 x < 0)
    (h6 : form62 x < 0)
    (h7 : 0 < form18 x)
    (h8 : form1060 x ≤ 0)
    (h9 : 0 ≤ form1084 x)
    (h10 : form1100 x ≤ 0)
    (h11 : 0 ≤ form1313 x)
    (h12 : 0 ≤ form1765 x)
    : False := by
  unfold form731 form729 form719 form717 form401 form93 form62 form18 form1060 form1084 form1100 form1313 form1765 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 797 would falsify these necessary sign disjuncts. -/
theorem conflict797 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form717 x)
    (h3 : 0 < form689 x)
    (h4 : 0 < form687 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form238 x)
    (h8 : 0 < form39 x)
    (h9 : form1044 x ≤ 0)
    (h10 : 0 ≤ form1092 x)
    (h11 : 0 ≤ form1210 x)
    (h12 : form1226 x ≤ 0)
    : False := by
  unfold form731 form729 form717 form689 form687 form522 form515 form238 form39 form1044 form1092 form1210 form1226 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 2 * h7 + 1 * h8 + 2 * h9 + 2 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 798 would falsify these necessary sign disjuncts. -/
theorem conflict798 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form717 x)
    (h3 : 0 < form689 x)
    (h4 : 0 < form687 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form238 x)
    (h8 : 0 < form39 x)
    (h9 : form1257 x ≤ 0)
    (h10 : 0 ≤ form1497 x)
    (h11 : form1644 x ≤ 0)
    (h12 : form1658 x ≤ 0)
    : False := by
  unfold form731 form729 form717 form689 form687 form522 form515 form238 form39 form1257 form1497 form1644 form1658 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 799 would falsify these necessary sign disjuncts. -/
theorem conflict799 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form717 x)
    (h3 : 0 < form689 x)
    (h4 : 0 < form687 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form39 x)
    (h7 : 0 < form11 x)
    (h8 : form1044 x ≤ 0)
    (h9 : 0 ≤ form1092 x)
    (h10 : 0 ≤ form1100 x)
    (h11 : form1226 x ≤ 0)
    (h12 : 0 ≤ form1351 x)
    : False := by
  unfold form731 form729 form717 form689 form687 form522 form39 form11 form1044 form1092 form1100 form1226 form1351 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 2 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

#print axioms conflict799
end E827Upper.Hard34352390144
