module

public import Proof.HardForms34352390144
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace E827Upper.Hard34352390144
set_option maxHeartbeats 0
set_option maxRecDepth 20000

/-- Falsifying clause 500 would falsify these necessary sign disjuncts. -/
theorem conflict500 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form689 x)
    (h2 : 0 < form687 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form515 x)
    (h5 : 0 < form238 x)
    (h6 : form62 x < 0)
    (h7 : form1212 x ≤ 0)
    (h8 : 0 ≤ form1532 x)
    : False := by
  unfold form719 form689 form687 form524 form515 form238 form62 form1212 form1532 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 501 would falsify these necessary sign disjuncts. -/
theorem conflict501 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form689 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form519 x)
    (h4 : 0 < form515 x)
    (h5 : 0 < form463 x)
    (h6 : 0 < form238 x)
    (h7 : form112 x < 0)
    (h8 : form1050 x ≤ 0)
    : False := by
  unfold form719 form689 form522 form519 form515 form463 form238 form112 form1050 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 502 would falsify these necessary sign disjuncts. -/
theorem conflict502 (x : Fin 35 → ℝ)
    (h0 : 0 < form689 x)
    (h1 : 0 < form687 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form519 x)
    (h5 : 0 < form463 x)
    (h6 : form62 x < 0)
    (h7 : form60 x < 0)
    (h8 : form1303 x ≤ 0)
    : False := by
  unfold form689 form687 form524 form522 form519 form463 form62 form60 form1303 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 503 would falsify these necessary sign disjuncts. -/
theorem conflict503 (x : Fin 35 → ℝ)
    (h0 : 0 < form689 x)
    (h1 : 0 < form524 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form519 x)
    (h4 : 0 < form515 x)
    (h5 : 0 < form463 x)
    (h6 : 0 < form238 x)
    (h7 : form112 x < 0)
    (h8 : form1049 x ≤ 0)
    : False := by
  unfold form689 form524 form522 form519 form515 form463 form238 form112 form1049 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 504 would falsify these necessary sign disjuncts. -/
theorem conflict504 (x : Fin 35 → ℝ)
    (h0 : 0 < form689 x)
    (h1 : 0 < form524 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form519 x)
    (h4 : 0 < form463 x)
    (h5 : 0 < form375 x)
    (h6 : form62 x < 0)
    (h7 : 0 < form41 x)
    (h8 : form1367 x ≤ 0)
    : False := by
  unfold form689 form524 form522 form519 form463 form375 form62 form41 form1367 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 505 would falsify these necessary sign disjuncts. -/
theorem conflict505 (x : Fin 35 → ℝ)
    (h0 : 0 < form689 x)
    (h1 : 0 < form522 x)
    (h2 : 0 < form519 x)
    (h3 : 0 < form515 x)
    (h4 : 0 < form238 x)
    (h5 : form112 x < 0)
    (h6 : form1060 x ≤ 0)
    (h7 : 0 ≤ form1452 x)
    (h8 : form1644 x ≤ 0)
    : False := by
  unfold form689 form522 form519 form515 form238 form112 form1060 form1452 form1644 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 506 would falsify these necessary sign disjuncts. -/
theorem conflict506 (x : Fin 35 → ℝ)
    (h0 : 0 < form689 x)
    (h1 : 0 < form519 x)
    (h2 : 0 < form515 x)
    (h3 : 0 < form375 x)
    (h4 : 0 < form238 x)
    (h5 : form112 x < 0)
    (h6 : form62 x < 0)
    (h7 : 0 < form41 x)
    (h8 : form1033 x ≤ 0)
    : False := by
  unfold form689 form519 form515 form375 form238 form112 form62 form41 form1033 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 507 would falsify these necessary sign disjuncts. -/
theorem conflict507 (x : Fin 35 → ℝ)
    (h0 : 0 < form689 x)
    (h1 : 0 < form515 x)
    (h2 : form401 x < 0)
    (h3 : 0 < form375 x)
    (h4 : 0 < form238 x)
    (h5 : 0 < form175 x)
    (h6 : form112 x < 0)
    (h7 : 0 ≤ form1092 x)
    (h8 : 0 ≤ form1766 x)
    : False := by
  unfold form689 form515 form401 form375 form238 form175 form112 form1092 form1766 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 508 would falsify these necessary sign disjuncts. -/
theorem conflict508 (x : Fin 35 → ℝ)
    (h0 : 0 < form689 x)
    (h1 : 0 < form515 x)
    (h2 : 0 < form238 x)
    (h3 : 0 < form175 x)
    (h4 : form62 x < 0)
    (h5 : 0 ≤ form1044 x)
    (h6 : 0 ≤ form1606 x)
    (h7 : form1630 x ≤ 0)
    (h8 : form1644 x ≤ 0)
    : False := by
  unfold form689 form515 form238 form175 form62 form1044 form1606 form1630 form1644 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 509 would falsify these necessary sign disjuncts. -/
theorem conflict509 (x : Fin 35 → ℝ)
    (h0 : 0 < form620 x)
    (h1 : 0 < form615 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form463 x)
    (h4 : 0 < form375 x)
    (h5 : 0 < form41 x)
    (h6 : form890 x ≤ 0)
    (h7 : form1066 x ≤ 0)
    (h8 : 0 ≤ form1764 x)
    : False := by
  unfold form620 form615 form522 form463 form375 form41 form890 form1066 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 510 would falsify these necessary sign disjuncts. -/
theorem conflict510 (x : Fin 35 → ℝ)
    (h0 : 0 < form524 x)
    (h1 : 0 < form522 x)
    (h2 : 0 < form519 x)
    (h3 : 0 < form463 x)
    (h4 : 0 < form175 x)
    (h5 : form62 x < 0)
    (h6 : 0 ≤ form1052 x)
    (h7 : form1065 x ≤ 0)
    (h8 : form1191 x ≤ 0)
    : False := by
  unfold form524 form522 form519 form463 form175 form62 form1052 form1065 form1191 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 511 would falsify these necessary sign disjuncts. -/
theorem conflict511 (x : Fin 35 → ℝ)
    (h0 : 0 < form524 x)
    (h1 : 0 < form515 x)
    (h2 : form401 x < 0)
    (h3 : 0 < form238 x)
    (h4 : 0 < form41 x)
    (h5 : form1084 x ≤ 0)
    (h6 : 0 ≤ form1124 x)
    (h7 : 0 ≤ form1584 x)
    (h8 : form1752 x ≤ 0)
    : False := by
  unfold form524 form515 form401 form238 form41 form1084 form1124 form1584 form1752 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 512 would falsify these necessary sign disjuncts. -/
theorem conflict512 (x : Fin 35 → ℝ)
    (h0 : 0 < form522 x)
    (h1 : 0 < form515 x)
    (h2 : 0 < form463 x)
    (h3 : 0 < form238 x)
    (h4 : 0 < form39 x)
    (h5 : form1368 x ≤ 0)
    (h6 : 0 ≤ form1497 x)
    (h7 : form1644 x ≤ 0)
    (h8 : form1658 x ≤ 0)
    : False := by
  unfold form522 form515 form463 form238 form39 form1368 form1497 form1644 form1658 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 513 would falsify these necessary sign disjuncts. -/
theorem conflict513 (x : Fin 35 → ℝ)
    (h0 : 0 < form515 x)
    (h1 : 0 < form238 x)
    (h2 : 0 < form39 x)
    (h3 : 0 ≤ form1384 x)
    (h4 : 0 ≤ form1497 x)
    (h5 : form1630 x ≤ 0)
    (h6 : form1644 x ≤ 0)
    (h7 : form1658 x ≤ 0)
    (h8 : 0 ≤ form1764 x)
    : False := by
  unfold form515 form238 form39 form1384 form1497 form1630 form1644 form1658 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 514 would falsify these necessary sign disjuncts. -/
theorem conflict514 (x : Fin 35 → ℝ)
    (h0 : 0 < form1758 x)
    (h1 : form929 x < 0)
    (h2 : 0 < form615 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form463 x)
    (h5 : form401 x < 0)
    (h6 : 0 < form375 x)
    (h7 : 0 < form238 x)
    (h8 : 0 < form41 x)
    (h9 : form890 x ≤ 0)
    : False := by
  unfold form1758 form929 form615 form522 form463 form401 form375 form238 form41 form890 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 2 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 515 would falsify these necessary sign disjuncts. -/
theorem conflict515 (x : Fin 35 → ℝ)
    (h0 : 0 < form1758 x)
    (h1 : 0 < form689 x)
    (h2 : 0 < form620 x)
    (h3 : 0 < form515 x)
    (h4 : form401 x < 0)
    (h5 : 0 < form375 x)
    (h6 : 0 < form238 x)
    (h7 : 0 < form175 x)
    (h8 : form112 x < 0)
    (h9 : 0 ≤ form1092 x)
    : False := by
  unfold form1758 form689 form620 form515 form401 form375 form238 form175 form112 form1092 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 516 would falsify these necessary sign disjuncts. -/
theorem conflict516 (x : Fin 35 → ℝ)
    (h0 : form1753 x < 0)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form689 x)
    (h6 : form62 x < 0)
    (h7 : 0 < form41 x)
    (h8 : form1210 x ≤ 0)
    (h9 : 0 ≤ form1450 x)
    : False := by
  unfold form1753 form1020 form1013 form731 form719 form689 form62 form41 form1210 form1450 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 2 * h6 + 2 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 517 would falsify these necessary sign disjuncts. -/
theorem conflict517 (x : Fin 35 → ℝ)
    (h0 : form1753 x < 0)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form689 x)
    (h6 : form62 x < 0)
    (h7 : 0 < form41 x)
    (h8 : form1210 x ≤ 0)
    (h9 : 0 ≤ form1529 x)
    : False := by
  unfold form1753 form1020 form1013 form731 form719 form689 form62 form41 form1210 form1529 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 518 would falsify these necessary sign disjuncts. -/
theorem conflict518 (x : Fin 35 → ℝ)
    (h0 : form1753 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form689 x)
    (h3 : 0 < form515 x)
    (h4 : 0 < form238 x)
    (h5 : form60 x < 0)
    (h6 : 0 ≤ form1052 x)
    (h7 : form1084 x ≤ 0)
    (h8 : 0 ≤ form1159 x)
    (h9 : form1502 x ≤ 0)
    : False := by
  unfold form1753 form731 form689 form515 form238 form60 form1052 form1084 form1159 form1502 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 519 would falsify these necessary sign disjuncts. -/
theorem conflict519 (x : Fin 35 → ℝ)
    (h0 : form1740 x < 0)
    (h1 : 0 < form1316 x)
    (h2 : 0 < form1101 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form689 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form238 x)
    (h7 : 0 < form41 x)
    (h8 : form890 x ≤ 0)
    (h9 : form1044 x ≤ 0)
    : False := by
  unfold form1740 form1316 form1101 form719 form689 form515 form238 form41 form890 form1044 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 520 would falsify these necessary sign disjuncts. -/
theorem conflict520 (x : Fin 35 → ℝ)
    (h0 : form1740 x < 0)
    (h1 : 0 < form1316 x)
    (h2 : form1020 x < 0)
    (h3 : 0 < form1013 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form689 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form238 x)
    (h8 : 0 < form41 x)
    (h9 : form1212 x ≤ 0)
    : False := by
  unfold form1740 form1316 form1020 form1013 form719 form689 form515 form238 form41 form1212 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 521 would falsify these necessary sign disjuncts. -/
theorem conflict521 (x : Fin 35 → ℝ)
    (h0 : form1740 x < 0)
    (h1 : form1124 x < 0)
    (h2 : 0 < form1044 x)
    (h3 : form1020 x < 0)
    (h4 : 0 < form1013 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form689 x)
    (h7 : 0 < form41 x)
    (h8 : form1212 x ≤ 0)
    (h9 : 0 ≤ form1234 x)
    : False := by
  unfold form1740 form1124 form1044 form1020 form1013 form719 form689 form41 form1212 form1234 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 522 would falsify these necessary sign disjuncts. -/
theorem conflict522 (x : Fin 35 → ℝ)
    (h0 : form1740 x < 0)
    (h1 : 0 < form1101 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form689 x)
    (h4 : 0 < form515 x)
    (h5 : 0 < form238 x)
    (h6 : 0 < form41 x)
    (h7 : form890 x ≤ 0)
    (h8 : form1044 x ≤ 0)
    (h9 : 0 ≤ form1316 x)
    : False := by
  unfold form1740 form1101 form719 form689 form515 form238 form41 form890 form1044 form1316 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 523 would falsify these necessary sign disjuncts. -/
theorem conflict523 (x : Fin 35 → ℝ)
    (h0 : form1740 x < 0)
    (h1 : 0 < form689 x)
    (h2 : 0 < form515 x)
    (h3 : 0 < form238 x)
    (h4 : 0 < form39 x)
    (h5 : 0 ≤ form1316 x)
    (h6 : 0 ≤ form1497 x)
    (h7 : form1630 x ≤ 0)
    (h8 : form1644 x ≤ 0)
    (h9 : form1658 x ≤ 0)
    : False := by
  unfold form1740 form689 form515 form238 form39 form1316 form1497 form1630 form1644 form1658 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 3 * h2 + 3 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 524 would falsify these necessary sign disjuncts. -/
theorem conflict524 (x : Fin 35 → ℝ)
    (h0 : 0 < form1644 x)
    (h1 : form944 x < 0)
    (h2 : 0 < form717 x)
    (h3 : 0 < form375 x)
    (h4 : 0 < form238 x)
    (h5 : form112 x < 0)
    (h6 : 0 < form41 x)
    (h7 : form1167 x ≤ 0)
    (h8 : 0 ≤ form1468 x)
    (h9 : 0 ≤ form1764 x)
    : False := by
  unfold form1644 form944 form717 form375 form238 form112 form41 form1167 form1468 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 525 would falsify these necessary sign disjuncts. -/
theorem conflict525 (x : Fin 35 → ℝ)
    (h0 : 0 < form1630 x)
    (h1 : form866 x < 0)
    (h2 : 0 < form620 x)
    (h3 : 0 < form615 x)
    (h4 : 0 < form375 x)
    (h5 : 0 < form41 x)
    (h6 : 0 < form39 x)
    (h7 : form890 x ≤ 0)
    (h8 : form1065 x ≤ 0)
    (h9 : form1644 x ≤ 0)
    : False := by
  unfold form1630 form866 form620 form615 form375 form41 form39 form890 form1065 form1644 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 526 would falsify these necessary sign disjuncts. -/
theorem conflict526 (x : Fin 35 → ℝ)
    (h0 : 0 < form1630 x)
    (h1 : 0 < form719 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form463 x)
    (h4 : form112 x < 0)
    (h5 : form60 x < 0)
    (h6 : 0 < form39 x)
    (h7 : form1368 x ≤ 0)
    (h8 : 0 ≤ form1497 x)
    (h9 : form1658 x ≤ 0)
    : False := by
  unfold form1630 form719 form522 form463 form112 form60 form39 form1368 form1497 form1658 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 527 would falsify these necessary sign disjuncts. -/
theorem conflict527 (x : Fin 35 → ℝ)
    (h0 : form1584 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form519 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form463 x)
    (h7 : form112 x < 0)
    (h8 : form1065 x ≤ 0)
    (h9 : 0 ≤ form1607 x)
    : False := by
  unfold form1584 form719 form524 form522 form519 form515 form463 form112 form1065 form1607 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 2 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 528 would falsify these necessary sign disjuncts. -/
theorem conflict528 (x : Fin 35 → ℝ)
    (h0 : form1584 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form519 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form463 x)
    (h7 : form112 x < 0)
    (h8 : form1065 x ≤ 0)
    (h9 : 0 ≤ form1631 x)
    : False := by
  unfold form1584 form719 form524 form522 form519 form515 form463 form112 form1065 form1631 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 529 would falsify these necessary sign disjuncts. -/
theorem conflict529 (x : Fin 35 → ℝ)
    (h0 : form1497 x < 0)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form689 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form238 x)
    (h7 : 0 < form41 x)
    (h8 : 0 ≤ form1418 x)
    (h9 : form1740 x ≤ 0)
    : False := by
  unfold form1497 form1020 form1013 form719 form689 form515 form238 form41 form1418 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 2 * h4 + 2 * h5 + 2 * h6 + 2 * h7 + 1 * h8 + 2 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 530 would falsify these necessary sign disjuncts. -/
theorem conflict530 (x : Fin 35 → ℝ)
    (h0 : form1466 x < 0)
    (h1 : form1024 x < 0)
    (h2 : 0 < form522 x)
    (h3 : form401 x < 0)
    (h4 : form62 x < 0)
    (h5 : form60 x < 0)
    (h6 : 0 < form41 x)
    (h7 : 0 < form39 x)
    (h8 : 0 ≤ form1313 x)
    (h9 : 0 ≤ form1442 x)
    : False := by
  unfold form1466 form1024 form522 form401 form62 form60 form41 form39 form1313 form1442 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 531 would falsify these necessary sign disjuncts. -/
theorem conflict531 (x : Fin 35 → ℝ)
    (h0 : 0 < form1441 x)
    (h1 : form939 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form689 x)
    (h5 : 0 < form687 x)
    (h6 : 0 < form129 x)
    (h7 : form62 x < 0)
    (h8 : 0 < form41 x)
    (h9 : form1220 x ≤ 0)
    : False := by
  unfold form1441 form939 form731 form719 form689 form687 form129 form62 form41 form1220 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 532 would falsify these necessary sign disjuncts. -/
theorem conflict532 (x : Fin 35 → ℝ)
    (h0 : 0 < form1417 x)
    (h1 : 0 < form1013 x)
    (h2 : form939 x < 0)
    (h3 : form807 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form687 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : form60 x < 0)
    (h9 : 0 ≤ form1194 x)
    : False := by
  unfold form1417 form1013 form939 form807 form731 form687 form524 form522 form60 form1194 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 533 would falsify these necessary sign disjuncts. -/
theorem conflict533 (x : Fin 35 → ℝ)
    (h0 : form1366 x < 0)
    (h1 : 0 < form620 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form519 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form463 x)
    (h7 : 0 < form375 x)
    (h8 : form62 x < 0)
    (h9 : 0 < form41 x)
    : False := by
  unfold form1366 form620 form524 form522 form519 form515 form463 form375 form62 form41 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 534 would falsify these necessary sign disjuncts. -/
theorem conflict534 (x : Fin 35 → ℝ)
    (h0 : form1344 x < 0)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form522 x)
    (h5 : form1212 x ≤ 0)
    (h6 : 0 ≤ form1234 x)
    (h7 : 0 ≤ form1313 x)
    (h8 : form1466 x ≤ 0)
    (h9 : 0 ≤ form1497 x)
    : False := by
  unfold form1344 form1020 form1013 form719 form522 form1212 form1234 form1313 form1466 form1497 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 4 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 535 would falsify these necessary sign disjuncts. -/
theorem conflict535 (x : Fin 35 → ℝ)
    (h0 : form1344 x < 0)
    (h1 : form939 x < 0)
    (h2 : 0 < form719 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form519 x)
    (h6 : 0 < form515 x)
    (h7 : form112 x < 0)
    (h8 : form1060 x ≤ 0)
    (h9 : 0 ≤ form1631 x)
    : False := by
  unfold form1344 form939 form719 form524 form522 form519 form515 form112 form1060 form1631 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 536 would falsify these necessary sign disjuncts. -/
theorem conflict536 (x : Fin 35 → ℝ)
    (h0 : 0 < form1316 x)
    (h1 : 0 < form1044 x)
    (h2 : form1024 x < 0)
    (h3 : 0 < form719 x)
    (h4 : 0 < form689 x)
    (h5 : 0 < form41 x)
    (h6 : form1092 x ≤ 0)
    (h7 : form1212 x ≤ 0)
    (h8 : 0 ≤ form1234 x)
    (h9 : form1740 x ≤ 0)
    : False := by
  unfold form1316 form1044 form1024 form719 form689 form41 form1092 form1212 form1234 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 4 * h2 + 2 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 537 would falsify these necessary sign disjuncts. -/
theorem conflict537 (x : Fin 35 → ℝ)
    (h0 : 0 < form1316 x)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form689 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form238 x)
    (h7 : 0 < form41 x)
    (h8 : form1212 x ≤ 0)
    (h9 : form1740 x ≤ 0)
    : False := by
  unfold form1316 form1020 form1013 form719 form689 form515 form238 form41 form1212 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 538 would falsify these necessary sign disjuncts. -/
theorem conflict538 (x : Fin 35 → ℝ)
    (h0 : 0 < form1295 x)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form515 x)
    (h5 : form60 x < 0)
    (h6 : 0 < form41 x)
    (h7 : form1060 x ≤ 0)
    (h8 : form1084 x ≤ 0)
    (h9 : 0 ≤ form1124 x)
    : False := by
  unfold form1295 form1020 form1013 form522 form515 form60 form41 form1060 form1084 form1124 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 539 would falsify these necessary sign disjuncts. -/
theorem conflict539 (x : Fin 35 → ℝ)
    (h0 : 0 < form1295 x)
    (h1 : form1020 x < 0)
    (h2 : 0 < form689 x)
    (h3 : 0 < form515 x)
    (h4 : form62 x < 0)
    (h5 : 0 < form41 x)
    (h6 : 0 < form39 x)
    (h7 : form1044 x ≤ 0)
    (h8 : form1060 x ≤ 0)
    (h9 : 0 ≤ form1092 x)
    : False := by
  unfold form1295 form1020 form689 form515 form62 form41 form39 form1044 form1060 form1092 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 540 would falsify these necessary sign disjuncts. -/
theorem conflict540 (x : Fin 35 → ℝ)
    (h0 : form1192 x < 0)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form463 x)
    (h7 : form60 x < 0)
    (h8 : form1226 x ≤ 0)
    (h9 : 0 ≤ form1313 x)
    : False := by
  unfold form1192 form1020 form1013 form731 form729 form522 form463 form60 form1226 form1313 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 4 * h2 + 1 * h3 + 1 * h4 + 3 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 541 would falsify these necessary sign disjuncts. -/
theorem conflict541 (x : Fin 35 → ℝ)
    (h0 : 0 < form1184 x)
    (h1 : form1061 x < 0)
    (h2 : form944 x < 0)
    (h3 : form866 x < 0)
    (h4 : 0 < form522 x)
    (h5 : 0 < form504 x)
    (h6 : 0 < form57 x)
    (h7 : 0 < form15 x)
    (h8 : form890 x ≤ 0)
    (h9 : form1636 x ≤ 0)
    : False := by
  unfold form1184 form1061 form944 form866 form522 form504 form57 form15 form890 form1636 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 542 would falsify these necessary sign disjuncts. -/
theorem conflict542 (x : Fin 35 → ℝ)
    (h0 : 0 < form1154 x)
    (h1 : 0 < form719 x)
    (h2 : 0 < form689 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form463 x)
    (h5 : 0 < form129 x)
    (h6 : form62 x < 0)
    (h7 : 0 < form41 x)
    (h8 : form1100 x ≤ 0)
    (h9 : form1422 x ≤ 0)
    : False := by
  unfold form1154 form719 form689 form524 form463 form129 form62 form41 form1100 form1422 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 543 would falsify these necessary sign disjuncts. -/
theorem conflict543 (x : Fin 35 → ℝ)
    (h0 : 0 < form1153 x)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form463 x)
    (h6 : form401 x < 0)
    (h7 : form60 x < 0)
    (h8 : form1226 x ≤ 0)
    (h9 : 0 ≤ form1313 x)
    : False := by
  unfold form1153 form1020 form1013 form731 form522 form463 form401 form60 form1226 form1313 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 4 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 544 would falsify these necessary sign disjuncts. -/
theorem conflict544 (x : Fin 35 → ℝ)
    (h0 : 0 < form1101 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form41 x)
    (h5 : form890 x ≤ 0)
    (h6 : 0 ≤ form943 x)
    (h7 : form1092 x ≤ 0)
    (h8 : 0 ≤ form1194 x)
    (h9 : form1644 x ≤ 0)
    : False := by
  unfold form1101 form731 form729 form522 form41 form890 form943 form1092 form1194 form1644 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 545 would falsify these necessary sign disjuncts. -/
theorem conflict545 (x : Fin 35 → ℝ)
    (h0 : 0 < form1065 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form717 x)
    (h4 : form60 x < 0)
    (h5 : 0 < form18 x)
    (h6 : form1060 x ≤ 0)
    (h7 : 0 ≤ form1068 x)
    (h8 : form1308 x ≤ 0)
    (h9 : 0 ≤ form1566 x)
    : False := by
  unfold form1065 form731 form729 form717 form60 form18 form1060 form1068 form1308 form1566 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 4 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 546 would falsify these necessary sign disjuncts. -/
theorem conflict546 (x : Fin 35 → ℝ)
    (h0 : form1060 x < 0)
    (h1 : form1044 x < 0)
    (h2 : form1020 x < 0)
    (h3 : 0 < form1013 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form519 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form463 x)
    (h8 : 0 < form41 x)
    (h9 : 0 ≤ form1052 x)
    : False := by
  unfold form1060 form1044 form1020 form1013 form522 form519 form515 form463 form41 form1052 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 2 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 547 would falsify these necessary sign disjuncts. -/
theorem conflict547 (x : Fin 35 → ℝ)
    (h0 : form1060 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form522 x)
    (h5 : form60 x < 0)
    (h6 : 0 < form39 x)
    (h7 : 0 ≤ form1065 x)
    (h8 : 0 ≤ form1210 x)
    (h9 : form1226 x ≤ 0)
    : False := by
  unfold form1060 form731 form729 form717 form522 form60 form39 form1065 form1210 form1226 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 548 would falsify these necessary sign disjuncts. -/
theorem conflict548 (x : Fin 35 → ℝ)
    (h0 : 0 < form1047 x)
    (h1 : form879 x < 0)
    (h2 : 0 < form515 x)
    (h3 : form401 x < 0)
    (h4 : 0 < form375 x)
    (h5 : form112 x < 0)
    (h6 : 0 < form41 x)
    (h7 : form1044 x ≤ 0)
    (h8 : 0 ≤ form1234 x)
    (h9 : 0 ≤ form1560 x)
    : False := by
  unfold form1047 form879 form515 form401 form375 form112 form41 form1044 form1234 form1560 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 549 would falsify these necessary sign disjuncts. -/
theorem conflict549 (x : Fin 35 → ℝ)
    (h0 : form1037 x < 0)
    (h1 : 0 < form522 x)
    (h2 : 0 < form463 x)
    (h3 : 0 < form129 x)
    (h4 : 0 < form41 x)
    (h5 : 0 < form39 x)
    (h6 : 0 < form19 x)
    (h7 : 0 < form0 x)
    (h8 : form1159 x ≤ 0)
    (h9 : 0 ≤ form1497 x)
    : False := by
  unfold form1037 form522 form463 form129 form41 form39 form19 form0 form1159 form1497 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 3 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 2 * h7 + 2 * h8 + 2 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 550 would falsify these necessary sign disjuncts. -/
theorem conflict550 (x : Fin 35 → ℝ)
    (h0 : 0 < form1029 x)
    (h1 : form1020 x < 0)
    (h2 : form892 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form687 x)
    (h7 : 0 < form522 x)
    (h8 : form60 x < 0)
    (h9 : 0 ≤ form1733 x)
    : False := by
  unfold form1029 form1020 form892 form731 form729 form717 form687 form522 form60 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 551 would falsify these necessary sign disjuncts. -/
theorem conflict551 (x : Fin 35 → ℝ)
    (h0 : 0 < form1029 x)
    (h1 : form1020 x < 0)
    (h2 : 0 < form522 x)
    (h3 : 0 < form515 x)
    (h4 : 0 < form463 x)
    (h5 : 0 < form238 x)
    (h6 : 0 < form41 x)
    (h7 : form890 x ≤ 0)
    (h8 : form1116 x ≤ 0)
    (h9 : 0 ≤ form1764 x)
    : False := by
  unfold form1029 form1020 form522 form515 form463 form238 form41 form890 form1116 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 552 would falsify these necessary sign disjuncts. -/
theorem conflict552 (x : Fin 35 → ℝ)
    (h0 : form1024 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form689 x)
    (h3 : 0 < form687 x)
    (h4 : 0 < form515 x)
    (h5 : 0 < form238 x)
    (h6 : form62 x < 0)
    (h7 : 0 < form41 x)
    (h8 : form1212 x ≤ 0)
    (h9 : 0 ≤ form1532 x)
    : False := by
  unfold form1024 form719 form689 form687 form515 form238 form62 form41 form1212 form1532 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 553 would falsify these necessary sign disjuncts. -/
theorem conflict553 (x : Fin 35 → ℝ)
    (h0 : form1024 x < 0)
    (h1 : 0 < form522 x)
    (h2 : form401 x < 0)
    (h3 : form62 x < 0)
    (h4 : form60 x < 0)
    (h5 : 0 < form41 x)
    (h6 : 0 < form39 x)
    (h7 : 0 ≤ form1313 x)
    (h8 : 0 ≤ form1442 x)
    (h9 : form1466 x ≤ 0)
    : False := by
  unfold form1024 form522 form401 form62 form60 form41 form39 form1313 form1442 form1466 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 554 would falsify these necessary sign disjuncts. -/
theorem conflict554 (x : Fin 35 → ℝ)
    (h0 : form1024 x < 0)
    (h1 : 0 < form522 x)
    (h2 : form401 x < 0)
    (h3 : form62 x < 0)
    (h4 : form60 x < 0)
    (h5 : 0 < form41 x)
    (h6 : 0 < form39 x)
    (h7 : 0 ≤ form1313 x)
    (h8 : 0 ≤ form1442 x)
    (h9 : form1524 x ≤ 0)
    : False := by
  unfold form1024 form522 form401 form62 form60 form41 form39 form1313 form1442 form1524 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 555 would falsify these necessary sign disjuncts. -/
theorem conflict555 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form522 x)
    (h5 : form60 x < 0)
    (h6 : 0 < form41 x)
    (h7 : 0 ≤ form943 x)
    (h8 : 0 ≤ form1194 x)
    (h9 : form1228 x ≤ 0)
    : False := by
  unfold form1020 form1013 form731 form729 form522 form60 form41 form943 form1194 form1228 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 556 would falsify these necessary sign disjuncts. -/
theorem conflict556 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form689 x)
    (h4 : 0 < form515 x)
    (h5 : 0 < form238 x)
    (h6 : 0 < form41 x)
    (h7 : form1212 x ≤ 0)
    (h8 : 0 ≤ form1316 x)
    (h9 : form1740 x ≤ 0)
    : False := by
  unfold form1020 form1013 form719 form689 form515 form238 form41 form1212 form1316 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 557 would falsify these necessary sign disjuncts. -/
theorem conflict557 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form519 x)
    (h4 : 0 < form515 x)
    (h5 : 0 < form463 x)
    (h6 : 0 < form41 x)
    (h7 : form1060 x ≤ 0)
    (h8 : form1212 x ≤ 0)
    (h9 : 0 ≤ form1452 x)
    : False := by
  unfold form1020 form1013 form522 form519 form515 form463 form41 form1060 form1212 form1452 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 558 would falsify these necessary sign disjuncts. -/
theorem conflict558 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form519 x)
    (h4 : 0 < form515 x)
    (h5 : form401 x < 0)
    (h6 : 0 < form41 x)
    (h7 : 0 ≤ form1178 x)
    (h8 : 0 ≤ form1194 x)
    (h9 : form1380 x ≤ 0)
    : False := by
  unfold form1020 form1013 form522 form519 form515 form401 form41 form1178 form1194 form1380 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 559 would falsify these necessary sign disjuncts. -/
theorem conflict559 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form687 x)
    (h5 : 0 < form522 x)
    (h6 : form60 x < 0)
    (h7 : form1028 x ≤ 0)
    (h8 : 0 ≤ form1313 x)
    (h9 : form1502 x ≤ 0)
    : False := by
  unfold form1013 form731 form729 form717 form687 form522 form60 form1028 form1313 form1502 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 3 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 560 would falsify these necessary sign disjuncts. -/
theorem conflict560 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : 0 < form719 x)
    (h2 : 0 < form515 x)
    (h3 : 0 < form510 x)
    (h4 : form112 x < 0)
    (h5 : 0 < form41 x)
    (h6 : 0 ≤ form892 x)
    (h7 : form1028 x ≤ 0)
    (h8 : form1065 x ≤ 0)
    (h9 : 0 ≤ form1124 x)
    : False := by
  unfold form1013 form719 form515 form510 form112 form41 form892 form1028 form1065 form1124 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 561 would falsify these necessary sign disjuncts. -/
theorem conflict561 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : 0 < form524 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form463 x)
    (h4 : form401 x < 0)
    (h5 : form62 x < 0)
    (h6 : form60 x < 0)
    (h7 : 0 < form41 x)
    (h8 : 0 ≤ form1497 x)
    (h9 : form1713 x ≤ 0)
    : False := by
  unfold form1013 form524 form522 form463 form401 form62 form60 form41 form1497 form1713 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 562 would falsify these necessary sign disjuncts. -/
theorem conflict562 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : 0 < form524 x)
    (h2 : 0 < form522 x)
    (h3 : form401 x < 0)
    (h4 : form62 x < 0)
    (h5 : form60 x < 0)
    (h6 : 0 < form41 x)
    (h7 : 0 ≤ form1313 x)
    (h8 : 0 ≤ form1442 x)
    (h9 : form1524 x ≤ 0)
    : False := by
  unfold form1013 form524 form522 form401 form62 form60 form41 form1313 form1442 form1524 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 1 * h1 + 3 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 563 would falsify these necessary sign disjuncts. -/
theorem conflict563 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : 0 < form522 x)
    (h2 : 0 < form515 x)
    (h3 : 0 < form238 x)
    (h4 : form1028 x ≤ 0)
    (h5 : form1263 x ≤ 0)
    (h6 : 0 ≤ form1313 x)
    (h7 : form1344 x ≤ 0)
    (h8 : 0 ≤ form1497 x)
    (h9 : form1644 x ≤ 0)
    : False := by
  unfold form1013 form522 form515 form238 form1028 form1263 form1313 form1344 form1497 form1644 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 564 would falsify these necessary sign disjuncts. -/
theorem conflict564 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : 0 < form522 x)
    (h2 : form401 x < 0)
    (h3 : form112 x < 0)
    (h4 : form1044 x ≤ 0)
    (h5 : 0 ≤ form1092 x)
    (h6 : 0 ≤ form1234 x)
    (h7 : 0 ≤ form1497 x)
    (h8 : form1658 x ≤ 0)
    (h9 : 0 ≤ form1740 x)
    : False := by
  unfold form1013 form522 form401 form112 form1044 form1092 form1234 form1497 form1658 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 565 would falsify these necessary sign disjuncts. -/
theorem conflict565 (x : Fin 35 → ℝ)
    (h0 : form939 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form687 x)
    (h5 : 0 < form129 x)
    (h6 : form60 x < 0)
    (h7 : 0 < form41 x)
    (h8 : form1220 x ≤ 0)
    (h9 : 0 ≤ form1584 x)
    : False := by
  unfold form939 form731 form729 form717 form687 form129 form60 form41 form1220 form1584 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 566 would falsify these necessary sign disjuncts. -/
theorem conflict566 (x : Fin 35 → ℝ)
    (h0 : form939 x < 0)
    (h1 : 0 < form689 x)
    (h2 : 0 < form687 x)
    (h3 : 0 < form515 x)
    (h4 : form401 x < 0)
    (h5 : 0 < form238 x)
    (h6 : 0 < form175 x)
    (h7 : form112 x < 0)
    (h8 : 0 ≤ form1092 x)
    (h9 : 0 ≤ form1607 x)
    : False := by
  unfold form939 form689 form687 form515 form401 form238 form175 form112 form1092 form1607 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 567 would falsify these necessary sign disjuncts. -/
theorem conflict567 (x : Fin 35 → ℝ)
    (h0 : form939 x < 0)
    (h1 : 0 < form687 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form519 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form463 x)
    (h7 : form401 x < 0)
    (h8 : form112 x < 0)
    (h9 : 0 ≤ form1788 x)
    : False := by
  unfold form939 form687 form524 form522 form519 form515 form463 form401 form112 form1788 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 568 would falsify these necessary sign disjuncts. -/
theorem conflict568 (x : Fin 35 → ℝ)
    (h0 : form929 x < 0)
    (h1 : 0 < form615 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form463 x)
    (h4 : form401 x < 0)
    (h5 : 0 < form375 x)
    (h6 : 0 < form238 x)
    (h7 : 0 < form41 x)
    (h8 : form890 x ≤ 0)
    (h9 : 0 ≤ form1766 x)
    : False := by
  unfold form929 form615 form522 form463 form401 form375 form238 form41 form890 form1766 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 569 would falsify these necessary sign disjuncts. -/
theorem conflict569 (x : Fin 35 → ℝ)
    (h0 : form866 x < 0)
    (h1 : 0 < form620 x)
    (h2 : 0 < form615 x)
    (h3 : 0 < form375 x)
    (h4 : 0 < form41 x)
    (h5 : 0 < form39 x)
    (h6 : form890 x ≤ 0)
    (h7 : form1065 x ≤ 0)
    (h8 : 0 ≤ form1630 x)
    (h9 : form1644 x ≤ 0)
    : False := by
  unfold form866 form620 form615 form375 form41 form39 form890 form1065 form1630 form1644 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 570 would falsify these necessary sign disjuncts. -/
theorem conflict570 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form689 x)
    (h5 : 0 < form687 x)
    (h6 : 0 < form129 x)
    (h7 : form62 x < 0)
    (h8 : form60 x < 0)
    (h9 : form1604 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form689 form687 form129 form62 form60 form1604 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 571 would falsify these necessary sign disjuncts. -/
theorem conflict571 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form717 x)
    (h3 : 0 < form687 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form463 x)
    (h6 : 0 < form129 x)
    (h7 : form60 x < 0)
    (h8 : 0 < form41 x)
    (h9 : form1620 x ≤ 0)
    : False := by
  unfold form731 form729 form717 form687 form522 form463 form129 form60 form41 form1620 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 572 would falsify these necessary sign disjuncts. -/
theorem conflict572 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form717 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form519 x)
    (h6 : 0 < form515 x)
    (h7 : form1060 x ≤ 0)
    (h8 : 0 ≤ form1194 x)
    (h9 : form1644 x ≤ 0)
    : False := by
  unfold form731 form729 form717 form524 form522 form519 form515 form1060 form1194 form1644 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 573 would falsify these necessary sign disjuncts. -/
theorem conflict573 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form717 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form463 x)
    (h5 : 0 < form129 x)
    (h6 : form78 x < 0)
    (h7 : 0 < form41 x)
    (h8 : form1220 x ≤ 0)
    (h9 : 0 ≤ form1344 x)
    : False := by
  unfold form731 form729 form717 form522 form463 form129 form78 form41 form1220 form1344 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 574 would falsify these necessary sign disjuncts. -/
theorem conflict574 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form689 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form515 x)
    (h4 : form401 x < 0)
    (h5 : 0 < form238 x)
    (h6 : form112 x < 0)
    (h7 : form62 x < 0)
    (h8 : 0 < form41 x)
    (h9 : 0 ≤ form1690 x)
    : False := by
  unfold form719 form689 form524 form515 form401 form238 form112 form62 form41 form1690 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 575 would falsify these necessary sign disjuncts. -/
theorem conflict575 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form689 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form519 x)
    (h4 : 0 < form515 x)
    (h5 : 0 < form463 x)
    (h6 : 0 < form375 x)
    (h7 : 0 < form238 x)
    (h8 : form112 x < 0)
    (h9 : form1042 x ≤ 0)
    : False := by
  unfold form719 form689 form522 form519 form515 form463 form375 form238 form112 form1042 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 576 would falsify these necessary sign disjuncts. -/
theorem conflict576 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form689 x)
    (h2 : 0 < form515 x)
    (h3 : 0 < form238 x)
    (h4 : 0 < form41 x)
    (h5 : 0 < form39 x)
    (h6 : 0 < form20 x)
    (h7 : form1204 x ≤ 0)
    (h8 : 0 ≤ form1226 x)
    (h9 : form1740 x ≤ 0)
    : False := by
  unfold form719 form689 form515 form238 form41 form39 form20 form1204 form1226 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 2 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 577 would falsify these necessary sign disjuncts. -/
theorem conflict577 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form515 x)
    (h2 : 0 < form463 x)
    (h3 : 0 < form238 x)
    (h4 : form112 x < 0)
    (h5 : 0 ≤ form807 x)
    (h6 : form1368 x ≤ 0)
    (h7 : 0 ≤ form1497 x)
    (h8 : form1658 x ≤ 0)
    (h9 : 0 ≤ form1764 x)
    : False := by
  unfold form719 form515 form463 form238 form112 form807 form1368 form1497 form1658 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 578 would falsify these necessary sign disjuncts. -/
theorem conflict578 (x : Fin 35 → ℝ)
    (h0 : 0 < form689 x)
    (h1 : 0 < form687 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form375 x)
    (h5 : form62 x < 0)
    (h6 : form60 x < 0)
    (h7 : 0 < form41 x)
    (h8 : 0 < form39 x)
    (h9 : form1255 x ≤ 0)
    : False := by
  unfold form689 form687 form524 form522 form375 form62 form60 form41 form39 form1255 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 579 would falsify these necessary sign disjuncts. -/
theorem conflict579 (x : Fin 35 → ℝ)
    (h0 : 0 < form689 x)
    (h1 : 0 < form687 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form375 x)
    (h4 : 0 < form238 x)
    (h5 : form62 x < 0)
    (h6 : form60 x < 0)
    (h7 : 0 < form41 x)
    (h8 : 0 < form39 x)
    (h9 : form1414 x ≤ 0)
    : False := by
  unfold form689 form687 form522 form375 form238 form62 form60 form41 form39 form1414 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 580 would falsify these necessary sign disjuncts. -/
theorem conflict580 (x : Fin 35 → ℝ)
    (h0 : 0 < form689 x)
    (h1 : 0 < form524 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form519 x)
    (h4 : 0 < form515 x)
    (h5 : 0 < form463 x)
    (h6 : form401 x < 0)
    (h7 : 0 < form238 x)
    (h8 : form112 x < 0)
    (h9 : 0 ≤ form1796 x)
    : False := by
  unfold form689 form524 form522 form519 form515 form463 form401 form238 form112 form1796 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 581 would falsify these necessary sign disjuncts. -/
theorem conflict581 (x : Fin 35 → ℝ)
    (h0 : 0 < form689 x)
    (h1 : 0 < form524 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form515 x)
    (h4 : 0 < form238 x)
    (h5 : 0 < form175 x)
    (h6 : form62 x < 0)
    (h7 : 0 ≤ form1052 x)
    (h8 : form1060 x ≤ 0)
    (h9 : form1644 x ≤ 0)
    : False := by
  unfold form689 form524 form522 form515 form238 form175 form62 form1052 form1060 form1644 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 582 would falsify these necessary sign disjuncts. -/
theorem conflict582 (x : Fin 35 → ℝ)
    (h0 : 0 < form689 x)
    (h1 : 0 < form515 x)
    (h2 : 0 < form375 x)
    (h3 : 0 < form238 x)
    (h4 : 0 < form174 x)
    (h5 : form112 x < 0)
    (h6 : 0 < form41 x)
    (h7 : 0 ≤ form1052 x)
    (h8 : form1167 x ≤ 0)
    (h9 : 0 ≤ form1764 x)
    : False := by
  unfold form689 form515 form375 form238 form174 form112 form41 form1052 form1167 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 583 would falsify these necessary sign disjuncts. -/
theorem conflict583 (x : Fin 35 → ℝ)
    (h0 : 0 < form620 x)
    (h1 : 0 < form615 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form463 x)
    (h4 : form401 x < 0)
    (h5 : 0 < form375 x)
    (h6 : 0 < form238 x)
    (h7 : 0 < form41 x)
    (h8 : form890 x ≤ 0)
    (h9 : 0 ≤ form1766 x)
    : False := by
  unfold form620 form615 form522 form463 form401 form375 form238 form41 form890 form1766 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 584 would falsify these necessary sign disjuncts. -/
theorem conflict584 (x : Fin 35 → ℝ)
    (h0 : form1754 x < 0)
    (h1 : 0 < form734 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form238 x)
    (h8 : form1154 x ≤ 0)
    (h9 : 0 ≤ form1560 x)
    (h10 : form1644 x ≤ 0)
    : False := by
  unfold form1754 form734 form731 form729 form717 form522 form515 form238 form1154 form1560 form1644 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 585 would falsify these necessary sign disjuncts. -/
theorem conflict585 (x : Fin 35 → ℝ)
    (h0 : form1752 x < 0)
    (h1 : form1020 x < 0)
    (h2 : 0 < form515 x)
    (h3 : 0 < form463 x)
    (h4 : form401 x < 0)
    (h5 : 0 < form238 x)
    (h6 : form112 x < 0)
    (h7 : 0 < form41 x)
    (h8 : 0 < form39 x)
    (h9 : 0 ≤ form1560 x)
    (h10 : 0 ≤ form1764 x)
    : False := by
  unfold form1752 form1020 form515 form463 form401 form238 form112 form41 form39 form1560 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 586 would falsify these necessary sign disjuncts. -/
theorem conflict586 (x : Fin 35 → ℝ)
    (h0 : 0 < form1740 x)
    (h1 : 0 < form1029 x)
    (h2 : form939 x < 0)
    (h3 : 0 < form687 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form510 x)
    (h6 : 0 < form463 x)
    (h7 : form401 x < 0)
    (h8 : form112 x < 0)
    (h9 : form1028 x ≤ 0)
    (h10 : 0 ≤ form1607 x)
    : False := by
  unfold form1740 form1029 form939 form687 form522 form510 form463 form401 form112 form1028 form1607 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 587 would falsify these necessary sign disjuncts. -/
theorem conflict587 (x : Fin 35 → ℝ)
    (h0 : 0 < form1716 x)
    (h1 : form939 x < 0)
    (h2 : 0 < form719 x)
    (h3 : 0 < form689 x)
    (h4 : 0 < form687 x)
    (h5 : 0 < form524 x)
    (h6 : form401 x < 0)
    (h7 : form112 x < 0)
    (h8 : form62 x < 0)
    (h9 : form60 x < 0)
    (h10 : 0 < form41 x)
    : False := by
  unfold form1716 form939 form719 form689 form687 form524 form401 form112 form62 form60 form41 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 588 would falsify these necessary sign disjuncts. -/
theorem conflict588 (x : Fin 35 → ℝ)
    (h0 : form1645 x < 0)
    (h1 : 0 < form1029 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form687 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form510 x)
    (h8 : form1028 x ≤ 0)
    (h9 : form1065 x ≤ 0)
    (h10 : 0 ≤ form1194 x)
    : False := by
  unfold form1645 form1029 form731 form729 form717 form687 form524 form510 form1028 form1065 form1194 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 589 would falsify these necessary sign disjuncts. -/
theorem conflict589 (x : Fin 35 → ℝ)
    (h0 : form1645 x < 0)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form519 x)
    (h8 : 0 < form41 x)
    (h9 : form1060 x ≤ 0)
    (h10 : 0 ≤ form1194 x)
    : False := by
  unfold form1645 form1020 form1013 form731 form729 form717 form522 form519 form41 form1060 form1194 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 590 would falsify these necessary sign disjuncts. -/
theorem conflict590 (x : Fin 35 → ℝ)
    (h0 : form1630 x < 0)
    (h1 : 0 < form689 x)
    (h2 : 0 < form515 x)
    (h3 : 0 < form238 x)
    (h4 : form112 x < 0)
    (h5 : 0 < form39 x)
    (h6 : 0 ≤ form1316 x)
    (h7 : 0 ≤ form1497 x)
    (h8 : form1644 x ≤ 0)
    (h9 : form1658 x ≤ 0)
    (h10 : 0 ≤ form1764 x)
    : False := by
  unfold form1630 form689 form515 form238 form112 form39 form1316 form1497 form1644 form1658 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 3 * h2 + 3 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 591 would falsify these necessary sign disjuncts. -/
theorem conflict591 (x : Fin 35 → ℝ)
    (h0 : form1582 x < 0)
    (h1 : 0 < form689 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form519 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form463 x)
    (h7 : 0 < form375 x)
    (h8 : 0 < form238 x)
    (h9 : form62 x < 0)
    (h10 : 0 < form41 x)
    : False := by
  unfold form1582 form689 form524 form522 form519 form515 form463 form375 form238 form62 form41 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 592 would falsify these necessary sign disjuncts. -/
theorem conflict592 (x : Fin 35 → ℝ)
    (h0 : 0 < form1532 x)
    (h1 : form1212 x < 0)
    (h2 : form1020 x < 0)
    (h3 : 0 < form1013 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form689 x)
    (h6 : 0 < form687 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form238 x)
    (h9 : 0 < form41 x)
    (h10 : form1740 x ≤ 0)
    : False := by
  unfold form1532 form1212 form1020 form1013 form719 form689 form687 form515 form238 form41 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 2 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 2 * h7 + 2 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 593 would falsify these necessary sign disjuncts. -/
theorem conflict593 (x : Fin 35 → ℝ)
    (h0 : form1497 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form519 x)
    (h7 : 0 < form515 x)
    (h8 : form1060 x ≤ 0)
    (h9 : 0 ≤ form1584 x)
    (h10 : form1644 x ≤ 0)
    : False := by
  unfold form1497 form731 form729 form717 form524 form522 form519 form515 form1060 form1584 form1644 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 594 would falsify these necessary sign disjuncts. -/
theorem conflict594 (x : Fin 35 → ℝ)
    (h0 : form1493 x < 0)
    (h1 : 0 < form689 x)
    (h2 : 0 < form687 x)
    (h3 : 0 < form620 x)
    (h4 : 0 < form615 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form375 x)
    (h8 : 0 < form238 x)
    (h9 : form62 x < 0)
    (h10 : form60 x < 0)
    : False := by
  unfold form1493 form689 form687 form620 form615 form524 form522 form375 form238 form62 form60 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 595 would falsify these necessary sign disjuncts. -/
theorem conflict595 (x : Fin 35 → ℝ)
    (h0 : 0 < form1417 x)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : form939 x < 0)
    (h4 : form807 x < 0)
    (h5 : 0 < form731 x)
    (h6 : 0 < form687 x)
    (h7 : 0 < form522 x)
    (h8 : form60 x < 0)
    (h9 : 0 < form41 x)
    (h10 : 0 ≤ form1194 x)
    : False := by
  unfold form1417 form1020 form1013 form939 form807 form731 form687 form522 form60 form41 form1194 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 4 * h2 + 2 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 596 would falsify these necessary sign disjuncts. -/
theorem conflict596 (x : Fin 35 → ℝ)
    (h0 : form1413 x < 0)
    (h1 : 0 < form689 x)
    (h2 : 0 < form687 x)
    (h3 : 0 < form620 x)
    (h4 : 0 < form615 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form375 x)
    (h7 : 0 < form238 x)
    (h8 : form62 x < 0)
    (h9 : form60 x < 0)
    (h10 : 0 < form41 x)
    : False := by
  unfold form1413 form689 form687 form620 form615 form522 form375 form238 form62 form60 form41 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 597 would falsify these necessary sign disjuncts. -/
theorem conflict597 (x : Fin 35 → ℝ)
    (h0 : form1380 x < 0)
    (h1 : form1024 x < 0)
    (h2 : 0 < form719 x)
    (h3 : 0 < form689 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form519 x)
    (h6 : 0 < form515 x)
    (h7 : form62 x < 0)
    (h8 : 0 < form41 x)
    (h9 : 0 ≤ form1442 x)
    (h10 : form1497 x ≤ 0)
    : False := by
  unfold form1380 form1024 form719 form689 form522 form519 form515 form62 form41 form1442 form1497 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 598 would falsify these necessary sign disjuncts. -/
theorem conflict598 (x : Fin 35 → ℝ)
    (h0 : 0 < form1368 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form689 x)
    (h5 : 0 < form687 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form238 x)
    (h8 : form1044 x ≤ 0)
    (h9 : 0 ≤ form1092 x)
    (h10 : form1281 x ≤ 0)
    : False := by
  unfold form1368 form731 form729 form717 form689 form687 form515 form238 form1044 form1092 form1281 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 599 would falsify these necessary sign disjuncts. -/
theorem conflict599 (x : Fin 35 → ℝ)
    (h0 : form1344 x < 0)
    (h1 : form1100 x < 0)
    (h2 : form1024 x < 0)
    (h3 : 0 < form1013 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form522 x)
    (h6 : form1212 x ≤ 0)
    (h7 : 0 ≤ form1234 x)
    (h8 : form1263 x ≤ 0)
    (h9 : 0 ≤ form1313 x)
    (h10 : 0 ≤ form1497 x)
    : False := by
  unfold form1344 form1100 form1024 form1013 form719 form522 form1212 form1234 form1263 form1313 form1497 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

#print axioms conflict599
end E827Upper.Hard34352390144
