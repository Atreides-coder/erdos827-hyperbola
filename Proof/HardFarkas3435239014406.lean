module

public import Proof.HardForms34352390144
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace E827Upper.Hard34352390144
set_option maxHeartbeats 0
set_option maxRecDepth 20000

/-- Falsifying clause 600 would falsify these necessary sign disjuncts. -/
theorem conflict600 (x : Fin 35 → ℝ)
    (h0 : form1344 x < 0)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form41 x)
    (h6 : form1212 x ≤ 0)
    (h7 : 0 ≤ form1234 x)
    (h8 : 0 ≤ form1313 x)
    (h9 : 0 ≤ form1497 x)
    (h10 : form1524 x ≤ 0)
    : False := by
  unfold form1344 form1020 form1013 form719 form522 form41 form1212 form1234 form1313 form1497 form1524 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 6 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 601 would falsify these necessary sign disjuncts. -/
theorem conflict601 (x : Fin 35 → ℝ)
    (h0 : 0 < form1296 x)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form689 x)
    (h5 : 0 < form41 x)
    (h6 : 0 ≤ form943 x)
    (h7 : form1212 x ≤ 0)
    (h8 : 0 ≤ form1234 x)
    (h9 : 0 ≤ form1644 x)
    (h10 : form1740 x ≤ 0)
    : False := by
  unfold form1296 form1020 form1013 form719 form689 form41 form943 form1212 form1234 form1644 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 4 * h1 + 4 * h2 + 2 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 602 would falsify these necessary sign disjuncts. -/
theorem conflict602 (x : Fin 35 → ℝ)
    (h0 : 0 < form1296 x)
    (h1 : 0 < form717 x)
    (h2 : 0 < form689 x)
    (h3 : 0 < form687 x)
    (h4 : 0 < form515 x)
    (h5 : form401 x < 0)
    (h6 : 0 < form238 x)
    (h7 : 0 < form39 x)
    (h8 : 0 ≤ form1497 x)
    (h9 : form1644 x ≤ 0)
    (h10 : form1658 x ≤ 0)
    : False := by
  unfold form1296 form717 form689 form687 form515 form401 form238 form39 form1497 form1644 form1658 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 603 would falsify these necessary sign disjuncts. -/
theorem conflict603 (x : Fin 35 → ℝ)
    (h0 : form1212 x < 0)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form463 x)
    (h7 : form401 x < 0)
    (h8 : 0 ≤ form832 x)
    (h9 : form1226 x ≤ 0)
    (h10 : 0 ≤ form1313 x)
    : False := by
  unfold form1212 form1020 form1013 form731 form729 form522 form463 form401 form832 form1226 form1313 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 604 would falsify these necessary sign disjuncts. -/
theorem conflict604 (x : Fin 35 → ℝ)
    (h0 : form1212 x < 0)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form689 x)
    (h5 : 0 < form687 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form238 x)
    (h8 : 0 < form41 x)
    (h9 : 0 ≤ form1532 x)
    (h10 : form1740 x ≤ 0)
    : False := by
  unfold form1212 form1020 form1013 form719 form689 form687 form515 form238 form41 form1532 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 2 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 605 would falsify these necessary sign disjuncts. -/
theorem conflict605 (x : Fin 35 → ℝ)
    (h0 : form1209 x < 0)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form689 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form238 x)
    (h8 : 0 < form41 x)
    (h9 : 0 ≤ form1313 x)
    (h10 : form1740 x ≤ 0)
    : False := by
  unfold form1209 form1020 form1013 form731 form719 form689 form515 form238 form41 form1313 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 2 * h7 + 2 * h8 + 1 * h9 + 2 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 606 would falsify these necessary sign disjuncts. -/
theorem conflict606 (x : Fin 35 → ℝ)
    (h0 : form1209 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form689 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form238 x)
    (h7 : 0 < form41 x)
    (h8 : form1084 x ≤ 0)
    (h9 : 0 ≤ form1124 x)
    (h10 : 0 ≤ form1313 x)
    : False := by
  unfold form1209 form731 form719 form689 form524 form515 form238 form41 form1084 form1124 form1313 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 2 * h6 + 1 * h7 + 2 * h8 + 2 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 607 would falsify these necessary sign disjuncts. -/
theorem conflict607 (x : Fin 35 → ℝ)
    (h0 : form1128 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form689 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form519 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form463 x)
    (h8 : form112 x < 0)
    (h9 : form62 x < 0)
    (h10 : form60 x < 0)
    : False := by
  unfold form1128 form719 form689 form524 form522 form519 form515 form463 form112 form62 form60 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 608 would falsify these necessary sign disjuncts. -/
theorem conflict608 (x : Fin 35 → ℝ)
    (h0 : 0 < form1101 x)
    (h1 : 0 < form719 x)
    (h2 : 0 < form39 x)
    (h3 : form890 x ≤ 0)
    (h4 : form1044 x ≤ 0)
    (h5 : form1100 x ≤ 0)
    (h6 : 0 ≤ form1234 x)
    (h7 : form1263 x ≤ 0)
    (h8 : 0 ≤ form1313 x)
    (h9 : form1344 x ≤ 0)
    (h10 : 0 ≤ form1497 x)
    : False := by
  unfold form1101 form719 form39 form890 form1044 form1100 form1234 form1263 form1313 form1344 form1497 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 609 would falsify these necessary sign disjuncts. -/
theorem conflict609 (x : Fin 35 → ℝ)
    (h0 : 0 < form1101 x)
    (h1 : 0 < form719 x)
    (h2 : 0 < form39 x)
    (h3 : form890 x ≤ 0)
    (h4 : form1044 x ≤ 0)
    (h5 : form1100 x ≤ 0)
    (h6 : 0 ≤ form1234 x)
    (h7 : form1263 x ≤ 0)
    (h8 : 0 ≤ form1313 x)
    (h9 : 0 ≤ form1497 x)
    (h10 : form1630 x ≤ 0)
    : False := by
  unfold form1101 form719 form39 form890 form1044 form1100 form1234 form1263 form1313 form1497 form1630 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 610 would falsify these necessary sign disjuncts. -/
theorem conflict610 (x : Fin 35 → ℝ)
    (h0 : form1100 x < 0)
    (h1 : 0 < form1065 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form129 x)
    (h7 : form60 x < 0)
    (h8 : form1060 x ≤ 0)
    (h9 : form1159 x ≤ 0)
    (h10 : 0 ≤ form1584 x)
    : False := by
  unfold form1100 form1065 form731 form729 form717 form522 form129 form60 form1060 form1159 form1584 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 611 would falsify these necessary sign disjuncts. -/
theorem conflict611 (x : Fin 35 → ℝ)
    (h0 : form1088 x < 0)
    (h1 : 0 < form689 x)
    (h2 : 0 < form687 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form519 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form463 x)
    (h8 : 0 < form238 x)
    (h9 : form112 x < 0)
    (h10 : form60 x < 0)
    : False := by
  unfold form1088 form689 form687 form524 form522 form519 form515 form463 form238 form112 form60 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 612 would falsify these necessary sign disjuncts. -/
theorem conflict612 (x : Fin 35 → ℝ)
    (h0 : form1077 x < 0)
    (h1 : form1020 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form687 x)
    (h6 : 0 < form507 x)
    (h7 : form60 x < 0)
    (h8 : 0 < form41 x)
    (h9 : 0 ≤ form1028 x)
    (h10 : 0 ≤ form1194 x)
    : False := by
  unfold form1077 form1020 form731 form729 form717 form687 form507 form60 form41 form1028 form1194 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 613 would falsify these necessary sign disjuncts. -/
theorem conflict613 (x : Fin 35 → ℝ)
    (h0 : 0 < form1069 x)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : form892 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form522 x)
    (h8 : form78 x < 0)
    (h9 : form1116 x ≤ 0)
    (h10 : 0 ≤ form1218 x)
    : False := by
  unfold form1069 form1020 form1013 form892 form731 form729 form717 form522 form78 form1116 form1218 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 614 would falsify these necessary sign disjuncts. -/
theorem conflict614 (x : Fin 35 → ℝ)
    (h0 : 0 < form1066 x)
    (h1 : form1060 x < 0)
    (h2 : form793 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form522 x)
    (h8 : form112 x < 0)
    (h9 : form60 x < 0)
    (h10 : 0 ≤ form1218 x)
    : False := by
  unfold form1066 form1060 form793 form731 form729 form719 form717 form522 form112 form60 form1218 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 615 would falsify these necessary sign disjuncts. -/
theorem conflict615 (x : Fin 35 → ℝ)
    (h0 : 0 < form1066 x)
    (h1 : form1060 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form522 x)
    (h7 : form112 x < 0)
    (h8 : form60 x < 0)
    (h9 : form793 x ≤ 0)
    (h10 : 0 ≤ form1218 x)
    : False := by
  unfold form1066 form1060 form731 form729 form719 form717 form522 form112 form60 form793 form1218 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 616 would falsify these necessary sign disjuncts. -/
theorem conflict616 (x : Fin 35 → ℝ)
    (h0 : 0 < form1066 x)
    (h1 : form793 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form522 x)
    (h7 : form112 x < 0)
    (h8 : form60 x < 0)
    (h9 : form1060 x ≤ 0)
    (h10 : 0 ≤ form1218 x)
    : False := by
  unfold form1066 form793 form731 form729 form719 form717 form522 form112 form60 form1060 form1218 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 617 would falsify these necessary sign disjuncts. -/
theorem conflict617 (x : Fin 35 → ℝ)
    (h0 : 0 < form1066 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form522 x)
    (h6 : form112 x < 0)
    (h7 : form60 x < 0)
    (h8 : form793 x ≤ 0)
    (h9 : form1060 x ≤ 0)
    (h10 : 0 ≤ form1218 x)
    : False := by
  unfold form1066 form731 form729 form719 form717 form522 form112 form60 form793 form1060 form1218 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 618 would falsify these necessary sign disjuncts. -/
theorem conflict618 (x : Fin 35 → ℝ)
    (h0 : form1060 x < 0)
    (h1 : 0 < form1029 x)
    (h2 : form1020 x < 0)
    (h3 : form892 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form522 x)
    (h8 : form60 x < 0)
    (h9 : 0 ≤ form1065 x)
    (h10 : 0 ≤ form1733 x)
    : False := by
  unfold form1060 form1029 form1020 form892 form731 form729 form717 form522 form60 form1065 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 619 would falsify these necessary sign disjuncts. -/
theorem conflict619 (x : Fin 35 → ℝ)
    (h0 : form1044 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form515 x)
    (h5 : form401 x < 0)
    (h6 : 0 < form238 x)
    (h7 : 0 ≤ form1124 x)
    (h8 : 0 ≤ form1313 x)
    (h9 : 0 ≤ form1442 x)
    (h10 : form1466 x ≤ 0)
    : False := by
  unfold form1044 form1013 form524 form522 form515 form401 form238 form1124 form1313 form1442 form1466 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 620 would falsify these necessary sign disjuncts. -/
theorem conflict620 (x : Fin 35 → ℝ)
    (h0 : form1024 x < 0)
    (h1 : 0 < form522 x)
    (h2 : 0 < form463 x)
    (h3 : form401 x < 0)
    (h4 : form62 x < 0)
    (h5 : form60 x < 0)
    (h6 : 0 < form41 x)
    (h7 : 0 < form39 x)
    (h8 : 0 ≤ form1313 x)
    (h9 : form1444 x ≤ 0)
    (h10 : 0 ≤ form1497 x)
    : False := by
  unfold form1024 form522 form463 form401 form62 form60 form41 form39 form1313 form1444 form1497 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 621 would falsify these necessary sign disjuncts. -/
theorem conflict621 (x : Fin 35 → ℝ)
    (h0 : form1024 x < 0)
    (h1 : 0 < form522 x)
    (h2 : 0 < form463 x)
    (h3 : form401 x < 0)
    (h4 : form62 x < 0)
    (h5 : form60 x < 0)
    (h6 : 0 < form41 x)
    (h7 : 0 < form39 x)
    (h8 : 0 ≤ form1313 x)
    (h9 : form1460 x ≤ 0)
    (h10 : 0 ≤ form1497 x)
    : False := by
  unfold form1024 form522 form463 form401 form62 form60 form41 form39 form1313 form1460 form1497 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 622 would falsify these necessary sign disjuncts. -/
theorem conflict622 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : form939 x < 0)
    (h3 : 0 < form687 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form463 x)
    (h6 : form401 x < 0)
    (h7 : 0 < form41 x)
    (h8 : 0 ≤ form1044 x)
    (h9 : 0 ≤ form1135 x)
    (h10 : form1212 x ≤ 0)
    : False := by
  unfold form1020 form1013 form939 form687 form522 form463 form401 form41 form1044 form1135 form1212 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 623 would falsify these necessary sign disjuncts. -/
theorem conflict623 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form463 x)
    (h6 : form401 x < 0)
    (h7 : 0 ≤ form832 x)
    (h8 : form1212 x ≤ 0)
    (h9 : form1226 x ≤ 0)
    (h10 : 0 ≤ form1313 x)
    : False := by
  unfold form1020 form1013 form731 form729 form522 form463 form401 form832 form1212 form1226 form1313 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 624 would falsify these necessary sign disjuncts. -/
theorem conflict624 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form689 x)
    (h4 : 0 < form687 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form238 x)
    (h7 : 0 < form41 x)
    (h8 : form1212 x ≤ 0)
    (h9 : 0 ≤ form1532 x)
    (h10 : form1740 x ≤ 0)
    : False := by
  unfold form1020 form1013 form719 form689 form687 form515 form238 form41 form1212 form1532 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 2 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 625 would falsify these necessary sign disjuncts. -/
theorem conflict625 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form519 x)
    (h4 : 0 < form515 x)
    (h5 : 0 < form463 x)
    (h6 : form60 x < 0)
    (h7 : 0 < form41 x)
    (h8 : 0 ≤ form1052 x)
    (h9 : form1060 x ≤ 0)
    (h10 : form1084 x ≤ 0)
    : False := by
  unfold form1020 form1013 form522 form519 form515 form463 form60 form41 form1052 form1060 form1084 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 626 would falsify these necessary sign disjuncts. -/
theorem conflict626 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form463 x)
    (h4 : form401 x < 0)
    (h5 : form62 x < 0)
    (h6 : form60 x < 0)
    (h7 : 0 < form41 x)
    (h8 : 0 ≤ form1313 x)
    (h9 : form1444 x ≤ 0)
    (h10 : 0 ≤ form1497 x)
    : False := by
  unfold form1020 form1013 form522 form463 form401 form62 form60 form41 form1313 form1444 form1497 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 6 * h1 + 3 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 627 would falsify these necessary sign disjuncts. -/
theorem conflict627 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form463 x)
    (h4 : form401 x < 0)
    (h5 : form62 x < 0)
    (h6 : form60 x < 0)
    (h7 : 0 < form41 x)
    (h8 : 0 ≤ form1313 x)
    (h9 : form1460 x ≤ 0)
    (h10 : 0 ≤ form1497 x)
    : False := by
  unfold form1020 form1013 form522 form463 form401 form62 form60 form41 form1313 form1460 form1497 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 4 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 628 would falsify these necessary sign disjuncts. -/
theorem conflict628 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : form939 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form689 x)
    (h6 : 0 < form687 x)
    (h7 : 0 < form522 x)
    (h8 : form60 x < 0)
    (h9 : form1226 x ≤ 0)
    (h10 : 0 ≤ form1450 x)
    : False := by
  unfold form1013 form939 form731 form729 form717 form689 form687 form522 form60 form1226 form1450 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 3 * h6 + 2 * h7 + 2 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 629 would falsify these necessary sign disjuncts. -/
theorem conflict629 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : form807 x < 0)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form515 x)
    (h5 : 0 < form238 x)
    (h6 : 0 < form41 x)
    (h7 : 0 ≤ form1178 x)
    (h8 : 0 ≤ form1194 x)
    (h9 : form1212 x ≤ 0)
    (h10 : 0 ≤ form1764 x)
    : False := by
  unfold form1013 form807 form524 form522 form515 form238 form41 form1178 form1194 form1212 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 2 * h2 + 3 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 630 would falsify these necessary sign disjuncts. -/
theorem conflict630 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form375 x)
    (h6 : form62 x < 0)
    (h7 : form60 x < 0)
    (h8 : form1143 x ≤ 0)
    (h9 : form1226 x ≤ 0)
    (h10 : 0 ≤ form1313 x)
    : False := by
  unfold form1013 form731 form729 form717 form522 form375 form62 form60 form1143 form1226 form1313 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 631 would falsify these necessary sign disjuncts. -/
theorem conflict631 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : 0 < form524 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form463 x)
    (h4 : form401 x < 0)
    (h5 : form62 x < 0)
    (h6 : form60 x < 0)
    (h7 : 0 < form41 x)
    (h8 : 0 ≤ form1313 x)
    (h9 : form1444 x ≤ 0)
    (h10 : 0 ≤ form1497 x)
    : False := by
  unfold form1013 form524 form522 form463 form401 form62 form60 form41 form1313 form1444 form1497 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 1 * h1 + 3 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 632 would falsify these necessary sign disjuncts. -/
theorem conflict632 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : 0 < form524 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form463 x)
    (h4 : form401 x < 0)
    (h5 : form62 x < 0)
    (h6 : form60 x < 0)
    (h7 : 0 < form41 x)
    (h8 : 0 ≤ form1313 x)
    (h9 : form1460 x ≤ 0)
    (h10 : 0 ≤ form1497 x)
    : False := by
  unfold form1013 form524 form522 form463 form401 form62 form60 form41 form1313 form1460 form1497 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 633 would falsify these necessary sign disjuncts. -/
theorem conflict633 (x : Fin 35 → ℝ)
    (h0 : form939 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form689 x)
    (h3 : 0 < form687 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form463 x)
    (h6 : 0 < form129 x)
    (h7 : form62 x < 0)
    (h8 : 0 < form41 x)
    (h9 : form1220 x ≤ 0)
    (h10 : 0 ≤ form1418 x)
    : False := by
  unfold form939 form719 form689 form687 form524 form463 form129 form62 form41 form1220 form1418 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 2 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 634 would falsify these necessary sign disjuncts. -/
theorem conflict634 (x : Fin 35 → ℝ)
    (h0 : form939 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form689 x)
    (h3 : 0 < form687 x)
    (h4 : 0 < form524 x)
    (h5 : form401 x < 0)
    (h6 : form112 x < 0)
    (h7 : form62 x < 0)
    (h8 : form60 x < 0)
    (h9 : 0 < form41 x)
    (h10 : 0 ≤ form1716 x)
    : False := by
  unfold form939 form719 form689 form687 form524 form401 form112 form62 form60 form41 form1716 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 635 would falsify these necessary sign disjuncts. -/
theorem conflict635 (x : Fin 35 → ℝ)
    (h0 : form939 x < 0)
    (h1 : 0 < form689 x)
    (h2 : 0 < form687 x)
    (h3 : 0 < form515 x)
    (h4 : form401 x < 0)
    (h5 : 0 < form375 x)
    (h6 : 0 < form238 x)
    (h7 : 0 < form175 x)
    (h8 : form112 x < 0)
    (h9 : 0 ≤ form1092 x)
    (h10 : 0 ≤ form1759 x)
    : False := by
  unfold form939 form689 form687 form515 form401 form375 form238 form175 form112 form1092 form1759 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 636 would falsify these necessary sign disjuncts. -/
theorem conflict636 (x : Fin 35 → ℝ)
    (h0 : form939 x < 0)
    (h1 : 0 < form687 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form519 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form463 x)
    (h7 : form401 x < 0)
    (h8 : form112 x < 0)
    (h9 : form60 x < 0)
    (h10 : 0 ≤ form1772 x)
    : False := by
  unfold form939 form687 form524 form522 form519 form515 form463 form401 form112 form60 form1772 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 637 would falsify these necessary sign disjuncts. -/
theorem conflict637 (x : Fin 35 → ℝ)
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
    (h10 : form1332 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form689 form687 form129 form112 form60 form41 form1332 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 638 would falsify these necessary sign disjuncts. -/
theorem conflict638 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form717 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form519 x)
    (h6 : 0 < form515 x)
    (h7 : form1060 x ≤ 0)
    (h8 : form1497 x ≤ 0)
    (h9 : 0 ≤ form1584 x)
    (h10 : form1644 x ≤ 0)
    : False := by
  unfold form731 form729 form717 form524 form522 form519 form515 form1060 form1497 form1584 form1644 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 639 would falsify these necessary sign disjuncts. -/
theorem conflict639 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form689 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form519 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form463 x)
    (h7 : form112 x < 0)
    (h8 : form62 x < 0)
    (h9 : form60 x < 0)
    (h10 : form1128 x ≤ 0)
    : False := by
  unfold form719 form689 form524 form522 form519 form515 form463 form112 form62 form60 form1128 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 640 would falsify these necessary sign disjuncts. -/
theorem conflict640 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form689 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form463 x)
    (h5 : form401 x < 0)
    (h6 : form62 x < 0)
    (h7 : 0 < form41 x)
    (h8 : 0 ≤ form1044 x)
    (h9 : form1212 x ≤ 0)
    (h10 : 0 ≤ form1478 x)
    : False := by
  unfold form719 form689 form524 form522 form463 form401 form62 form41 form1044 form1212 form1478 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 641 would falsify these necessary sign disjuncts. -/
theorem conflict641 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form524 x)
    (h2 : form401 x < 0)
    (h3 : 0 < form41 x)
    (h4 : form1084 x ≤ 0)
    (h5 : 0 ≤ form1124 x)
    (h6 : form1212 x ≤ 0)
    (h7 : 0 ≤ form1234 x)
    (h8 : 0 ≤ form1584 x)
    (h9 : 0 ≤ form1644 x)
    (h10 : form1752 x ≤ 0)
    : False := by
  unfold form719 form524 form401 form41 form1084 form1124 form1212 form1234 form1584 form1644 form1752 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 642 would falsify these necessary sign disjuncts. -/
theorem conflict642 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form515 x)
    (h2 : 0 < form238 x)
    (h3 : form112 x < 0)
    (h4 : form60 x < 0)
    (h5 : 0 < form39 x)
    (h6 : 0 ≤ form1316 x)
    (h7 : form1368 x ≤ 0)
    (h8 : 0 ≤ form1497 x)
    (h9 : form1658 x ≤ 0)
    (h10 : 0 ≤ form1764 x)
    : False := by
  unfold form719 form515 form238 form112 form60 form39 form1316 form1368 form1497 form1658 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 643 would falsify these necessary sign disjuncts. -/
theorem conflict643 (x : Fin 35 → ℝ)
    (h0 : 0 < form689 x)
    (h1 : 0 < form687 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form519 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form463 x)
    (h7 : 0 < form238 x)
    (h8 : form112 x < 0)
    (h9 : form60 x < 0)
    (h10 : form1088 x ≤ 0)
    : False := by
  unfold form689 form687 form524 form522 form519 form515 form463 form238 form112 form60 form1088 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 644 would falsify these necessary sign disjuncts. -/
theorem conflict644 (x : Fin 35 → ℝ)
    (h0 : 0 < form689 x)
    (h1 : 0 < form687 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form375 x)
    (h5 : 0 < form238 x)
    (h6 : form62 x < 0)
    (h7 : form60 x < 0)
    (h8 : 0 < form41 x)
    (h9 : 0 < form39 x)
    (h10 : form1494 x ≤ 0)
    : False := by
  unfold form689 form687 form524 form522 form375 form238 form62 form60 form41 form39 form1494 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 645 would falsify these necessary sign disjuncts. -/
theorem conflict645 (x : Fin 35 → ℝ)
    (h0 : 0 < form689 x)
    (h1 : 0 < form524 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form519 x)
    (h4 : 0 < form515 x)
    (h5 : 0 < form463 x)
    (h6 : 0 < form375 x)
    (h7 : 0 < form238 x)
    (h8 : form62 x < 0)
    (h9 : 0 < form41 x)
    (h10 : form1582 x ≤ 0)
    : False := by
  unfold form689 form524 form522 form519 form515 form463 form375 form238 form62 form41 form1582 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 646 would falsify these necessary sign disjuncts. -/
theorem conflict646 (x : Fin 35 → ℝ)
    (h0 : 0 < form687 x)
    (h1 : 0 < form524 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form519 x)
    (h4 : 0 < form463 x)
    (h5 : 0 < form375 x)
    (h6 : form62 x < 0)
    (h7 : form60 x < 0)
    (h8 : 0 < form41 x)
    (h9 : 0 < form39 x)
    (h10 : form1175 x ≤ 0)
    : False := by
  unfold form687 form524 form522 form519 form463 form375 form62 form60 form41 form39 form1175 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 647 would falsify these necessary sign disjuncts. -/
theorem conflict647 (x : Fin 35 → ℝ)
    (h0 : 0 < form1758 x)
    (h1 : 0 < form620 x)
    (h2 : 0 < form615 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form515 x)
    (h5 : 0 < form463 x)
    (h6 : 0 < form375 x)
    (h7 : 0 < form238 x)
    (h8 : 0 < form41 x)
    (h9 : form890 x ≤ 0)
    (h10 : form1630 x ≤ 0)
    (h11 : 0 ≤ form1764 x)
    : False := by
  unfold form1758 form620 form615 form522 form515 form463 form375 form238 form41 form890 form1630 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 648 would falsify these necessary sign disjuncts. -/
theorem conflict648 (x : Fin 35 → ℝ)
    (h0 : 0 < form1740 x)
    (h1 : 0 < form1066 x)
    (h2 : form1037 x < 0)
    (h3 : form1020 x < 0)
    (h4 : 0 < form1013 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form504 x)
    (h7 : 0 < form63 x)
    (h8 : form62 x < 0)
    (h9 : 0 < form41 x)
    (h10 : form1029 x ≤ 0)
    (h11 : 0 ≤ form1100 x)
    : False := by
  unfold form1740 form1066 form1037 form1020 form1013 form522 form504 form63 form62 form41 form1029 form1100 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 2 * h3 + 8 * h4 + 4 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 4 * h9 + 1 * h10 + 3 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 649 would falsify these necessary sign disjuncts. -/
theorem conflict649 (x : Fin 35 → ℝ)
    (h0 : form1700 x < 0)
    (h1 : 0 < form1084 x)
    (h2 : form1060 x < 0)
    (h3 : form793 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form719 x)
    (h7 : 0 < form717 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form175 x)
    (h10 : form112 x < 0)
    (h11 : 0 ≤ form1218 x)
    : False := by
  unfold form1700 form1084 form1060 form793 form731 form729 form719 form717 form522 form175 form112 form1218 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 650 would falsify these necessary sign disjuncts. -/
theorem conflict650 (x : Fin 35 → ℝ)
    (h0 : form1700 x < 0)
    (h1 : 0 < form1084 x)
    (h2 : form793 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form175 x)
    (h9 : form112 x < 0)
    (h10 : form1060 x ≤ 0)
    (h11 : 0 ≤ form1218 x)
    : False := by
  unfold form1700 form1084 form793 form731 form729 form719 form717 form522 form175 form112 form1060 form1218 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 651 would falsify these necessary sign disjuncts. -/
theorem conflict651 (x : Fin 35 → ℝ)
    (h0 : form1700 x < 0)
    (h1 : 0 < form1084 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form175 x)
    (h8 : form112 x < 0)
    (h9 : form793 x ≤ 0)
    (h10 : form1060 x ≤ 0)
    (h11 : 0 ≤ form1218 x)
    : False := by
  unfold form1700 form1084 form731 form729 form719 form717 form522 form175 form112 form793 form1060 form1218 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 652 would falsify these necessary sign disjuncts. -/
theorem conflict652 (x : Fin 35 → ℝ)
    (h0 : form1700 x < 0)
    (h1 : form1060 x < 0)
    (h2 : form793 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form175 x)
    (h9 : form112 x < 0)
    (h10 : 0 ≤ form1084 x)
    (h11 : 0 ≤ form1218 x)
    : False := by
  unfold form1700 form1060 form793 form731 form729 form719 form717 form522 form175 form112 form1084 form1218 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 653 would falsify these necessary sign disjuncts. -/
theorem conflict653 (x : Fin 35 → ℝ)
    (h0 : form1700 x < 0)
    (h1 : form793 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form175 x)
    (h8 : form112 x < 0)
    (h9 : form1060 x ≤ 0)
    (h10 : 0 ≤ form1084 x)
    (h11 : 0 ≤ form1218 x)
    : False := by
  unfold form1700 form793 form731 form729 form719 form717 form522 form175 form112 form1060 form1084 form1218 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 654 would falsify these necessary sign disjuncts. -/
theorem conflict654 (x : Fin 35 → ℝ)
    (h0 : 0 < form1673 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form717 x)
    (h3 : 0 < form689 x)
    (h4 : 0 < form687 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form515 x)
    (h7 : form401 x < 0)
    (h8 : 0 < form238 x)
    (h9 : form112 x < 0)
    (h10 : form60 x < 0)
    (h11 : 0 < form39 x)
    : False := by
  unfold form1673 form729 form717 form689 form687 form522 form515 form401 form238 form112 form60 form39 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 655 would falsify these necessary sign disjuncts. -/
theorem conflict655 (x : Fin 35 → ℝ)
    (h0 : 0 < form1656 x)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form238 x)
    (h8 : form1257 x ≤ 0)
    (h9 : 0 ≤ form1497 x)
    (h10 : form1644 x ≤ 0)
    (h11 : form1658 x ≤ 0)
    : False := by
  unfold form1656 form1013 form731 form729 form717 form522 form515 form238 form1257 form1497 form1644 form1658 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 2 * h3 + 1 * h4 + 2 * h5 + 2 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 2 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 656 would falsify these necessary sign disjuncts. -/
theorem conflict656 (x : Fin 35 → ℝ)
    (h0 : form1645 x < 0)
    (h1 : form1062 x < 0)
    (h2 : form1020 x < 0)
    (h3 : 0 < form1013 x)
    (h4 : form892 x < 0)
    (h5 : form401 x < 0)
    (h6 : form112 x < 0)
    (h7 : 0 < form41 x)
    (h8 : 0 ≤ form1060 x)
    (h9 : 0 ≤ form1234 x)
    (h10 : 0 ≤ form1313 x)
    (h11 : 0 ≤ form1497 x)
    : False := by
  unfold form1645 form1062 form1020 form1013 form892 form401 form112 form41 form1060 form1234 form1313 form1497 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 4 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 657 would falsify these necessary sign disjuncts. -/
theorem conflict657 (x : Fin 35 → ℝ)
    (h0 : 0 < form1644 x)
    (h1 : form1037 x < 0)
    (h2 : 0 < form524 x)
    (h3 : 0 < form375 x)
    (h4 : 0 < form238 x)
    (h5 : form112 x < 0)
    (h6 : 0 < form41 x)
    (h7 : 0 < form39 x)
    (h8 : 0 ≤ form1060 x)
    (h9 : 0 ≤ form1109 x)
    (h10 : form1167 x ≤ 0)
    (h11 : 0 ≤ form1764 x)
    : False := by
  unfold form1644 form1037 form524 form375 form238 form112 form41 form39 form1060 form1109 form1167 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 658 would falsify these necessary sign disjuncts. -/
theorem conflict658 (x : Fin 35 → ℝ)
    (h0 : 0 < form1644 x)
    (h1 : 0 < form719 x)
    (h2 : 0 < form689 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form41 x)
    (h6 : form1084 x ≤ 0)
    (h7 : 0 ≤ form1124 x)
    (h8 : form1212 x ≤ 0)
    (h9 : 0 ≤ form1442 x)
    (h10 : form1497 x ≤ 0)
    (h11 : 0 ≤ form1756 x)
    : False := by
  unfold form1644 form719 form689 form524 form522 form41 form1084 form1124 form1212 form1442 form1497 form1756 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 659 would falsify these necessary sign disjuncts. -/
theorem conflict659 (x : Fin 35 → ℝ)
    (h0 : 0 < form1644 x)
    (h1 : 0 < form719 x)
    (h2 : 0 < form689 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form519 x)
    (h5 : 0 < form375 x)
    (h6 : form62 x < 0)
    (h7 : 0 ≤ form1060 x)
    (h8 : 0 ≤ form1068 x)
    (h9 : form1108 x ≤ 0)
    (h10 : form1167 x ≤ 0)
    (h11 : 0 ≤ form1384 x)
    : False := by
  unfold form1644 form719 form689 form524 form519 form375 form62 form1060 form1068 form1108 form1167 form1384 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 660 would falsify these necessary sign disjuncts. -/
theorem conflict660 (x : Fin 35 → ℝ)
    (h0 : 0 < form1606 x)
    (h1 : 0 < form620 x)
    (h2 : 0 < form615 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form515 x)
    (h5 : 0 < form463 x)
    (h6 : 0 < form375 x)
    (h7 : 0 < form238 x)
    (h8 : 0 < form41 x)
    (h9 : form890 x ≤ 0)
    (h10 : form1630 x ≤ 0)
    (h11 : 0 ≤ form1764 x)
    : False := by
  unfold form1606 form620 form615 form522 form515 form463 form375 form238 form41 form890 form1630 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 661 would falsify these necessary sign disjuncts. -/
theorem conflict661 (x : Fin 35 → ℝ)
    (h0 : form1497 x < 0)
    (h1 : 0 < form1441 x)
    (h2 : 0 < form1029 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form510 x)
    (h8 : form112 x < 0)
    (h9 : form1028 x ≤ 0)
    (h10 : form1065 x ≤ 0)
    (h11 : 0 ≤ form1765 x)
    : False := by
  unfold form1497 form1441 form1029 form731 form719 form522 form515 form510 form112 form1028 form1065 form1765 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 662 would falsify these necessary sign disjuncts. -/
theorem conflict662 (x : Fin 35 → ℝ)
    (h0 : form1497 x < 0)
    (h1 : 0 < form1417 x)
    (h2 : form1020 x < 0)
    (h3 : form944 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form463 x)
    (h8 : 0 < form41 x)
    (h9 : 0 < form39 x)
    (h10 : form1060 x ≤ 0)
    (h11 : 0 ≤ form1764 x)
    : False := by
  unfold form1497 form1417 form1020 form944 form731 form719 form717 form463 form41 form39 form1060 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 4 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 2 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 663 would falsify these necessary sign disjuncts. -/
theorem conflict663 (x : Fin 35 → ℝ)
    (h0 : form1497 x < 0)
    (h1 : 0 < form1029 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form510 x)
    (h8 : form93 x < 0)
    (h9 : 0 < form92 x)
    (h10 : form1028 x ≤ 0)
    (h11 : 0 ≤ form1607 x)
    : False := by
  unfold form1497 form1029 form731 form729 form719 form717 form522 form510 form93 form92 form1028 form1607 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 664 would falsify these necessary sign disjuncts. -/
theorem conflict664 (x : Fin 35 → ℝ)
    (h0 : form1497 x < 0)
    (h1 : form1020 x < 0)
    (h2 : form944 x < 0)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form463 x)
    (h7 : 0 < form41 x)
    (h8 : 0 < form39 x)
    (h9 : form1060 x ≤ 0)
    (h10 : 0 ≤ form1442 x)
    (h11 : 0 ≤ form1764 x)
    : False := by
  unfold form1497 form1020 form944 form719 form717 form522 form463 form41 form39 form1060 form1442 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 6 * h1 + 2 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 4 * h7 + 3 * h8 + 2 * h9 + 1 * h10 + 2 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 665 would falsify these necessary sign disjuncts. -/
theorem conflict665 (x : Fin 35 → ℝ)
    (h0 : form1497 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form689 x)
    (h5 : 0 < form687 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form238 x)
    (h9 : form1044 x ≤ 0)
    (h10 : 0 ≤ form1092 x)
    (h11 : 0 ≤ form1560 x)
    : False := by
  unfold form1497 form731 form729 form717 form689 form687 form522 form515 form238 form1044 form1092 form1560 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 666 would falsify these necessary sign disjuncts. -/
theorem conflict666 (x : Fin 35 → ℝ)
    (h0 : 0 < form1473 x)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form519 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form41 x)
    (h9 : form1060 x ≤ 0)
    (h10 : 0 ≤ form1194 x)
    (h11 : form1212 x ≤ 0)
    : False := by
  unfold form1473 form1020 form1013 form731 form729 form522 form519 form515 form41 form1060 form1194 form1212 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 667 would falsify these necessary sign disjuncts. -/
theorem conflict667 (x : Fin 35 → ℝ)
    (h0 : form1466 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form689 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form515 x)
    (h6 : form401 x < 0)
    (h7 : 0 < form238 x)
    (h8 : form62 x < 0)
    (h9 : 0 ≤ form1313 x)
    (h10 : 0 ≤ form1442 x)
    (h11 : form1644 x ≤ 0)
    : False := by
  unfold form1466 form1013 form689 form524 form522 form515 form401 form238 form62 form1313 form1442 form1644 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 668 would falsify these necessary sign disjuncts. -/
theorem conflict668 (x : Fin 35 → ℝ)
    (h0 : 0 < form1417 x)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : form939 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form687 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form463 x)
    (h8 : form401 x < 0)
    (h9 : form60 x < 0)
    (h10 : form1226 x ≤ 0)
    (h11 : 0 ≤ form1313 x)
    : False := by
  unfold form1417 form1020 form1013 form939 form731 form687 form522 form463 form401 form60 form1226 form1313 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 4 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 669 would falsify these necessary sign disjuncts. -/
theorem conflict669 (x : Fin 35 → ℝ)
    (h0 : 0 < form1416 x)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form522 x)
    (h7 : form99 x < 0)
    (h8 : form60 x < 0)
    (h9 : form1226 x ≤ 0)
    (h10 : 0 ≤ form1313 x)
    (h11 : form1497 x ≤ 0)
    : False := by
  unfold form1416 form1020 form1013 form731 form729 form717 form522 form99 form60 form1226 form1313 form1497 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 2 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 670 would falsify these necessary sign disjuncts. -/
theorem conflict670 (x : Fin 35 → ℝ)
    (h0 : form1344 x < 0)
    (h1 : form1065 x < 0)
    (h2 : form1024 x < 0)
    (h3 : 0 < form719 x)
    (h4 : form62 x < 0)
    (h5 : form60 x < 0)
    (h6 : 0 < form41 x)
    (h7 : 0 < form39 x)
    (h8 : 0 ≤ form1066 x)
    (h9 : 0 ≤ form1313 x)
    (h10 : form1444 x ≤ 0)
    (h11 : 0 ≤ form1497 x)
    : False := by
  unfold form1344 form1065 form1024 form719 form62 form60 form41 form39 form1066 form1313 form1444 form1497 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 4 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 3 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 671 would falsify these necessary sign disjuncts. -/
theorem conflict671 (x : Fin 35 → ℝ)
    (h0 : form1344 x < 0)
    (h1 : form1065 x < 0)
    (h2 : form1024 x < 0)
    (h3 : 0 < form719 x)
    (h4 : form62 x < 0)
    (h5 : form60 x < 0)
    (h6 : 0 < form41 x)
    (h7 : 0 < form39 x)
    (h8 : 0 ≤ form1066 x)
    (h9 : 0 ≤ form1313 x)
    (h10 : form1460 x ≤ 0)
    (h11 : 0 ≤ form1497 x)
    : False := by
  unfold form1344 form1065 form1024 form719 form62 form60 form41 form39 form1066 form1313 form1460 form1497 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 4 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 3 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 672 would falsify these necessary sign disjuncts. -/
theorem conflict672 (x : Fin 35 → ℝ)
    (h0 : form1344 x < 0)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form41 x)
    (h6 : form1028 x ≤ 0)
    (h7 : form1212 x ≤ 0)
    (h8 : 0 ≤ form1234 x)
    (h9 : form1263 x ≤ 0)
    (h10 : 0 ≤ form1313 x)
    (h11 : 0 ≤ form1497 x)
    : False := by
  unfold form1344 form1020 form1013 form719 form522 form41 form1028 form1212 form1234 form1263 form1313 form1497 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 6 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 673 would falsify these necessary sign disjuncts. -/
theorem conflict673 (x : Fin 35 → ℝ)
    (h0 : form1344 x < 0)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form522 x)
    (h5 : form1100 x ≤ 0)
    (h6 : 0 ≤ form1154 x)
    (h7 : form1212 x ≤ 0)
    (h8 : 0 ≤ form1234 x)
    (h9 : form1263 x ≤ 0)
    (h10 : 0 ≤ form1313 x)
    (h11 : 0 ≤ form1752 x)
    : False := by
  unfold form1344 form1020 form1013 form719 form522 form1100 form1154 form1212 form1234 form1263 form1313 form1752 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 4 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 674 would falsify these necessary sign disjuncts. -/
theorem conflict674 (x : Fin 35 → ℝ)
    (h0 : 0 < form1296 x)
    (h1 : 0 < form1065 x)
    (h2 : form939 x < 0)
    (h3 : 0 < form717 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form519 x)
    (h7 : 0 < form515 x)
    (h8 : form401 x < 0)
    (h9 : form1060 x ≤ 0)
    (h10 : 0 ≤ form1584 x)
    (h11 : form1644 x ≤ 0)
    : False := by
  unfold form1296 form1065 form939 form717 form524 form522 form519 form515 form401 form1060 form1584 form1644 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 675 would falsify these necessary sign disjuncts. -/
theorem conflict675 (x : Fin 35 → ℝ)
    (h0 : 0 < form1295 x)
    (h1 : form1024 x < 0)
    (h2 : form1020 x < 0)
    (h3 : 0 < form719 x)
    (h4 : 0 < form689 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form41 x)
    (h7 : 0 < form39 x)
    (h8 : form1060 x ≤ 0)
    (h9 : form1212 x ≤ 0)
    (h10 : 0 ≤ form1234 x)
    (h11 : form1740 x ≤ 0)
    : False := by
  unfold form1295 form1024 form1020 form719 form689 form515 form41 form39 form1060 form1212 form1234 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 676 would falsify these necessary sign disjuncts. -/
theorem conflict676 (x : Fin 35 → ℝ)
    (h0 : form1278 x < 0)
    (h1 : 0 < form620 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form519 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form463 x)
    (h7 : 0 < form375 x)
    (h8 : form62 x < 0)
    (h9 : form60 x < 0)
    (h10 : 0 < form41 x)
    (h11 : 0 < form39 x)
    : False := by
  unfold form1278 form620 form524 form522 form519 form515 form463 form375 form62 form60 form41 form39 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 2 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 677 would falsify these necessary sign disjuncts. -/
theorem conflict677 (x : Fin 35 → ℝ)
    (h0 : form1258 x < 0)
    (h1 : form1020 x < 0)
    (h2 : form913 x < 0)
    (h3 : 0 < form689 x)
    (h4 : 0 < form515 x)
    (h5 : 0 < form238 x)
    (h6 : 0 < form39 x)
    (h7 : form1044 x ≤ 0)
    (h8 : 0 ≤ form1092 x)
    (h9 : 0 ≤ form1257 x)
    (h10 : 0 ≤ form1313 x)
    (h11 : form1368 x ≤ 0)
    : False := by
  unfold form1258 form1020 form913 form689 form515 form238 form39 form1044 form1092 form1257 form1313 form1368 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 678 would falsify these necessary sign disjuncts. -/
theorem conflict678 (x : Fin 35 → ℝ)
    (h0 : form1212 x < 0)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form687 x)
    (h8 : 0 < form522 x)
    (h9 : form80 x < 0)
    (h10 : 0 < form41 x)
    (h11 : 0 ≤ form1321 x)
    : False := by
  unfold form1212 form1020 form1013 form731 form729 form719 form717 form687 form522 form80 form41 form1321 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 679 would falsify these necessary sign disjuncts. -/
theorem conflict679 (x : Fin 35 → ℝ)
    (h0 : form1174 x < 0)
    (h1 : 0 < form620 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form519 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form463 x)
    (h7 : 0 < form375 x)
    (h8 : form62 x < 0)
    (h9 : form60 x < 0)
    (h10 : 0 < form41 x)
    (h11 : 0 < form39 x)
    : False := by
  unfold form1174 form620 form524 form522 form519 form515 form463 form375 form62 form60 form41 form39 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 680 would falsify these necessary sign disjuncts. -/
theorem conflict680 (x : Fin 35 → ℝ)
    (h0 : 0 < form1101 x)
    (h1 : form995 x < 0)
    (h2 : form879 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form157 x)
    (h8 : form60 x < 0)
    (h9 : form890 x ≤ 0)
    (h10 : 0 ≤ form1542 x)
    (h11 : 0 ≤ form1752 x)
    : False := by
  unfold form1101 form995 form879 form731 form729 form717 form522 form157 form60 form890 form1542 form1752 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 681 would falsify these necessary sign disjuncts. -/
theorem conflict681 (x : Fin 35 → ℝ)
    (h0 : 0 < form1101 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form689 x)
    (h6 : 0 < form687 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form41 x)
    (h9 : form890 x ≤ 0)
    (h10 : form1044 x ≤ 0)
    (h11 : 0 ≤ form1218 x)
    : False := by
  unfold form1101 form731 form729 form719 form717 form689 form687 form522 form41 form890 form1044 form1218 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 682 would falsify these necessary sign disjuncts. -/
theorem conflict682 (x : Fin 35 → ℝ)
    (h0 : 0 < form1101 x)
    (h1 : 0 < form719 x)
    (h2 : form401 x < 0)
    (h3 : 0 < form39 x)
    (h4 : form890 x ≤ 0)
    (h5 : form1044 x ≤ 0)
    (h6 : form1100 x ≤ 0)
    (h7 : 0 ≤ form1234 x)
    (h8 : form1263 x ≤ 0)
    (h9 : 0 ≤ form1313 x)
    (h10 : 0 ≤ form1497 x)
    (h11 : form1756 x ≤ 0)
    : False := by
  unfold form1101 form719 form401 form39 form890 form1044 form1100 form1234 form1263 form1313 form1497 form1756 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 683 would falsify these necessary sign disjuncts. -/
theorem conflict683 (x : Fin 35 → ℝ)
    (h0 : form1100 x < 0)
    (h1 : 0 < form1065 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form129 x)
    (h7 : form60 x < 0)
    (h8 : form1060 x ≤ 0)
    (h9 : form1159 x ≤ 0)
    (h10 : 0 ≤ form1194 x)
    (h11 : 0 ≤ form1560 x)
    : False := by
  unfold form1100 form1065 form731 form729 form717 form522 form129 form60 form1060 form1159 form1194 form1560 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 2 * h3 + 2 * h4 + 3 * h5 + 1 * h6 + 2 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 684 would falsify these necessary sign disjuncts. -/
theorem conflict684 (x : Fin 35 → ℝ)
    (h0 : form1086 x < 0)
    (h1 : form1020 x < 0)
    (h2 : form892 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form238 x)
    (h7 : 0 < form19 x)
    (h8 : 0 ≤ form1084 x)
    (h9 : form1167 x ≤ 0)
    (h10 : 0 ≤ form1313 x)
    (h11 : form1740 x ≤ 0)
    : False := by
  unfold form1086 form1020 form892 form731 form729 form717 form238 form19 form1084 form1167 form1313 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 685 would falsify these necessary sign disjuncts. -/
theorem conflict685 (x : Fin 35 → ℝ)
    (h0 : 0 < form1069 x)
    (h1 : 0 < form1065 x)
    (h2 : form1020 x < 0)
    (h3 : 0 < form1013 x)
    (h4 : form892 x < 0)
    (h5 : 0 < form731 x)
    (h6 : 0 < form729 x)
    (h7 : 0 < form717 x)
    (h8 : 0 < form522 x)
    (h9 : form60 x < 0)
    (h10 : form1060 x ≤ 0)
    (h11 : 0 ≤ form1733 x)
    : False := by
  unfold form1069 form1065 form1020 form1013 form892 form731 form729 form717 form522 form60 form1060 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 686 would falsify these necessary sign disjuncts. -/
theorem conflict686 (x : Fin 35 → ℝ)
    (h0 : 0 < form1065 x)
    (h1 : form1061 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : form892 x < 0)
    (h4 : 0 < form522 x)
    (h5 : 0 < form504 x)
    (h6 : form401 x < 0)
    (h7 : 0 ≤ form1060 x)
    (h8 : form1292 x ≤ 0)
    (h9 : 0 ≤ form1313 x)
    (h10 : 0 ≤ form1384 x)
    (h11 : 0 ≤ form1497 x)
    : False := by
  unfold form1065 form1061 form1013 form892 form522 form504 form401 form1060 form1292 form1313 form1384 form1497 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 687 would falsify these necessary sign disjuncts. -/
theorem conflict687 (x : Fin 35 → ℝ)
    (h0 : form1062 x < 0)
    (h1 : form1024 x < 0)
    (h2 : 0 < form463 x)
    (h3 : form401 x < 0)
    (h4 : form62 x < 0)
    (h5 : 0 < form41 x)
    (h6 : 0 < form39 x)
    (h7 : form890 x ≤ 0)
    (h8 : 0 ≤ form1060 x)
    (h9 : form1191 x ≤ 0)
    (h10 : 0 ≤ form1313 x)
    (h11 : 0 ≤ form1497 x)
    : False := by
  unfold form1062 form1024 form463 form401 form62 form41 form39 form890 form1060 form1191 form1313 form1497 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 688 would falsify these necessary sign disjuncts. -/
theorem conflict688 (x : Fin 35 → ℝ)
    (h0 : form1062 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form515 x)
    (h3 : 0 < form463 x)
    (h4 : 0 < form129 x)
    (h5 : form112 x < 0)
    (h6 : 0 < form41 x)
    (h7 : form890 x ≤ 0)
    (h8 : 0 ≤ form1060 x)
    (h9 : form1368 x ≤ 0)
    (h10 : 0 ≤ form1497 x)
    (h11 : 0 ≤ form1764 x)
    : False := by
  unfold form1062 form719 form515 form463 form129 form112 form41 form890 form1060 form1368 form1497 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 689 would falsify these necessary sign disjuncts. -/
theorem conflict689 (x : Fin 35 → ℝ)
    (h0 : form1061 x < 0)
    (h1 : form1013 x < 0)
    (h2 : form890 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form504 x)
    (h7 : 0 < form129 x)
    (h8 : 0 < form39 x)
    (h9 : 0 ≤ form1292 x)
    (h10 : form1644 x ≤ 0)
    (h11 : 0 ≤ form1752 x)
    : False := by
  unfold form1061 form1013 form890 form731 form729 form717 form504 form129 form39 form1292 form1644 form1752 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 690 would falsify these necessary sign disjuncts. -/
theorem conflict690 (x : Fin 35 → ℝ)
    (h0 : form1061 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form504 x)
    (h5 : 0 < form129 x)
    (h6 : 0 < form39 x)
    (h7 : form890 x ≤ 0)
    (h8 : form1013 x ≤ 0)
    (h9 : 0 ≤ form1292 x)
    (h10 : form1644 x ≤ 0)
    (h11 : 0 ≤ form1752 x)
    : False := by
  unfold form1061 form731 form729 form717 form504 form129 form39 form890 form1013 form1292 form1644 form1752 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 2 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 691 would falsify these necessary sign disjuncts. -/
theorem conflict691 (x : Fin 35 → ℝ)
    (h0 : form1060 x < 0)
    (h1 : 0 < form1029 x)
    (h2 : form1020 x < 0)
    (h3 : form892 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form522 x)
    (h8 : form60 x < 0)
    (h9 : 0 ≤ form1065 x)
    (h10 : form1116 x ≤ 0)
    (h11 : 0 ≤ form1218 x)
    : False := by
  unfold form1060 form1029 form1020 form892 form731 form729 form717 form522 form60 form1065 form1116 form1218 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 692 would falsify these necessary sign disjuncts. -/
theorem conflict692 (x : Fin 35 → ℝ)
    (h0 : form1060 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form463 x)
    (h6 : 0 < form129 x)
    (h7 : form60 x < 0)
    (h8 : 0 ≤ form1065 x)
    (h9 : form1100 x ≤ 0)
    (h10 : form1159 x ≤ 0)
    (h11 : 0 ≤ form1560 x)
    : False := by
  unfold form1060 form731 form729 form717 form522 form463 form129 form60 form1065 form1100 form1159 form1560 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 693 would falsify these necessary sign disjuncts. -/
theorem conflict693 (x : Fin 35 → ℝ)
    (h0 : form1046 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form221 x)
    (h7 : 0 < form39 x)
    (h8 : form890 x ≤ 0)
    (h9 : 0 ≤ form1092 x)
    (h10 : form1271 x ≤ 0)
    (h11 : 0 ≤ form1313 x)
    : False := by
  unfold form1046 form731 form729 form719 form717 form522 form221 form39 form890 form1092 form1271 form1313 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 694 would falsify these necessary sign disjuncts. -/
theorem conflict694 (x : Fin 35 → ℝ)
    (h0 : form1044 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form515 x)
    (h5 : form401 x < 0)
    (h6 : 0 < form238 x)
    (h7 : 0 < form41 x)
    (h8 : 0 ≤ form1124 x)
    (h9 : 0 ≤ form1313 x)
    (h10 : 0 ≤ form1442 x)
    (h11 : form1524 x ≤ 0)
    : False := by
  unfold form1044 form1013 form524 form522 form515 form401 form238 form41 form1124 form1313 form1442 form1524 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 4 * h1 + 1 * h2 + 3 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 695 would falsify these necessary sign disjuncts. -/
theorem conflict695 (x : Fin 35 → ℝ)
    (h0 : form1041 x < 0)
    (h1 : 0 < form689 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form519 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form463 x)
    (h7 : 0 < form375 x)
    (h8 : 0 < form238 x)
    (h9 : form112 x < 0)
    (h10 : form62 x < 0)
    (h11 : 0 < form41 x)
    : False := by
  unfold form1041 form689 form524 form522 form519 form515 form463 form375 form238 form112 form62 form41 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 696 would falsify these necessary sign disjuncts. -/
theorem conflict696 (x : Fin 35 → ℝ)
    (h0 : 0 < form1029 x)
    (h1 : form1020 x < 0)
    (h2 : form892 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form687 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form463 x)
    (h9 : 0 < form129 x)
    (h10 : form60 x < 0)
    (h11 : form1108 x ≤ 0)
    : False := by
  unfold form1029 form1020 form892 form731 form729 form717 form687 form522 form463 form129 form60 form1108 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 697 would falsify these necessary sign disjuncts. -/
theorem conflict697 (x : Fin 35 → ℝ)
    (h0 : form1024 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form519 x)
    (h6 : 0 < form463 x)
    (h7 : form60 x < 0)
    (h8 : 0 < form39 x)
    (h9 : form1191 x ≤ 0)
    (h10 : form1226 x ≤ 0)
    (h11 : 0 ≤ form1313 x)
    : False := by
  unfold form1024 form731 form729 form717 form522 form519 form463 form60 form39 form1191 form1226 form1313 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 698 would falsify these necessary sign disjuncts. -/
theorem conflict698 (x : Fin 35 → ℝ)
    (h0 : form1024 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form689 x)
    (h3 : 0 < form522 x)
    (h4 : form401 x < 0)
    (h5 : form62 x < 0)
    (h6 : form60 x < 0)
    (h7 : 0 < form41 x)
    (h8 : 0 < form39 x)
    (h9 : 0 ≤ form1313 x)
    (h10 : 0 ≤ form1442 x)
    (h11 : form1444 x ≤ 0)
    : False := by
  unfold form1024 form719 form689 form522 form401 form62 form60 form41 form39 form1313 form1442 form1444 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 3 * h5 + 1 * h6 + 4 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 699 would falsify these necessary sign disjuncts. -/
theorem conflict699 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : form939 x < 0)
    (h3 : 0 < form719 x)
    (h4 : 0 < form689 x)
    (h5 : 0 < form687 x)
    (h6 : 0 < form463 x)
    (h7 : 0 < form129 x)
    (h8 : form62 x < 0)
    (h9 : 0 < form41 x)
    (h10 : form1220 x ≤ 0)
    (h11 : 0 ≤ form1418 x)
    : False := by
  unfold form1020 form1013 form939 form719 form689 form687 form463 form129 form62 form41 form1220 form1418 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 3 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

#print axioms conflict699
end E827Upper.Hard34352390144
