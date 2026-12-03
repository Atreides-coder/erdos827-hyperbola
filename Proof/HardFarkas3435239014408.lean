module

public import Proof.HardForms34352390144
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace E827Upper.Hard34352390144
set_option maxHeartbeats 0
set_option maxRecDepth 20000

/-- Falsifying clause 800 would falsify these necessary sign disjuncts. -/
theorem conflict800 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form689 x)
    (h2 : 0 < form687 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form519 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form463 x)
    (h8 : 0 < form238 x)
    (h9 : form112 x < 0)
    (h10 : form62 x < 0)
    (h11 : form60 x < 0)
    (h12 : form1120 x ≤ 0)
    : False := by
  unfold form719 form689 form687 form524 form522 form519 form515 form463 form238 form112 form62 form60 form1120 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 801 would falsify these necessary sign disjuncts. -/
theorem conflict801 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form689 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form519 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form463 x)
    (h7 : form401 x < 0)
    (h8 : 0 < form238 x)
    (h9 : form112 x < 0)
    (h10 : form62 x < 0)
    (h11 : 0 < form41 x)
    (h12 : 0 ≤ form1802 x)
    : False := by
  unfold form719 form689 form524 form522 form519 form515 form463 form401 form238 form112 form62 form41 form1802 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 802 would falsify these necessary sign disjuncts. -/
theorem conflict802 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form524 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form519 x)
    (h4 : 0 < form375 x)
    (h5 : 0 < form175 x)
    (h6 : form62 x < 0)
    (h7 : 0 < form41 x)
    (h8 : form1065 x ≤ 0)
    (h9 : 0 ≤ form1124 x)
    (h10 : form1359 x ≤ 0)
    (h11 : 0 ≤ form1442 x)
    (h12 : form1497 x ≤ 0)
    : False := by
  unfold form719 form524 form522 form519 form375 form175 form62 form41 form1065 form1124 form1359 form1442 form1497 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 803 would falsify these necessary sign disjuncts. -/
theorem conflict803 (x : Fin 35 → ℝ)
    (h0 : 0 < form689 x)
    (h1 : 0 < form687 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form519 x)
    (h4 : 0 < form515 x)
    (h5 : 0 < form375 x)
    (h6 : 0 < form238 x)
    (h7 : form112 x < 0)
    (h8 : form62 x < 0)
    (h9 : form60 x < 0)
    (h10 : 0 < form41 x)
    (h11 : 0 < form39 x)
    (h12 : form1072 x ≤ 0)
    : False := by
  unfold form689 form687 form522 form519 form515 form375 form238 form112 form62 form60 form41 form39 form1072 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 804 would falsify these necessary sign disjuncts. -/
theorem conflict804 (x : Fin 35 → ℝ)
    (h0 : 0 < form620 x)
    (h1 : 0 < form615 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form515 x)
    (h4 : 0 < form375 x)
    (h5 : 0 < form238 x)
    (h6 : form112 x < 0)
    (h7 : form60 x < 0)
    (h8 : 0 < form41 x)
    (h9 : form890 x ≤ 0)
    (h10 : form1060 x ≤ 0)
    (h11 : 0 ≤ form1452 x)
    (h12 : 0 ≤ form1764 x)
    : False := by
  unfold form620 form615 form522 form515 form375 form238 form112 form60 form41 form890 form1060 form1452 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 805 would falsify these necessary sign disjuncts. -/
theorem conflict805 (x : Fin 35 → ℝ)
    (h0 : 0 < form524 x)
    (h1 : 0 < form522 x)
    (h2 : 0 < form519 x)
    (h3 : 0 < form463 x)
    (h4 : form401 x < 0)
    (h5 : 0 < form375 x)
    (h6 : 0 < form175 x)
    (h7 : 0 < form129 x)
    (h8 : form62 x < 0)
    (h9 : form60 x < 0)
    (h10 : 0 < form41 x)
    (h11 : 0 < form39 x)
    (h12 : form1540 x ≤ 0)
    : False := by
  unfold form524 form522 form519 form463 form401 form375 form175 form129 form62 form60 form41 form39 form1540 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 806 would falsify these necessary sign disjuncts. -/
theorem conflict806 (x : Fin 35 → ℝ)
    (h0 : 0 < form524 x)
    (h1 : 0 < form522 x)
    (h2 : 0 < form519 x)
    (h3 : 0 < form463 x)
    (h4 : form401 x < 0)
    (h5 : 0 < form375 x)
    (h6 : 0 < form175 x)
    (h7 : 0 < form129 x)
    (h8 : form62 x < 0)
    (h9 : form60 x < 0)
    (h10 : 0 < form41 x)
    (h11 : 0 < form39 x)
    (h12 : form1564 x ≤ 0)
    : False := by
  unfold form524 form522 form519 form463 form401 form375 form175 form129 form62 form60 form41 form39 form1564 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 807 would falsify these necessary sign disjuncts. -/
theorem conflict807 (x : Fin 35 → ℝ)
    (h0 : 0 < form1756 x)
    (h1 : form1740 x < 0)
    (h2 : form1046 x < 0)
    (h3 : 0 < form689 x)
    (h4 : 0 < form620 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form238 x)
    (h7 : 0 < form41 x)
    (h8 : 0 < form19 x)
    (h9 : form890 x ≤ 0)
    (h10 : 0 ≤ form971 x)
    (h11 : 0 ≤ form1044 x)
    (h12 : 0 ≤ form1100 x)
    (h13 : form1644 x ≤ 0)
    : False := by
  unfold form1756 form1740 form1046 form689 form620 form515 form238 form41 form19 form890 form971 form1044 form1100 form1644 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 808 would falsify these necessary sign disjuncts. -/
theorem conflict808 (x : Fin 35 → ℝ)
    (h0 : form1753 x < 0)
    (h1 : 0 < form1296 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form689 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form238 x)
    (h7 : 0 < form39 x)
    (h8 : 0 ≤ form1497 x)
    (h9 : form1630 x ≤ 0)
    (h10 : form1644 x ≤ 0)
    (h11 : form1658 x ≤ 0)
    (h12 : 0 ≤ form1752 x)
    (h13 : 0 ≤ form1764 x)
    : False := by
  unfold form1753 form1296 form731 form717 form689 form515 form238 form39 form1497 form1630 form1644 form1658 form1752 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 3 * h5 + 3 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 809 would falsify these necessary sign disjuncts. -/
theorem conflict809 (x : Fin 35 → ℝ)
    (h0 : form1740 x < 0)
    (h1 : form1714 x < 0)
    (h2 : form1020 x < 0)
    (h3 : 0 < form734 x)
    (h4 : 0 < form731 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form463 x)
    (h7 : 0 < form238 x)
    (h8 : 0 < form41 x)
    (h9 : 0 < form39 x)
    (h10 : 0 ≤ form1497 x)
    (h11 : form1630 x ≤ 0)
    (h12 : form1644 x ≤ 0)
    (h13 : 0 ≤ form1764 x)
    : False := by
  unfold form1740 form1714 form1020 form734 form731 form515 form463 form238 form41 form39 form1497 form1630 form1644 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 3 * h5 + 1 * h6 + 3 * h7 + 2 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 810 would falsify these necessary sign disjuncts. -/
theorem conflict810 (x : Fin 35 → ℝ)
    (h0 : form1740 x < 0)
    (h1 : form1644 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form689 x)
    (h7 : 0 < form687 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form238 x)
    (h10 : 0 < form129 x)
    (h11 : form112 x < 0)
    (h12 : 0 ≤ form1084 x)
    (h13 : form1108 x ≤ 0)
    : False := by
  unfold form1740 form1644 form731 form729 form719 form717 form689 form687 form515 form238 form129 form112 form1084 form1108 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 2 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 811 would falsify these necessary sign disjuncts. -/
theorem conflict811 (x : Fin 35 → ℝ)
    (h0 : form1740 x < 0)
    (h1 : form1644 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form689 x)
    (h7 : 0 < form687 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form238 x)
    (h10 : 0 < form129 x)
    (h11 : form112 x < 0)
    (h12 : 0 ≤ form1092 x)
    (h13 : form1108 x ≤ 0)
    : False := by
  unfold form1740 form1644 form731 form729 form719 form717 form689 form687 form515 form238 form129 form112 form1092 form1108 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 3 * h6 + 1 * h7 + 3 * h8 + 3 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 812 would falsify these necessary sign disjuncts. -/
theorem conflict812 (x : Fin 35 → ℝ)
    (h0 : form1740 x < 0)
    (h1 : 0 < form1452 x)
    (h2 : form1060 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form129 x)
    (h10 : form112 x < 0)
    (h11 : form60 x < 0)
    (h12 : 0 ≤ form1044 x)
    (h13 : form1100 x ≤ 0)
    : False := by
  unfold form1740 form1452 form1060 form731 form729 form719 form717 form522 form515 form129 form112 form60 form1044 form1100 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 3 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 813 would falsify these necessary sign disjuncts. -/
theorem conflict813 (x : Fin 35 → ℝ)
    (h0 : form1740 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form689 x)
    (h6 : 0 < form687 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form238 x)
    (h9 : 0 < form129 x)
    (h10 : form112 x < 0)
    (h11 : form1044 x ≤ 0)
    (h12 : 0 ≤ form1092 x)
    (h13 : form1108 x ≤ 0)
    : False := by
  unfold form1740 form731 form729 form719 form717 form689 form687 form515 form238 form129 form112 form1044 form1092 form1108 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 3 * h5 + 1 * h6 + 3 * h7 + 3 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 814 would falsify these necessary sign disjuncts. -/
theorem conflict814 (x : Fin 35 → ℝ)
    (h0 : form1700 x < 0)
    (h1 : 0 < form1359 x)
    (h2 : form1020 x < 0)
    (h3 : 0 < form1013 x)
    (h4 : form925 x < 0)
    (h5 : form892 x < 0)
    (h6 : 0 < form731 x)
    (h7 : 0 < form729 x)
    (h8 : 0 < form717 x)
    (h9 : 0 < form615 x)
    (h10 : 0 < form522 x)
    (h11 : 0 < form41 x)
    (h12 : form1060 x ≤ 0)
    (h13 : 0 ≤ form1218 x)
    : False := by
  unfold form1700 form1359 form1020 form1013 form925 form892 form731 form729 form717 form615 form522 form41 form1060 form1218 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 4 * h2 + 4 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 3 * h10 + 2 * h11 + 2 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 815 would falsify these necessary sign disjuncts. -/
theorem conflict815 (x : Fin 35 → ℝ)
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
    (h11 : form112 x < 0)
    (h12 : 0 < form41 x)
    (h13 : 0 ≤ form1321 x)
    : False := by
  unfold form1700 form1060 form1020 form1013 form731 form729 form719 form717 form522 form519 form515 form112 form41 form1321 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 816 would falsify these necessary sign disjuncts. -/
theorem conflict816 (x : Fin 35 → ℝ)
    (h0 : form1700 x < 0)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form519 x)
    (h9 : 0 < form515 x)
    (h10 : form112 x < 0)
    (h11 : 0 < form41 x)
    (h12 : form1060 x ≤ 0)
    (h13 : 0 ≤ form1321 x)
    : False := by
  unfold form1700 form1020 form1013 form731 form729 form719 form717 form522 form519 form515 form112 form41 form1060 form1321 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 817 would falsify these necessary sign disjuncts. -/
theorem conflict817 (x : Fin 35 → ℝ)
    (h0 : form1700 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form689 x)
    (h6 : 0 < form687 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form238 x)
    (h9 : 0 < form129 x)
    (h10 : form112 x < 0)
    (h11 : form60 x < 0)
    (h12 : 0 ≤ form1044 x)
    (h13 : form1108 x ≤ 0)
    : False := by
  unfold form1700 form731 form729 form719 form717 form689 form687 form515 form238 form129 form112 form60 form1044 form1108 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 818 would falsify these necessary sign disjuncts. -/
theorem conflict818 (x : Fin 35 → ℝ)
    (h0 : form1584 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form689 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form238 x)
    (h8 : form60 x < 0)
    (h9 : form1084 x ≤ 0)
    (h10 : 0 ≤ form1124 x)
    (h11 : form1226 x ≤ 0)
    (h12 : 0 ≤ form1313 x)
    (h13 : 0 ≤ form1442 x)
    : False := by
  unfold form1584 form1013 form719 form689 form524 form522 form515 form238 form60 form1084 form1124 form1226 form1313 form1442 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 2 * h5 + 2 * h6 + 2 * h7 + 1 * h8 + 2 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 819 would falsify these necessary sign disjuncts. -/
theorem conflict819 (x : Fin 35 → ℝ)
    (h0 : form1518 x < 0)
    (h1 : 0 < form689 x)
    (h2 : 0 < form687 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form519 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form463 x)
    (h8 : 0 < form375 x)
    (h9 : 0 < form238 x)
    (h10 : form62 x < 0)
    (h11 : form60 x < 0)
    (h12 : 0 < form41 x)
    (h13 : 0 < form39 x)
    : False := by
  unfold form1518 form689 form687 form524 form522 form519 form515 form463 form375 form238 form62 form60 form41 form39 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 2 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 820 would falsify these necessary sign disjuncts. -/
theorem conflict820 (x : Fin 35 → ℝ)
    (h0 : form1497 x < 0)
    (h1 : 0 < form1101 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form689 x)
    (h7 : 0 < form687 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form41 x)
    (h10 : form890 x ≤ 0)
    (h11 : form1044 x ≤ 0)
    (h12 : 0 ≤ form1234 x)
    (h13 : 0 ≤ form1560 x)
    : False := by
  unfold form1497 form1101 form731 form729 form719 form717 form689 form687 form522 form41 form890 form1044 form1234 form1560 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 821 would falsify these necessary sign disjuncts. -/
theorem conflict821 (x : Fin 35 → ℝ)
    (h0 : form1497 x < 0)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form689 x)
    (h8 : 0 < form687 x)
    (h9 : 0 < form522 x)
    (h10 : 0 < form41 x)
    (h11 : form1212 x ≤ 0)
    (h12 : 0 ≤ form1234 x)
    (h13 : 0 ≤ form1560 x)
    : False := by
  unfold form1497 form1020 form1013 form731 form729 form719 form717 form689 form687 form522 form41 form1212 form1234 form1560 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 822 would falsify these necessary sign disjuncts. -/
theorem conflict822 (x : Fin 35 → ℝ)
    (h0 : 0 < form1473 x)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form519 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form463 x)
    (h9 : form60 x < 0)
    (h10 : form1060 x ≤ 0)
    (h11 : form1212 x ≤ 0)
    (h12 : form1226 x ≤ 0)
    (h13 : 0 ≤ form1313 x)
    : False := by
  unfold form1473 form1020 form1013 form731 form729 form522 form519 form515 form463 form60 form1060 form1212 form1226 form1313 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 4 * h2 + 1 * h3 + 1 * h4 + 3 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 823 would falsify these necessary sign disjuncts. -/
theorem conflict823 (x : Fin 35 → ℝ)
    (h0 : form1449 x < 0)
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
    (h11 : form1226 x ≤ 0)
    (h12 : 0 ≤ form1313 x)
    (h13 : 0 ≤ form1497 x)
    : False := by
  unfold form1449 form1020 form1013 form807 form731 form729 form717 form522 form463 form62 form60 form1226 form1313 form1497 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 8 * h2 + 2 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 6 * h7 + 1 * h8 + 1 * h9 + 4 * h10 + 2 * h11 + 3 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 824 would falsify these necessary sign disjuncts. -/
theorem conflict824 (x : Fin 35 → ℝ)
    (h0 : form1438 x < 0)
    (h1 : 0 < form689 x)
    (h2 : 0 < form687 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form519 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form463 x)
    (h8 : 0 < form375 x)
    (h9 : 0 < form238 x)
    (h10 : form62 x < 0)
    (h11 : form60 x < 0)
    (h12 : 0 < form41 x)
    (h13 : 0 < form39 x)
    : False := by
  unfold form1438 form689 form687 form524 form522 form519 form515 form463 form375 form238 form62 form60 form41 form39 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 825 would falsify these necessary sign disjuncts. -/
theorem conflict825 (x : Fin 35 → ℝ)
    (h0 : 0 < form1368 x)
    (h1 : 0 < form1101 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form41 x)
    (h6 : 0 ≤ form832 x)
    (h7 : form890 x ≤ 0)
    (h8 : 0 ≤ form943 x)
    (h9 : form1013 x ≤ 0)
    (h10 : form1044 x ≤ 0)
    (h11 : form1092 x ≤ 0)
    (h12 : form1257 x ≤ 0)
    (h13 : form1740 x ≤ 0)
    : False := by
  unfold form1368 form1101 form731 form729 form719 form41 form832 form890 form943 form1013 form1044 form1092 form1257 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 2 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 826 would falsify these necessary sign disjuncts. -/
theorem conflict826 (x : Fin 35 → ℝ)
    (h0 : 0 < form1334 x)
    (h1 : form1020 x < 0)
    (h2 : form793 x < 0)
    (h3 : 0 < form615 x)
    (h4 : 0 < form515 x)
    (h5 : 0 < form463 x)
    (h6 : 0 < form238 x)
    (h7 : form112 x < 0)
    (h8 : 0 < form41 x)
    (h9 : 0 < form39 x)
    (h10 : form890 x ≤ 0)
    (h11 : 0 ≤ form1335 x)
    (h12 : form1359 x ≤ 0)
    (h13 : 0 ≤ form1764 x)
    : False := by
  unfold form1334 form1020 form793 form615 form515 form463 form238 form112 form41 form39 form890 form1335 form1359 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 2 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 2 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 827 would falsify these necessary sign disjuncts. -/
theorem conflict827 (x : Fin 35 → ℝ)
    (h0 : 0 < form1288 x)
    (h1 : 0 < form1066 x)
    (h2 : form1062 x < 0)
    (h3 : form1024 x < 0)
    (h4 : form944 x < 0)
    (h5 : 0 < form719 x)
    (h6 : form401 x < 0)
    (h7 : 0 < form76 x)
    (h8 : form62 x < 0)
    (h9 : 0 < form41 x)
    (h10 : 0 < form36 x)
    (h11 : form904 x ≤ 0)
    (h12 : form1065 x ≤ 0)
    (h13 : form1636 x ≤ 0)
    : False := by
  unfold form1288 form1066 form1062 form1024 form944 form719 form401 form76 form62 form41 form36 form904 form1065 form1636 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 6 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 4 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 828 would falsify these necessary sign disjuncts. -/
theorem conflict828 (x : Fin 35 → ℝ)
    (h0 : form1226 x < 0)
    (h1 : form1024 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form175 x)
    (h7 : form62 x < 0)
    (h8 : form60 x < 0)
    (h9 : 0 < form41 x)
    (h10 : 0 < form39 x)
    (h11 : form1060 x ≤ 0)
    (h12 : 0 ≤ form1092 x)
    (h13 : 0 ≤ form1210 x)
    : False := by
  unfold form1226 form1024 form731 form729 form717 form522 form175 form62 form60 form41 form39 form1060 form1092 form1210 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 829 would falsify these necessary sign disjuncts. -/
theorem conflict829 (x : Fin 35 → ℝ)
    (h0 : form1226 x < 0)
    (h1 : form1020 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form175 x)
    (h7 : form62 x < 0)
    (h8 : form60 x < 0)
    (h9 : 0 < form41 x)
    (h10 : 0 < form39 x)
    (h11 : form1060 x ≤ 0)
    (h12 : 0 ≤ form1092 x)
    (h13 : 0 ≤ form1210 x)
    : False := by
  unfold form1226 form1020 form731 form729 form717 form522 form175 form62 form60 form41 form39 form1060 form1092 form1210 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 830 would falsify these necessary sign disjuncts. -/
theorem conflict830 (x : Fin 35 → ℝ)
    (h0 : 0 < form1217 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form129 x)
    (h8 : form112 x < 0)
    (h9 : form60 x < 0)
    (h10 : form1060 x ≤ 0)
    (h11 : 0 ≤ form1092 x)
    (h12 : form1100 x ≤ 0)
    (h13 : form1740 x ≤ 0)
    : False := by
  unfold form1217 form731 form729 form719 form717 form522 form515 form129 form112 form60 form1060 form1092 form1100 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 2 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 2 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 831 would falsify these necessary sign disjuncts. -/
theorem conflict831 (x : Fin 35 → ℝ)
    (h0 : 0 < form1143 x)
    (h1 : 0 < form1047 x)
    (h2 : form879 x < 0)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form519 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form175 x)
    (h8 : form1044 x ≤ 0)
    (h9 : form1065 x ≤ 0)
    (h10 : 0 ≤ form1124 x)
    (h11 : form1154 x ≤ 0)
    (h12 : form1191 x ≤ 0)
    (h13 : 0 ≤ form1442 x)
    : False := by
  unfold form1143 form1047 form879 form524 form522 form519 form515 form175 form1044 form1065 form1124 form1154 form1191 form1442 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 832 would falsify these necessary sign disjuncts. -/
theorem conflict832 (x : Fin 35 → ℝ)
    (h0 : 0 < form1101 x)
    (h1 : form1020 x < 0)
    (h2 : form807 x < 0)
    (h3 : 0 < form522 x)
    (h4 : 0 < form515 x)
    (h5 : 0 < form238 x)
    (h6 : 0 < form41 x)
    (h7 : 0 < form39 x)
    (h8 : form890 x ≤ 0)
    (h9 : form1092 x ≤ 0)
    (h10 : 0 ≤ form1178 x)
    (h11 : 0 ≤ form1194 x)
    (h12 : form1644 x ≤ 0)
    (h13 : 0 ≤ form1764 x)
    : False := by
  unfold form1101 form1020 form807 form522 form515 form238 form41 form39 form890 form1092 form1178 form1194 form1644 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 3 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 833 would falsify these necessary sign disjuncts. -/
theorem conflict833 (x : Fin 35 → ℝ)
    (h0 : 0 < form1101 x)
    (h1 : 0 < form719 x)
    (h2 : 0 < form689 x)
    (h3 : 0 < form515 x)
    (h4 : 0 < form238 x)
    (h5 : form112 x < 0)
    (h6 : 0 < form41 x)
    (h7 : form890 x ≤ 0)
    (h8 : 0 ≤ form1468 x)
    (h9 : 0 ≤ form1497 x)
    (h10 : form1630 x ≤ 0)
    (h11 : 0 ≤ form1733 x)
    (h12 : form1752 x ≤ 0)
    (h13 : 0 ≤ form1764 x)
    : False := by
  unfold form1101 form719 form689 form515 form238 form112 form41 form890 form1468 form1497 form1630 form1733 form1752 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 4 * h3 + 4 * h4 + 3 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 3 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 834 would falsify these necessary sign disjuncts. -/
theorem conflict834 (x : Fin 35 → ℝ)
    (h0 : 0 < form1069 x)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : form892 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form687 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form463 x)
    (h10 : 0 < form129 x)
    (h11 : form60 x < 0)
    (h12 : 0 < form41 x)
    (h13 : form1036 x ≤ 0)
    : False := by
  unfold form1069 form1020 form1013 form892 form731 form729 form717 form687 form522 form463 form129 form60 form41 form1036 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 4 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 835 would falsify these necessary sign disjuncts. -/
theorem conflict835 (x : Fin 35 → ℝ)
    (h0 : 0 < form1066 x)
    (h1 : form1060 x < 0)
    (h2 : form1020 x < 0)
    (h3 : 0 < form1013 x)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form719 x)
    (h7 : 0 < form717 x)
    (h8 : 0 < form522 x)
    (h9 : form62 x < 0)
    (h10 : form60 x < 0)
    (h11 : 0 < form41 x)
    (h12 : form1220 x ≤ 0)
    (h13 : 0 ≤ form1313 x)
    : False := by
  unfold form1066 form1060 form1020 form1013 form731 form729 form719 form717 form522 form62 form60 form41 form1220 form1313 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 4 * h2 + 6 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 3 * h8 + 2 * h9 + 2 * h10 + 3 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 836 would falsify these necessary sign disjuncts. -/
theorem conflict836 (x : Fin 35 → ℝ)
    (h0 : 0 < form1066 x)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form522 x)
    (h8 : form62 x < 0)
    (h9 : form60 x < 0)
    (h10 : 0 < form41 x)
    (h11 : form1060 x ≤ 0)
    (h12 : form1220 x ≤ 0)
    (h13 : 0 ≤ form1313 x)
    : False := by
  unfold form1066 form1020 form1013 form731 form729 form719 form717 form522 form62 form60 form41 form1060 form1220 form1313 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 4 * h1 + 6 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 3 * h7 + 2 * h8 + 2 * h9 + 3 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 837 would falsify these necessary sign disjuncts. -/
theorem conflict837 (x : Fin 35 → ℝ)
    (h0 : form1062 x < 0)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : form892 x < 0)
    (h4 : form401 x < 0)
    (h5 : 0 < form375 x)
    (h6 : form112 x < 0)
    (h7 : form62 x < 0)
    (h8 : 0 < form41 x)
    (h9 : 0 ≤ form1060 x)
    (h10 : form1167 x ≤ 0)
    (h11 : 0 ≤ form1234 x)
    (h12 : 0 ≤ form1313 x)
    (h13 : 0 ≤ form1497 x)
    : False := by
  unfold form1062 form1020 form1013 form892 form401 form375 form112 form62 form41 form1060 form1167 form1234 form1313 form1497 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 4 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 838 would falsify these necessary sign disjuncts. -/
theorem conflict838 (x : Fin 35 → ℝ)
    (h0 : form1062 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form375 x)
    (h5 : 0 < form175 x)
    (h6 : 0 < form129 x)
    (h7 : form62 x < 0)
    (h8 : 0 < form41 x)
    (h9 : form890 x ≤ 0)
    (h10 : 0 ≤ form1060 x)
    (h11 : 0 ≤ form1092 x)
    (h12 : form1167 x ≤ 0)
    (h13 : 0 ≤ form1752 x)
    : False := by
  unfold form1062 form731 form729 form717 form375 form175 form129 form62 form41 form890 form1060 form1092 form1167 form1752 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 839 would falsify these necessary sign disjuncts. -/
theorem conflict839 (x : Fin 35 → ℝ)
    (h0 : form1061 x < 0)
    (h1 : form1024 x < 0)
    (h2 : 0 < form719 x)
    (h3 : 0 < form689 x)
    (h4 : 0 < form504 x)
    (h5 : form401 x < 0)
    (h6 : 0 < form129 x)
    (h7 : form62 x < 0)
    (h8 : 0 < form41 x)
    (h9 : form890 x ≤ 0)
    (h10 : 0 ≤ form1060 x)
    (h11 : form1084 x ≤ 0)
    (h12 : 0 ≤ form1124 x)
    (h13 : 0 ≤ form1442 x)
    : False := by
  unfold form1061 form1024 form719 form689 form504 form401 form129 form62 form41 form890 form1060 form1084 form1124 form1442 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 3 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 840 would falsify these necessary sign disjuncts. -/
theorem conflict840 (x : Fin 35 → ℝ)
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
    (h12 : 0 ≤ form1194 x)
    (h13 : 0 ≤ form1560 x)
    : False := by
  unfold form1060 form1013 form731 form729 form717 form522 form129 form60 form41 form1028 form1065 form1159 form1194 form1560 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 2 * h2 + 2 * h3 + 2 * h4 + 4 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 841 would falsify these necessary sign disjuncts. -/
theorem conflict841 (x : Fin 35 → ℝ)
    (h0 : 0 < form1029 x)
    (h1 : form915 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form689 x)
    (h7 : 0 < form687 x)
    (h8 : 0 < form129 x)
    (h9 : form62 x < 0)
    (h10 : form60 x < 0)
    (h11 : 0 < form41 x)
    (h12 : form1076 x ≤ 0)
    (h13 : 0 ≤ form1384 x)
    : False := by
  unfold form1029 form915 form731 form729 form719 form717 form689 form687 form129 form62 form60 form41 form1076 form1384 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 842 would falsify these necessary sign disjuncts. -/
theorem conflict842 (x : Fin 35 → ℝ)
    (h0 : form1024 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form689 x)
    (h3 : 0 < form522 x)
    (h4 : form401 x < 0)
    (h5 : form62 x < 0)
    (h6 : form60 x < 0)
    (h7 : 0 < form41 x)
    (h8 : 0 < form39 x)
    (h9 : form1100 x ≤ 0)
    (h10 : 0 ≤ form1313 x)
    (h11 : 0 ≤ form1442 x)
    (h12 : form1636 x ≤ 0)
    (h13 : form1752 x ≤ 0)
    : False := by
  unfold form1024 form719 form689 form522 form401 form62 form60 form41 form39 form1100 form1313 form1442 form1636 form1752 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 6 * h0 + 2 * h1 + 3 * h2 + 1 * h3 + 2 * h4 + 5 * h5 + 1 * h6 + 5 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 843 would falsify these necessary sign disjuncts. -/
theorem conflict843 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : form939 x < 0)
    (h3 : 0 < form719 x)
    (h4 : 0 < form689 x)
    (h5 : 0 < form687 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form463 x)
    (h8 : form401 x < 0)
    (h9 : form62 x < 0)
    (h10 : 0 < form41 x)
    (h11 : 0 ≤ form1044 x)
    (h12 : form1212 x ≤ 0)
    (h13 : 0 ≤ form1239 x)
    : False := by
  unfold form1020 form1013 form939 form719 form689 form687 form522 form463 form401 form62 form41 form1044 form1212 form1239 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 4 * h1 + 2 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 3 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 844 would falsify these necessary sign disjuncts. -/
theorem conflict844 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : form929 x < 0)
    (h3 : form892 x < 0)
    (h4 : form793 x < 0)
    (h5 : 0 < form719 x)
    (h6 : 0 < form615 x)
    (h7 : form112 x < 0)
    (h8 : 0 < form41 x)
    (h9 : form1044 x ≤ 0)
    (h10 : form1065 x ≤ 0)
    (h11 : 0 ≤ form1124 x)
    (h12 : 0 ≤ form1234 x)
    (h13 : 0 ≤ form1486 x)
    : False := by
  unfold form1020 form1013 form929 form892 form793 form719 form615 form112 form41 form1044 form1065 form1124 form1234 form1486 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 845 would falsify these necessary sign disjuncts. -/
theorem conflict845 (x : Fin 35 → ℝ)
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
    (h11 : 0 < form41 x)
    (h12 : form1212 x ≤ 0)
    (h13 : 0 ≤ form1458 x)
    : False := by
  unfold form1020 form1013 form731 form729 form719 form717 form689 form687 form522 form515 form238 form41 form1212 form1458 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 846 would falsify these necessary sign disjuncts. -/
theorem conflict846 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form689 x)
    (h7 : 0 < form687 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form41 x)
    (h10 : form1212 x ≤ 0)
    (h11 : form1226 x ≤ 0)
    (h12 : 0 ≤ form1234 x)
    (h13 : 0 ≤ form1313 x)
    : False := by
  unfold form1020 form1013 form731 form729 form719 form717 form689 form687 form522 form41 form1212 form1226 form1234 form1313 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 6 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 2 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 847 would falsify these necessary sign disjuncts. -/
theorem conflict847 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form519 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form463 x)
    (h9 : form60 x < 0)
    (h10 : form1060 x ≤ 0)
    (h11 : form1226 x ≤ 0)
    (h12 : 0 ≤ form1313 x)
    (h13 : form1644 x ≤ 0)
    : False := by
  unfold form1020 form1013 form731 form729 form717 form522 form519 form515 form463 form60 form1060 form1226 form1313 form1644 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 4 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 4 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 848 would falsify these necessary sign disjuncts. -/
theorem conflict848 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form519 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form375 x)
    (h9 : 0 < form238 x)
    (h10 : 0 < form41 x)
    (h11 : form1167 x ≤ 0)
    (h12 : 0 ≤ form1194 x)
    (h13 : form1740 x ≤ 0)
    : False := by
  unfold form1020 form1013 form731 form729 form717 form522 form519 form515 form375 form238 form41 form1167 form1194 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 849 would falsify these necessary sign disjuncts. -/
theorem conflict849 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form515 x)
    (h4 : 0 < form463 x)
    (h5 : form401 x < 0)
    (h6 : 0 < form238 x)
    (h7 : form60 x < 0)
    (h8 : 0 < form41 x)
    (h9 : form1084 x ≤ 0)
    (h10 : 0 ≤ form1124 x)
    (h11 : 0 ≤ form1313 x)
    (h12 : form1444 x ≤ 0)
    (h13 : 0 ≤ form1497 x)
    : False := by
  unfold form1020 form1013 form522 form515 form463 form401 form238 form60 form41 form1084 form1124 form1313 form1444 form1497 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 6 * h1 + 3 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 850 would falsify these necessary sign disjuncts. -/
theorem conflict850 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form515 x)
    (h4 : 0 < form463 x)
    (h5 : form401 x < 0)
    (h6 : 0 < form238 x)
    (h7 : form60 x < 0)
    (h8 : 0 < form41 x)
    (h9 : form1084 x ≤ 0)
    (h10 : 0 ≤ form1124 x)
    (h11 : 0 ≤ form1313 x)
    (h12 : form1460 x ≤ 0)
    (h13 : 0 ≤ form1497 x)
    : False := by
  unfold form1020 form1013 form522 form515 form463 form401 form238 form60 form41 form1084 form1124 form1313 form1460 form1497 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 4 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 851 would falsify these necessary sign disjuncts. -/
theorem conflict851 (x : Fin 35 → ℝ)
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
    (h11 : form1212 x ≤ 0)
    (h12 : 0 ≤ form1321 x)
    (h13 : form1740 x ≤ 0)
    : False := by
  unfold form1020 form731 form729 form719 form717 form689 form687 form515 form238 form41 form39 form1212 form1321 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 852 would falsify these necessary sign disjuncts. -/
theorem conflict852 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form175 x)
    (h6 : form62 x < 0)
    (h7 : form60 x < 0)
    (h8 : 0 < form41 x)
    (h9 : 0 < form39 x)
    (h10 : form1060 x ≤ 0)
    (h11 : 0 ≤ form1092 x)
    (h12 : 0 ≤ form1210 x)
    (h13 : form1226 x ≤ 0)
    : False := by
  unfold form1020 form731 form729 form717 form522 form175 form62 form60 form41 form39 form1060 form1092 form1210 form1226 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 853 would falsify these necessary sign disjuncts. -/
theorem conflict853 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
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
    (h11 : 0 ≤ form1100 x)
    (h12 : form1226 x ≤ 0)
    (h13 : 0 ≤ form1566 x)
    : False := by
  unfold form1013 form731 form729 form717 form689 form687 form522 form515 form238 form1044 form1092 form1100 form1226 form1566 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 2 * h6 + 2 * h7 + 2 * h8 + 2 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 854 would falsify these necessary sign disjuncts. -/
theorem conflict854 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form687 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : form401 x < 0)
    (h8 : form62 x < 0)
    (h9 : form60 x < 0)
    (h10 : 0 < form41 x)
    (h11 : 0 ≤ form1313 x)
    (h12 : form1444 x ≤ 0)
    (h13 : 0 ≤ form1584 x)
    : False := by
  unfold form1013 form731 form729 form717 form687 form524 form522 form401 form62 form60 form41 form1313 form1444 form1584 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 3 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 855 would falsify these necessary sign disjuncts. -/
theorem conflict855 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form687 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : form401 x < 0)
    (h8 : form62 x < 0)
    (h9 : form60 x < 0)
    (h10 : 0 < form41 x)
    (h11 : 0 ≤ form1313 x)
    (h12 : form1460 x ≤ 0)
    (h13 : 0 ≤ form1584 x)
    : False := by
  unfold form1013 form731 form729 form717 form687 form524 form522 form401 form62 form60 form41 form1313 form1460 form1584 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 856 would falsify these necessary sign disjuncts. -/
theorem conflict856 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : 0 < form689 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form515 x)
    (h5 : form401 x < 0)
    (h6 : 0 < form238 x)
    (h7 : form62 x < 0)
    (h8 : 0 < form41 x)
    (h9 : form1212 x ≤ 0)
    (h10 : 0 ≤ form1313 x)
    (h11 : 0 ≤ form1442 x)
    (h12 : 0 ≤ form1468 x)
    (h13 : form1524 x ≤ 0)
    : False := by
  unfold form1013 form689 form524 form522 form515 form401 form238 form62 form41 form1212 form1313 form1442 form1468 form1524 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 1 * h1 + 1 * h2 + 3 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 857 would falsify these necessary sign disjuncts. -/
theorem conflict857 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : 0 < form689 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form515 x)
    (h5 : form401 x < 0)
    (h6 : 0 < form238 x)
    (h7 : form62 x < 0)
    (h8 : form1100 x ≤ 0)
    (h9 : form1212 x ≤ 0)
    (h10 : form1263 x ≤ 0)
    (h11 : 0 ≤ form1313 x)
    (h12 : 0 ≤ form1442 x)
    (h13 : 0 ≤ form1468 x)
    : False := by
  unfold form1013 form689 form524 form522 form515 form401 form238 form62 form1100 form1212 form1263 form1313 form1442 form1468 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 858 would falsify these necessary sign disjuncts. -/
theorem conflict858 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : 0 < form524 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form515 x)
    (h4 : form401 x < 0)
    (h5 : 0 < form238 x)
    (h6 : form60 x < 0)
    (h7 : 0 < form41 x)
    (h8 : form1028 x ≤ 0)
    (h9 : form1084 x ≤ 0)
    (h10 : 0 ≤ form1124 x)
    (h11 : form1263 x ≤ 0)
    (h12 : 0 ≤ form1313 x)
    (h13 : 0 ≤ form1442 x)
    : False := by
  unfold form1013 form524 form522 form515 form401 form238 form60 form41 form1028 form1084 form1124 form1263 form1313 form1442 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 1 * h1 + 3 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 859 would falsify these necessary sign disjuncts. -/
theorem conflict859 (x : Fin 35 → ℝ)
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
    (h12 : 0 < form41 x)
    (h13 : 0 ≤ form1794 x)
    : False := by
  unfold form939 form719 form689 form687 form524 form522 form519 form515 form463 form401 form112 form62 form41 form1794 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 860 would falsify these necessary sign disjuncts. -/
theorem conflict860 (x : Fin 35 → ℝ)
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
    (h11 : form112 x < 0)
    (h12 : form60 x < 0)
    (h13 : form1090 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form689 form687 form522 form519 form515 form463 form238 form112 form60 form1090 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 861 would falsify these necessary sign disjuncts. -/
theorem conflict861 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form689 x)
    (h5 : 0 < form687 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form519 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form375 x)
    (h10 : 0 < form238 x)
    (h11 : form112 x < 0)
    (h12 : form60 x < 0)
    (h13 : form1074 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form689 form687 form522 form519 form515 form375 form238 form112 form60 form1074 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 862 would falsify these necessary sign disjuncts. -/
theorem conflict862 (x : Fin 35 → ℝ)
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
    (h12 : 0 < form39 x)
    (h13 : form1484 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form689 form687 form515 form238 form129 form112 form60 form41 form39 form1484 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 863 would falsify these necessary sign disjuncts. -/
theorem conflict863 (x : Fin 35 → ℝ)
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
    (h11 : 0 ≤ form1044 x)
    (h12 : form1108 x ≤ 0)
    (h13 : 0 ≤ form1764 x)
    : False := by
  unfold form731 form729 form719 form717 form689 form687 form515 form238 form129 form112 form60 form1044 form1108 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 864 would falsify these necessary sign disjuncts. -/
theorem conflict864 (x : Fin 35 → ℝ)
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
    (h11 : 0 ≤ form1052 x)
    (h12 : form1108 x ≤ 0)
    (h13 : 0 ≤ form1764 x)
    : False := by
  unfold form731 form729 form719 form717 form689 form687 form515 form238 form129 form112 form60 form1052 form1108 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 2 * h5 + 2 * h6 + 2 * h7 + 1 * h8 + 2 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 865 would falsify these necessary sign disjuncts. -/
theorem conflict865 (x : Fin 35 → ℝ)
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
    (h11 : 0 ≤ form1084 x)
    (h12 : form1108 x ≤ 0)
    (h13 : 0 ≤ form1764 x)
    : False := by
  unfold form731 form729 form719 form717 form689 form687 form515 form238 form129 form112 form60 form1084 form1108 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 866 would falsify these necessary sign disjuncts. -/
theorem conflict866 (x : Fin 35 → ℝ)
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
    (h10 : 0 ≤ form1044 x)
    (h11 : form1108 x ≤ 0)
    (h12 : form1644 x ≤ 0)
    (h13 : 0 ≤ form1764 x)
    : False := by
  unfold form731 form729 form719 form717 form689 form687 form515 form238 form129 form112 form1044 form1108 form1644 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 3 * h4 + 1 * h5 + 3 * h6 + 3 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 867 would falsify these necessary sign disjuncts. -/
theorem conflict867 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form689 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form463 x)
    (h8 : 0 < form129 x)
    (h9 : form112 x < 0)
    (h10 : form1060 x ≤ 0)
    (h11 : 0 ≤ form1092 x)
    (h12 : form1100 x ≤ 0)
    (h13 : form1292 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form689 form522 form515 form463 form129 form112 form1060 form1092 form1100 form1292 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 868 would falsify these necessary sign disjuncts. -/
theorem conflict868 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form717 x)
    (h3 : 0 < form689 x)
    (h4 : 0 < form687 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form463 x)
    (h8 : 0 < form238 x)
    (h9 : 0 < form39 x)
    (h10 : form1281 x ≤ 0)
    (h11 : 0 ≤ form1497 x)
    (h12 : form1644 x ≤ 0)
    (h13 : form1658 x ≤ 0)
    : False := by
  unfold form731 form729 form717 form689 form687 form522 form515 form463 form238 form39 form1281 form1497 form1644 form1658 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 869 would falsify these necessary sign disjuncts. -/
theorem conflict869 (x : Fin 35 → ℝ)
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
    (h11 : 0 ≤ form1100 x)
    (h12 : form1226 x ≤ 0)
    (h13 : 0 ≤ form1566 x)
    : False := by
  unfold form731 form729 form717 form689 form687 form522 form515 form238 form39 form1044 form1092 form1100 form1226 form1566 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 2 * h7 + 1 * h8 + 2 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 870 would falsify these necessary sign disjuncts. -/
theorem conflict870 (x : Fin 35 → ℝ)
    (h0 : 0 < form689 x)
    (h1 : 0 < form687 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form519 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form463 x)
    (h7 : 0 < form375 x)
    (h8 : 0 < form238 x)
    (h9 : form62 x < 0)
    (h10 : form60 x < 0)
    (h11 : 0 < form41 x)
    (h12 : 0 < form39 x)
    (h13 : form1438 x ≤ 0)
    : False := by
  unfold form689 form687 form524 form522 form519 form515 form463 form375 form238 form62 form60 form41 form39 form1438 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 871 would falsify these necessary sign disjuncts. -/
theorem conflict871 (x : Fin 35 → ℝ)
    (h0 : 0 < form689 x)
    (h1 : 0 < form687 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form519 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form463 x)
    (h7 : 0 < form375 x)
    (h8 : 0 < form238 x)
    (h9 : form62 x < 0)
    (h10 : form60 x < 0)
    (h11 : 0 < form41 x)
    (h12 : 0 < form39 x)
    (h13 : form1518 x ≤ 0)
    : False := by
  unfold form689 form687 form524 form522 form519 form515 form463 form375 form238 form62 form60 form41 form39 form1518 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 872 would falsify these necessary sign disjuncts. -/
theorem conflict872 (x : Fin 35 → ℝ)
    (h0 : 0 < form1804 x)
    (h1 : form939 x < 0)
    (h2 : 0 < form719 x)
    (h3 : 0 < form689 x)
    (h4 : 0 < form687 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form519 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form463 x)
    (h10 : form401 x < 0)
    (h11 : form112 x < 0)
    (h12 : form62 x < 0)
    (h13 : form60 x < 0)
    (h14 : 0 < form41 x)
    : False := by
  unfold form1804 form939 form719 form689 form687 form524 form522 form519 form515 form463 form401 form112 form62 form60 form41 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 2 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 873 would falsify these necessary sign disjuncts. -/
theorem conflict873 (x : Fin 35 → ℝ)
    (h0 : 0 < form1785 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form717 x)
    (h3 : 0 < form689 x)
    (h4 : 0 < form687 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form519 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form463 x)
    (h10 : form401 x < 0)
    (h11 : 0 < form238 x)
    (h12 : form112 x < 0)
    (h13 : form60 x < 0)
    (h14 : 0 < form39 x)
    : False := by
  unfold form1785 form729 form717 form689 form687 form524 form522 form519 form515 form463 form401 form238 form112 form60 form39 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 2 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 874 would falsify these necessary sign disjuncts. -/
theorem conflict874 (x : Fin 35 → ℝ)
    (h0 : 0 < form1758 x)
    (h1 : form944 x < 0)
    (h2 : form866 x < 0)
    (h3 : 0 < form717 x)
    (h4 : 0 < form620 x)
    (h5 : 0 < form615 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form463 x)
    (h8 : 0 < form375 x)
    (h9 : 0 < form238 x)
    (h10 : 0 < form41 x)
    (h11 : 0 < form39 x)
    (h12 : form890 x ≤ 0)
    (h13 : form1167 x ≤ 0)
    (h14 : 0 ≤ form1764 x)
    : False := by
  unfold form1758 form944 form866 form717 form620 form615 form522 form463 form375 form238 form41 form39 form890 form1167 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 3 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 875 would falsify these necessary sign disjuncts. -/
theorem conflict875 (x : Fin 35 → ℝ)
    (h0 : form1753 x < 0)
    (h1 : form1024 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form515 x)
    (h5 : 0 < form463 x)
    (h6 : 0 < form238 x)
    (h7 : form112 x < 0)
    (h8 : form60 x < 0)
    (h9 : 0 < form41 x)
    (h10 : 0 ≤ form1052 x)
    (h11 : form1065 x ≤ 0)
    (h12 : 0 ≤ form1159 x)
    (h13 : form1630 x ≤ 0)
    (h14 : 0 ≤ form1764 x)
    : False := by
  unfold form1753 form1024 form731 form719 form515 form463 form238 form112 form60 form41 form1052 form1065 form1159 form1630 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 4 * h1 + 1 * h2 + 1 * h3 + 3 * h4 + 1 * h5 + 2 * h6 + 3 * h7 + 1 * h8 + 3 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 3 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 876 would falsify these necessary sign disjuncts. -/
theorem conflict876 (x : Fin 35 → ℝ)
    (h0 : form1740 x < 0)
    (h1 : form1344 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form689 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form238 x)
    (h9 : 0 < form41 x)
    (h10 : form1212 x ≤ 0)
    (h11 : 0 ≤ form1384 x)
    (h12 : 0 ≤ form1418 x)
    (h13 : form1658 x ≤ 0)
    (h14 : 0 ≤ form1764 x)
    : False := by
  unfold form1740 form1344 form1013 form719 form689 form524 form522 form515 form238 form41 form1212 form1384 form1418 form1658 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 2 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 1 * h6 + 3 * h7 + 3 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 877 would falsify these necessary sign disjuncts. -/
theorem conflict877 (x : Fin 35 → ℝ)
    (h0 : form1740 x < 0)
    (h1 : form1344 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form689 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form238 x)
    (h9 : 0 < form41 x)
    (h10 : form1212 x ≤ 0)
    (h11 : 0 ≤ form1384 x)
    (h12 : 0 ≤ form1418 x)
    (h13 : form1713 x ≤ 0)
    (h14 : 0 ≤ form1764 x)
    : False := by
  unfold form1740 form1344 form1013 form719 form689 form524 form522 form515 form238 form41 form1212 form1384 form1418 form1713 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 1 * h1 + 2 * h2 + 3 * h3 + 4 * h4 + 3 * h5 + 1 * h6 + 5 * h7 + 5 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 878 would falsify these necessary sign disjuncts. -/
theorem conflict878 (x : Fin 35 → ℝ)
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
    (h11 : form890 x ≤ 0)
    (h12 : form1044 x ≤ 0)
    (h13 : form1220 x ≤ 0)
    (h14 : 0 ≤ form1452 x)
    : False := by
  unfold form1740 form1154 form1101 form719 form689 form687 form515 form463 form238 form129 form41 form890 form1044 form1220 form1452 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 3 * h6 + 1 * h7 + 3 * h8 + 1 * h9 + 3 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 879 would falsify these necessary sign disjuncts. -/
theorem conflict879 (x : Fin 35 → ℝ)
    (h0 : form1740 x < 0)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form689 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form515 x)
    (h7 : form401 x < 0)
    (h8 : 0 < form238 x)
    (h9 : 0 < form41 x)
    (h10 : form1100 x ≤ 0)
    (h11 : form1212 x ≤ 0)
    (h12 : 0 ≤ form1234 x)
    (h13 : 0 ≤ form1313 x)
    (h14 : form1732 x ≤ 0)
    : False := by
  unfold form1740 form1020 form1013 form719 form689 form522 form515 form401 form238 form41 form1100 form1212 form1234 form1313 form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 4 * h1 + 6 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 880 would falsify these necessary sign disjuncts. -/
theorem conflict880 (x : Fin 35 → ℝ)
    (h0 : form1740 x < 0)
    (h1 : form939 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form463 x)
    (h6 : 0 < form375 x)
    (h7 : 0 < form238 x)
    (h8 : 0 < form129 x)
    (h9 : form112 x < 0)
    (h10 : 0 < form41 x)
    (h11 : 0 ≤ form1044 x)
    (h12 : form1100 x ≤ 0)
    (h13 : form1167 x ≤ 0)
    (h14 : 0 ≤ form1752 x)
    : False := by
  unfold form1740 form939 form731 form729 form717 form463 form375 form238 form129 form112 form41 form1044 form1100 form1167 form1752 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 2 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 881 would falsify these necessary sign disjuncts. -/
theorem conflict881 (x : Fin 35 → ℝ)
    (h0 : form1700 x < 0)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form519 x)
    (h9 : 0 < form515 x)
    (h10 : form112 x < 0)
    (h11 : 0 < form41 x)
    (h12 : form1060 x ≤ 0)
    (h13 : 0 ≤ form1084 x)
    (h14 : 0 ≤ form1733 x)
    : False := by
  unfold form1700 form1020 form1013 form731 form729 form719 form717 form522 form519 form515 form112 form41 form1060 form1084 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 882 would falsify these necessary sign disjuncts. -/
theorem conflict882 (x : Fin 35 → ℝ)
    (h0 : form1700 x < 0)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form687 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form515 x)
    (h9 : form401 x < 0)
    (h10 : 0 < form238 x)
    (h11 : form60 x < 0)
    (h12 : 0 ≤ form1178 x)
    (h13 : form1226 x ≤ 0)
    (h14 : 0 ≤ form1313 x)
    : False := by
  unfold form1700 form1020 form1013 form731 form729 form717 form687 form522 form515 form401 form238 form60 form1178 form1226 form1313 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 6 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 4 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 2 * h13 + 2 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 883 would falsify these necessary sign disjuncts. -/
theorem conflict883 (x : Fin 35 → ℝ)
    (h0 : 0 < form1657 x)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form522 x)
    (h6 : form112 x < 0)
    (h7 : 0 < form41 x)
    (h8 : form1100 x ≤ 0)
    (h9 : 0 ≤ form1210 x)
    (h10 : form1212 x ≤ 0)
    (h11 : 0 ≤ form1234 x)
    (h12 : form1263 x ≤ 0)
    (h13 : form1368 x ≤ 0)
    (h14 : 0 ≤ form1497 x)
    : False := by
  unfold form1657 form1020 form1013 form731 form719 form522 form112 form41 form1100 form1210 form1212 form1234 form1263 form1368 form1497 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 4 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 2 * h9 + 1 * h10 + 2 * h11 + 2 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 884 would falsify these necessary sign disjuncts. -/
theorem conflict884 (x : Fin 35 → ℝ)
    (h0 : form1584 x < 0)
    (h1 : form1065 x < 0)
    (h2 : form1024 x < 0)
    (h3 : form939 x < 0)
    (h4 : form807 x < 0)
    (h5 : 0 < form687 x)
    (h6 : 0 < form522 x)
    (h7 : form62 x < 0)
    (h8 : form60 x < 0)
    (h9 : 0 < form41 x)
    (h10 : 0 < form39 x)
    (h11 : 0 ≤ form1066 x)
    (h12 : 0 ≤ form1194 x)
    (h13 : 0 ≤ form1442 x)
    (h14 : 0 ≤ form1560 x)
    : False := by
  unfold form1584 form1065 form1024 form939 form807 form687 form522 form62 form60 form41 form39 form1066 form1194 form1442 form1560 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 4 * h2 + 2 * h3 + 2 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 3 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 885 would falsify these necessary sign disjuncts. -/
theorem conflict885 (x : Fin 35 → ℝ)
    (h0 : form1584 x < 0)
    (h1 : form1065 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : form401 x < 0)
    (h7 : form62 x < 0)
    (h8 : form60 x < 0)
    (h9 : 0 < form41 x)
    (h10 : form1028 x ≤ 0)
    (h11 : 0 ≤ form1066 x)
    (h12 : 0 ≤ form1313 x)
    (h13 : 0 ≤ form1442 x)
    (h14 : form1636 x ≤ 0)
    : False := by
  unfold form1584 form1065 form1013 form719 form524 form522 form401 form62 form60 form41 form1028 form1066 form1313 form1442 form1636 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 3 * h1 + 4 * h2 + 2 * h3 + 5 * h4 + 3 * h5 + 1 * h6 + 4 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 3 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 886 would falsify these necessary sign disjuncts. -/
theorem conflict886 (x : Fin 35 → ℝ)
    (h0 : 0 < form1417 x)
    (h1 : 0 < form1065 x)
    (h2 : form1061 x < 0)
    (h3 : form1020 x < 0)
    (h4 : 0 < form1013 x)
    (h5 : form892 x < 0)
    (h6 : 0 < form731 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form504 x)
    (h9 : 0 < form463 x)
    (h10 : form401 x < 0)
    (h11 : 0 < form41 x)
    (h12 : 0 ≤ form1060 x)
    (h13 : form1292 x ≤ 0)
    (h14 : 0 ≤ form1313 x)
    : False := by
  unfold form1417 form1065 form1061 form1020 form1013 form892 form731 form522 form504 form463 form401 form41 form1060 form1292 form1313 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 4 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 887 would falsify these necessary sign disjuncts. -/
theorem conflict887 (x : Fin 35 → ℝ)
    (h0 : 0 < form1417 x)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form689 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form463 x)
    (h8 : form401 x < 0)
    (h9 : form62 x < 0)
    (h10 : form60 x < 0)
    (h11 : 0 < form41 x)
    (h12 : form1068 x ≤ 0)
    (h13 : form1159 x ≤ 0)
    (h14 : 0 ≤ form1313 x)
    : False := by
  unfold form1417 form1020 form1013 form731 form719 form689 form522 form463 form401 form62 form60 form41 form1068 form1159 form1313 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 4 * h1 + 6 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 3 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 888 would falsify these necessary sign disjuncts. -/
theorem conflict888 (x : Fin 35 → ℝ)
    (h0 : form1295 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form463 x)
    (h8 : form401 x < 0)
    (h9 : form112 x < 0)
    (h10 : 0 < form41 x)
    (h11 : form1028 x ≤ 0)
    (h12 : 0 ≤ form1084 x)
    (h13 : form1292 x ≤ 0)
    (h14 : 0 ≤ form1313 x)
    : False := by
  unfold form1295 form1013 form731 form729 form719 form717 form522 form463 form401 form112 form41 form1028 form1084 form1292 form1313 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 4 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 3 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 889 would falsify these necessary sign disjuncts. -/
theorem conflict889 (x : Fin 35 → ℝ)
    (h0 : 0 < form1288 x)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : form948 x < 0)
    (h4 : 0 < form719 x)
    (h5 : 0 < form689 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form463 x)
    (h8 : form295 x < 0)
    (h9 : 0 < form238 x)
    (h10 : 0 < form169 x)
    (h11 : 0 < form41 x)
    (h12 : form1100 x ≤ 0)
    (h13 : form1212 x ≤ 0)
    (h14 : form1740 x ≤ 0)
    : False := by
  unfold form1288 form1020 form1013 form948 form719 form689 form515 form463 form295 form238 form169 form41 form1100 form1212 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 4 * h1 + 2 * h2 + 1 * h3 + 2 * h4 + 2 * h5 + 3 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 2 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 890 would falsify these necessary sign disjuncts. -/
theorem conflict890 (x : Fin 35 → ℝ)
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
    (h10 : form60 x < 0)
    (h11 : form1226 x ≤ 0)
    (h12 : 0 ≤ form1313 x)
    (h13 : 0 ≤ form1384 x)
    (h14 : 0 ≤ form1756 x)
    : False := by
  unfold form1212 form1020 form1013 form731 form729 form719 form717 form689 form687 form522 form60 form1226 form1313 form1384 form1756 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 4 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 891 would falsify these necessary sign disjuncts. -/
theorem conflict891 (x : Fin 35 → ℝ)
    (h0 : form1104 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form689 x)
    (h3 : 0 < form687 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form519 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form375 x)
    (h9 : 0 < form238 x)
    (h10 : form112 x < 0)
    (h11 : form62 x < 0)
    (h12 : form60 x < 0)
    (h13 : 0 < form41 x)
    (h14 : 0 < form39 x)
    : False := by
  unfold form1104 form719 form689 form687 form524 form522 form519 form515 form375 form238 form112 form62 form60 form41 form39 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 2 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 892 would falsify these necessary sign disjuncts. -/
theorem conflict892 (x : Fin 35 → ℝ)
    (h0 : 0 < form1101 x)
    (h1 : form1061 x < 0)
    (h2 : form1020 x < 0)
    (h3 : 0 < form719 x)
    (h4 : 0 < form504 x)
    (h5 : form401 x < 0)
    (h6 : 0 < form41 x)
    (h7 : 0 < form39 x)
    (h8 : form890 x ≤ 0)
    (h9 : form1044 x ≤ 0)
    (h10 : 0 ≤ form1060 x)
    (h11 : 0 ≤ form1234 x)
    (h12 : 0 ≤ form1313 x)
    (h13 : 0 ≤ form1521 x)
    (h14 : form1740 x ≤ 0)
    : False := by
  unfold form1101 form1061 form1020 form719 form504 form401 form41 form39 form890 form1044 form1060 form1234 form1313 form1521 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 3 * h6 + 2 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 893 would falsify these necessary sign disjuncts. -/
theorem conflict893 (x : Fin 35 → ℝ)
    (h0 : 0 < form1101 x)
    (h1 : form1020 x < 0)
    (h2 : form892 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form689 x)
    (h8 : 0 < form687 x)
    (h9 : 0 < form522 x)
    (h10 : 0 < form41 x)
    (h11 : form1044 x ≤ 0)
    (h12 : 0 ≤ form1218 x)
    (h13 : form1220 x ≤ 0)
    (h14 : 0 ≤ form1308 x)
    : False := by
  unfold form1101 form1020 form892 form731 form729 form719 form717 form689 form687 form522 form41 form1044 form1218 form1220 form1308 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 2 * h2 + 2 * h3 + 2 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 2 * h10 + 2 * h11 + 2 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 894 would falsify these necessary sign disjuncts. -/
theorem conflict894 (x : Fin 35 → ℝ)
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
    (h12 : 0 ≤ form1210 x)
    (h13 : form1226 x ≤ 0)
    (h14 : 0 ≤ form1234 x)
    : False := by
  unfold form1101 form731 form729 form719 form717 form689 form687 form522 form41 form39 form890 form1044 form1210 form1226 form1234 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 2 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 2 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 895 would falsify these necessary sign disjuncts. -/
theorem conflict895 (x : Fin 35 → ℝ)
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
    (h12 : form1226 x ≤ 0)
    (h13 : 0 ≤ form1234 x)
    (h14 : 0 ≤ form1313 x)
    : False := by
  unfold form1101 form731 form729 form719 form717 form689 form687 form522 form41 form39 form890 form1044 form1226 form1234 form1313 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 2 * h11 + 1 * h12 + 2 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 896 would falsify these necessary sign disjuncts. -/
theorem conflict896 (x : Fin 35 → ℝ)
    (h0 : 0 < form1101 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form463 x)
    (h7 : 0 < form375 x)
    (h8 : 0 < form129 x)
    (h9 : form60 x < 0)
    (h10 : 0 < form41 x)
    (h11 : form890 x ≤ 0)
    (h12 : form1060 x ≤ 0)
    (h13 : form1100 x ≤ 0)
    (h14 : form1574 x ≤ 0)
    : False := by
  unfold form1101 form731 form729 form719 form717 form522 form463 form375 form129 form60 form41 form890 form1060 form1100 form1574 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 897 would falsify these necessary sign disjuncts. -/
theorem conflict897 (x : Fin 35 → ℝ)
    (h0 : 0 < form1101 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form689 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form463 x)
    (h7 : 0 < form238 x)
    (h8 : 0 < form39 x)
    (h9 : form890 x ≤ 0)
    (h10 : 0 ≤ form943 x)
    (h11 : form1044 x ≤ 0)
    (h12 : 0 ≤ form1092 x)
    (h13 : form1226 x ≤ 0)
    (h14 : 0 ≤ form1313 x)
    : False := by
  unfold form1101 form731 form729 form689 form522 form515 form463 form238 form39 form890 form943 form1044 form1092 form1226 form1313 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 898 would falsify these necessary sign disjuncts. -/
theorem conflict898 (x : Fin 35 → ℝ)
    (h0 : 0 < form1101 x)
    (h1 : 0 < form719 x)
    (h2 : 0 < form689 x)
    (h3 : 0 < form515 x)
    (h4 : 0 < form238 x)
    (h5 : form112 x < 0)
    (h6 : 0 < form41 x)
    (h7 : form890 x ≤ 0)
    (h8 : form1092 x ≤ 0)
    (h9 : 0 ≤ form1297 x)
    (h10 : 0 ≤ form1468 x)
    (h11 : 0 ≤ form1497 x)
    (h12 : form1630 x ≤ 0)
    (h13 : form1752 x ≤ 0)
    (h14 : 0 ≤ form1764 x)
    : False := by
  unfold form1101 form719 form689 form515 form238 form112 form41 form890 form1092 form1297 form1468 form1497 form1630 form1752 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 3 * h3 + 3 * h4 + 2 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 3 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 899 would falsify these necessary sign disjuncts. -/
theorem conflict899 (x : Fin 35 → ℝ)
    (h0 : form1080 x < 0)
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
    : False := by
  unfold form1080 form689 form687 form524 form522 form519 form515 form463 form375 form238 form112 form62 form60 form41 form39 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

#print axioms conflict899
end E827Upper.Hard34352390144
