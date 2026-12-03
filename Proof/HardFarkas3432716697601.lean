module

public import Proof.HardForms34327166976
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace E827Upper.Hard34327166976
set_option maxHeartbeats 0
set_option maxRecDepth 20000

/-- Falsifying clause 100 would falsify these necessary sign disjuncts. -/
theorem conflict100 (x : Fin 35 → ℝ)
    (h0 : form1065 x < 0)
    (h1 : form180 x < 0)
    (h2 : 0 < form179 x)
    (h3 : 0 < form175 x)
    (h4 : 0 ≤ form1092 x)
    : False := by
  unfold form1065 form180 form179 form175 form1092 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 101 would falsify these necessary sign disjuncts. -/
theorem conflict101 (x : Fin 35 → ℝ)
    (h0 : 0 < form1056 x)
    (h1 : 0 < form717 x)
    (h2 : 0 < form519 x)
    (h3 : 0 < form212 x)
    (h4 : form1340 x ≤ 0)
    : False := by
  unfold form1056 form717 form519 form212 form1340 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 102 would falsify these necessary sign disjuncts. -/
theorem conflict102 (x : Fin 35 → ℝ)
    (h0 : 0 < form629 x)
    (h1 : 0 < form624 x)
    (h2 : 0 < form429 x)
    (h3 : 0 ≤ form1340 x)
    (h4 : form1588 x ≤ 0)
    : False := by
  unfold form629 form624 form429 form1340 form1588 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 103 would falsify these necessary sign disjuncts. -/
theorem conflict103 (x : Fin 35 → ℝ)
    (h0 : 0 < form629 x)
    (h1 : 0 < form429 x)
    (h2 : form78 x < 0)
    (h3 : 0 ≤ form1356 x)
    (h4 : form1620 x ≤ 0)
    : False := by
  unfold form629 form429 form78 form1356 form1620 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 104 would falsify these necessary sign disjuncts. -/
theorem conflict104 (x : Fin 35 → ℝ)
    (h0 : 0 < form629 x)
    (h1 : 0 < form429 x)
    (h2 : form1215 x ≤ 0)
    (h3 : 0 ≤ form1372 x)
    (h4 : form1734 x ≤ 0)
    : False := by
  unfold form629 form429 form1215 form1372 form1734 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 105 would falsify these necessary sign disjuncts. -/
theorem conflict105 (x : Fin 35 → ℝ)
    (h0 : 0 < form629 x)
    (h1 : 0 < form62 x)
    (h2 : 0 ≤ form1044 x)
    (h3 : form1076 x ≤ 0)
    (h4 : 0 ≤ form1156 x)
    : False := by
  unfold form629 form62 form1044 form1076 form1156 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 106 would falsify these necessary sign disjuncts. -/
theorem conflict106 (x : Fin 35 → ℝ)
    (h0 : 0 < form624 x)
    (h1 : 0 < form519 x)
    (h2 : form134 x < 0)
    (h3 : form1704 x ≤ 0)
    (h4 : 0 ≤ form1727 x)
    : False := by
  unfold form624 form519 form134 form1704 form1727 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 107 would falsify these necessary sign disjuncts. -/
theorem conflict107 (x : Fin 35 → ℝ)
    (h0 : 0 < form522 x)
    (h1 : form470 x < 0)
    (h2 : 0 < form465 x)
    (h3 : 0 ≤ form1480 x)
    (h4 : form1504 x ≤ 0)
    : False := by
  unfold form522 form470 form465 form1480 form1504 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 108 would falsify these necessary sign disjuncts. -/
theorem conflict108 (x : Fin 35 → ℝ)
    (h0 : 0 < form522 x)
    (h1 : form180 x < 0)
    (h2 : 0 < form179 x)
    (h3 : form1044 x ≤ 0)
    (h4 : 0 ≤ form1084 x)
    : False := by
  unfold form522 form180 form179 form1044 form1084 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 109 would falsify these necessary sign disjuncts. -/
theorem conflict109 (x : Fin 35 → ℝ)
    (h0 : 0 < form522 x)
    (h1 : form180 x < 0)
    (h2 : 0 < form179 x)
    (h3 : 0 ≤ form1156 x)
    (h4 : form1196 x ≤ 0)
    : False := by
  unfold form522 form180 form179 form1156 form1196 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 110 would falsify these necessary sign disjuncts. -/
theorem conflict110 (x : Fin 35 → ℝ)
    (h0 : form470 x < 0)
    (h1 : 0 < form465 x)
    (h2 : form247 x < 0)
    (h3 : form180 x < 0)
    (h4 : form1129 x ≤ 0)
    : False := by
  unfold form470 form465 form247 form180 form1129 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 111 would falsify these necessary sign disjuncts. -/
theorem conflict111 (x : Fin 35 → ℝ)
    (h0 : form470 x < 0)
    (h1 : 0 < form465 x)
    (h2 : 0 < form133 x)
    (h3 : 0 < form62 x)
    (h4 : form1260 x ≤ 0)
    : False := by
  unfold form470 form465 form133 form62 form1260 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 112 would falsify these necessary sign disjuncts. -/
theorem conflict112 (x : Fin 35 → ℝ)
    (h0 : 0 < form1733 x)
    (h1 : 0 < form629 x)
    (h2 : 0 < form429 x)
    (h3 : 0 ≤ form1340 x)
    (h4 : form1588 x ≤ 0)
    (h5 : form1734 x ≤ 0)
    : False := by
  unfold form1733 form629 form429 form1340 form1588 form1734 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 113 would falsify these necessary sign disjuncts. -/
theorem conflict113 (x : Fin 35 → ℝ)
    (h0 : 0 < form1731 x)
    (h1 : 0 < form766 x)
    (h2 : form765 x < 0)
    (h3 : 0 < form757 x)
    (h4 : form756 x < 0)
    (h5 : form738 x < 0)
    : False := by
  unfold form1731 form766 form765 form757 form756 form738 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 114 would falsify these necessary sign disjuncts. -/
theorem conflict114 (x : Fin 35 → ℝ)
    (h0 : form1725 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form246 x)
    (h3 : form180 x < 0)
    (h4 : form80 x < 0)
    (h5 : 0 < form62 x)
    : False := by
  unfold form1725 form719 form246 form180 form80 form62 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 115 would falsify these necessary sign disjuncts. -/
theorem conflict115 (x : Fin 35 → ℝ)
    (h0 : 0 < form1704 x)
    (h1 : 0 < form522 x)
    (h2 : form470 x < 0)
    (h3 : 0 < form465 x)
    (h4 : 0 < form429 x)
    (h5 : form1504 x ≤ 0)
    : False := by
  unfold form1704 form522 form470 form465 form429 form1504 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 116 would falsify these necessary sign disjuncts. -/
theorem conflict116 (x : Fin 35 → ℝ)
    (h0 : form1637 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form519 x)
    (h3 : 0 < form246 x)
    (h4 : 0 < form179 x)
    (h5 : form116 x < 0)
    : False := by
  unfold form1637 form719 form519 form246 form179 form116 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 117 would falsify these necessary sign disjuncts. -/
theorem conflict117 (x : Fin 35 → ℝ)
    (h0 : form1527 x < 0)
    (h1 : form1046 x < 0)
    (h2 : 0 < form510 x)
    (h3 : 0 < form429 x)
    (h4 : 0 ≤ form1044 x)
    (h5 : 0 ≤ form1727 x)
    : False := by
  unfold form1527 form1046 form510 form429 form1044 form1727 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 118 would falsify these necessary sign disjuncts. -/
theorem conflict118 (x : Fin 35 → ℝ)
    (h0 : 0 < form1504 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form717 x)
    (h4 : form78 x < 0)
    (h5 : form1425 x ≤ 0)
    : False := by
  unfold form1504 form731 form729 form717 form78 form1425 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 119 would falsify these necessary sign disjuncts. -/
theorem conflict119 (x : Fin 35 → ℝ)
    (h0 : 0 < form1364 x)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form522 x)
    (h3 : form470 x < 0)
    (h4 : 0 < form429 x)
    (h5 : form1348 x ≤ 0)
    : False := by
  unfold form1364 form1013 form522 form470 form429 form1348 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 2 * h3 + 2 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 120 would falsify these necessary sign disjuncts. -/
theorem conflict120 (x : Fin 35 → ℝ)
    (h0 : form1356 x < 0)
    (h1 : 0 < form729 x)
    (h2 : 0 < form717 x)
    (h3 : 0 < form522 x)
    (h4 : 0 ≤ form955 x)
    (h5 : 0 ≤ form1065 x)
    : False := by
  unfold form1356 form729 form717 form522 form955 form1065 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 121 would falsify these necessary sign disjuncts. -/
theorem conflict121 (x : Fin 35 → ℝ)
    (h0 : 0 < form1331 x)
    (h1 : 0 < form766 x)
    (h2 : 0 < form757 x)
    (h3 : form756 x < 0)
    (h4 : form740 x < 0)
    (h5 : form736 x < 0)
    : False := by
  unfold form1331 form766 form757 form756 form740 form736 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 122 would falsify these necessary sign disjuncts. -/
theorem conflict122 (x : Fin 35 → ℝ)
    (h0 : form1197 x < 0)
    (h1 : 0 < form624 x)
    (h2 : 0 < form620 x)
    (h3 : 0 < form615 x)
    (h4 : 0 < form429 x)
    (h5 : form180 x < 0)
    : False := by
  unfold form1197 form624 form620 form615 form429 form180 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 123 would falsify these necessary sign disjuncts. -/
theorem conflict123 (x : Fin 35 → ℝ)
    (h0 : form1131 x < 0)
    (h1 : 0 < form766 x)
    (h2 : form765 x < 0)
    (h3 : 0 < form757 x)
    (h4 : form740 x < 0)
    (h5 : form738 x < 0)
    : False := by
  unfold form1131 form766 form765 form757 form740 form738 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 2 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 124 would falsify these necessary sign disjuncts. -/
theorem conflict124 (x : Fin 35 → ℝ)
    (h0 : form1099 x < 0)
    (h1 : 0 < form766 x)
    (h2 : form765 x < 0)
    (h3 : 0 < form757 x)
    (h4 : form740 x < 0)
    (h5 : form738 x < 0)
    : False := by
  unfold form1099 form766 form765 form757 form740 form738 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 125 would falsify these necessary sign disjuncts. -/
theorem conflict125 (x : Fin 35 → ℝ)
    (h0 : form1066 x < 0)
    (h1 : 0 < form179 x)
    (h2 : 0 < form175 x)
    (h3 : form80 x < 0)
    (h4 : form78 x < 0)
    (h5 : 0 ≤ form1052 x)
    : False := by
  unfold form1066 form179 form175 form80 form78 form1052 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 126 would falsify these necessary sign disjuncts. -/
theorem conflict126 (x : Fin 35 → ℝ)
    (h0 : form1046 x < 0)
    (h1 : 0 < form510 x)
    (h2 : 0 < form429 x)
    (h3 : 0 ≤ form1044 x)
    (h4 : form1527 x ≤ 0)
    (h5 : 0 ≤ form1727 x)
    : False := by
  unfold form1046 form510 form429 form1044 form1527 form1727 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 127 would falsify these necessary sign disjuncts. -/
theorem conflict127 (x : Fin 35 → ℝ)
    (h0 : 0 < form1029 x)
    (h1 : 0 < form510 x)
    (h2 : form116 x < 0)
    (h3 : form1028 x ≤ 0)
    (h4 : form1340 x ≤ 0)
    (h5 : 0 ≤ form1356 x)
    : False := by
  unfold form1029 form510 form116 form1028 form1340 form1356 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 128 would falsify these necessary sign disjuncts. -/
theorem conflict128 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : 0 < form522 x)
    (h2 : form470 x < 0)
    (h3 : 0 < form429 x)
    (h4 : form1028 x ≤ 0)
    (h5 : 0 ≤ form1068 x)
    : False := by
  unfold form1013 form522 form470 form429 form1028 form1068 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 2 * h2 + 2 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 129 would falsify these necessary sign disjuncts. -/
theorem conflict129 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : 0 < form522 x)
    (h2 : form470 x < 0)
    (h3 : 0 < form429 x)
    (h4 : form1036 x ≤ 0)
    (h5 : 0 ≤ form1076 x)
    : False := by
  unfold form1013 form522 form470 form429 form1036 form1076 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 2 * h2 + 2 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 130 would falsify these necessary sign disjuncts. -/
theorem conflict130 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : 0 < form522 x)
    (h2 : form470 x < 0)
    (h3 : 0 < form429 x)
    (h4 : 0 ≤ form1156 x)
    (h5 : form1196 x ≤ 0)
    : False := by
  unfold form1013 form522 form470 form429 form1156 form1196 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 131 would falsify these necessary sign disjuncts. -/
theorem conflict131 (x : Fin 35 → ℝ)
    (h0 : 0 < form1005 x)
    (h1 : form982 x < 0)
    (h2 : form879 x < 0)
    (h3 : form116 x < 0)
    (h4 : form1340 x ≤ 0)
    (h5 : 0 ≤ form1551 x)
    : False := by
  unfold form1005 form982 form879 form116 form1340 form1551 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 132 would falsify these necessary sign disjuncts. -/
theorem conflict132 (x : Fin 35 → ℝ)
    (h0 : 0 < form1005 x)
    (h1 : form879 x < 0)
    (h2 : form116 x < 0)
    (h3 : form982 x ≤ 0)
    (h4 : form1340 x ≤ 0)
    (h5 : 0 ≤ form1551 x)
    : False := by
  unfold form1005 form879 form116 form982 form1340 form1551 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 133 would falsify these necessary sign disjuncts. -/
theorem conflict133 (x : Fin 35 → ℝ)
    (h0 : form983 x < 0)
    (h1 : 0 < form880 x)
    (h2 : 0 < form757 x)
    (h3 : form756 x < 0)
    (h4 : form740 x < 0)
    (h5 : form736 x < 0)
    : False := by
  unfold form983 form880 form757 form756 form740 form736 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 134 would falsify these necessary sign disjuncts. -/
theorem conflict134 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form717 x)
    (h3 : form196 x < 0)
    (h4 : form1401 x ≤ 0)
    (h5 : 0 ≤ form1480 x)
    : False := by
  unfold form731 form729 form717 form196 form1401 form1480 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 135 would falsify these necessary sign disjuncts. -/
theorem conflict135 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form629 x)
    (h2 : 0 ≤ form1340 x)
    (h3 : 0 ≤ form1527 x)
    (h4 : form1604 x ≤ 0)
    (h5 : form1704 x ≤ 0)
    : False := by
  unfold form719 form629 form1340 form1527 form1604 form1704 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 136 would falsify these necessary sign disjuncts. -/
theorem conflict136 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : form180 x < 0)
    (h2 : form79 x < 0)
    (h3 : 0 < form62 x)
    (h4 : form1372 x ≤ 0)
    (h5 : 0 ≤ form1452 x)
    : False := by
  unfold form719 form180 form79 form62 form1372 form1452 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 137 would falsify these necessary sign disjuncts. -/
theorem conflict137 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form179 x)
    (h2 : 0 < form175 x)
    (h3 : form116 x < 0)
    (h4 : form1058 x ≤ 0)
    (h5 : 0 ≤ form1124 x)
    : False := by
  unfold form719 form179 form175 form116 form1058 form1124 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 138 would falsify these necessary sign disjuncts. -/
theorem conflict138 (x : Fin 35 → ℝ)
    (h0 : 0 < form522 x)
    (h1 : 0 < form519 x)
    (h2 : form470 x < 0)
    (h3 : 0 < form465 x)
    (h4 : 0 ≤ form1527 x)
    (h5 : form1551 x ≤ 0)
    : False := by
  unfold form522 form519 form470 form465 form1527 form1551 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 139 would falsify these necessary sign disjuncts. -/
theorem conflict139 (x : Fin 35 → ℝ)
    (h0 : 0 < form522 x)
    (h1 : form470 x < 0)
    (h2 : 0 < form465 x)
    (h3 : 0 < form429 x)
    (h4 : form1504 x ≤ 0)
    (h5 : 0 ≤ form1704 x)
    : False := by
  unfold form522 form470 form465 form429 form1504 form1704 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 140 would falsify these necessary sign disjuncts. -/
theorem conflict140 (x : Fin 35 → ℝ)
    (h0 : 0 < form522 x)
    (h1 : form180 x < 0)
    (h2 : 0 < form179 x)
    (h3 : 0 < form133 x)
    (h4 : 0 < form62 x)
    (h5 : form1708 x ≤ 0)
    : False := by
  unfold form522 form180 form179 form133 form62 form1708 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 141 would falsify these necessary sign disjuncts. -/
theorem conflict141 (x : Fin 35 → ℝ)
    (h0 : 0 < form522 x)
    (h1 : form180 x < 0)
    (h2 : 0 < form179 x)
    (h3 : form1044 x ≤ 0)
    (h4 : 0 ≤ form1108 x)
    (h5 : form1196 x ≤ 0)
    : False := by
  unfold form522 form180 form179 form1044 form1108 form1196 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 142 would falsify these necessary sign disjuncts. -/
theorem conflict142 (x : Fin 35 → ℝ)
    (h0 : form470 x < 0)
    (h1 : 0 < form429 x)
    (h2 : 0 < form41 x)
    (h3 : 0 ≤ form1196 x)
    (h4 : form1348 x ≤ 0)
    (h5 : 0 ≤ form1596 x)
    : False := by
  unfold form470 form429 form41 form1196 form1348 form1596 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 143 would falsify these necessary sign disjuncts. -/
theorem conflict143 (x : Fin 35 → ℝ)
    (h0 : form1734 x < 0)
    (h1 : 0 < form1604 x)
    (h2 : 0 < form629 x)
    (h3 : form180 x < 0)
    (h4 : form80 x < 0)
    (h5 : 0 < form62 x)
    (h6 : form1588 x ≤ 0)
    : False := by
  unfold form1734 form1604 form629 form180 form80 form62 form1588 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 144 would falsify these necessary sign disjuncts. -/
theorem conflict144 (x : Fin 35 → ℝ)
    (h0 : 0 < form1555 x)
    (h1 : 0 < form766 x)
    (h2 : form765 x < 0)
    (h3 : 0 < form757 x)
    (h4 : form756 x < 0)
    (h5 : form738 x < 0)
    (h6 : form736 x < 0)
    : False := by
  unfold form1555 form766 form765 form757 form756 form738 form736 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 145 would falsify these necessary sign disjuncts. -/
theorem conflict145 (x : Fin 35 → ℝ)
    (h0 : form1534 x < 0)
    (h1 : 0 < form522 x)
    (h2 : 0 < form465 x)
    (h3 : form180 x < 0)
    (h4 : 0 < form179 x)
    (h5 : 0 < form133 x)
    (h6 : 0 < form62 x)
    : False := by
  unfold form1534 form522 form465 form180 form179 form133 form62 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 146 would falsify these necessary sign disjuncts. -/
theorem conflict146 (x : Fin 35 → ℝ)
    (h0 : 0 < form1531 x)
    (h1 : 0 < form766 x)
    (h2 : form765 x < 0)
    (h3 : 0 < form757 x)
    (h4 : form756 x < 0)
    (h5 : form738 x < 0)
    (h6 : form736 x < 0)
    : False := by
  unfold form1531 form766 form765 form757 form756 form738 form736 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 147 would falsify these necessary sign disjuncts. -/
theorem conflict147 (x : Fin 35 → ℝ)
    (h0 : 0 < form1108 x)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form522 x)
    (h3 : form470 x < 0)
    (h4 : 0 < form429 x)
    (h5 : form1044 x ≤ 0)
    (h6 : form1196 x ≤ 0)
    : False := by
  unfold form1108 form1013 form522 form470 form429 form1044 form1196 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 148 would falsify these necessary sign disjuncts. -/
theorem conflict148 (x : Fin 35 → ℝ)
    (h0 : 0 < form1108 x)
    (h1 : form470 x < 0)
    (h2 : form116 x < 0)
    (h3 : form1028 x ≤ 0)
    (h4 : form1172 x ≤ 0)
    (h5 : form1340 x ≤ 0)
    (h6 : 0 ≤ form1604 x)
    : False := by
  unfold form1108 form470 form116 form1028 form1172 form1340 form1604 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 149 would falsify these necessary sign disjuncts. -/
theorem conflict149 (x : Fin 35 → ℝ)
    (h0 : 0 < form1066 x)
    (h1 : form1024 x < 0)
    (h2 : 0 < form719 x)
    (h3 : 0 < form629 x)
    (h4 : form1065 x ≤ 0)
    (h5 : 0 ≤ form1096 x)
    (h6 : form1128 x ≤ 0)
    : False := by
  unfold form1066 form1024 form719 form629 form1065 form1096 form1128 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 150 would falsify these necessary sign disjuncts. -/
theorem conflict150 (x : Fin 35 → ℝ)
    (h0 : 0 < form1056 x)
    (h1 : form404 x < 0)
    (h2 : 0 < form246 x)
    (h3 : 0 < form179 x)
    (h4 : form98 x < 0)
    (h5 : form1378 x ≤ 0)
    (h6 : 0 ≤ form1551 x)
    : False := by
  unfold form1056 form404 form246 form179 form98 form1378 form1551 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 151 would falsify these necessary sign disjuncts. -/
theorem conflict151 (x : Fin 35 → ℝ)
    (h0 : form1037 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : form470 x < 0)
    (h3 : 0 < form429 x)
    (h4 : 0 < form81 x)
    (h5 : 0 < form18 x)
    (h6 : 0 ≤ form1068 x)
    : False := by
  unfold form1037 form1013 form470 form429 form81 form18 form1068 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 152 would falsify these necessary sign disjuncts. -/
theorem conflict152 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : 0 < form522 x)
    (h2 : form470 x < 0)
    (h3 : 0 < form429 x)
    (h4 : form1044 x ≤ 0)
    (h5 : 0 ≤ form1108 x)
    (h6 : form1196 x ≤ 0)
    : False := by
  unfold form1013 form522 form470 form429 form1044 form1108 form1196 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 153 would falsify these necessary sign disjuncts. -/
theorem conflict153 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form717 x)
    (h3 : 0 < form133 x)
    (h4 : form78 x < 0)
    (h5 : 0 < form62 x)
    (h6 : form1716 x ≤ 0)
    : False := by
  unfold form731 form729 form717 form133 form78 form62 form1716 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 154 would falsify these necessary sign disjuncts. -/
theorem conflict154 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form522 x)
    (h2 : 0 < form519 x)
    (h3 : form470 x < 0)
    (h4 : 0 < form465 x)
    (h5 : form116 x < 0)
    (h6 : form1050 x ≤ 0)
    : False := by
  unfold form719 form522 form519 form470 form465 form116 form1050 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 155 would falsify these necessary sign disjuncts. -/
theorem conflict155 (x : Fin 35 → ℝ)
    (h0 : 0 < form629 x)
    (h1 : 0 < form624 x)
    (h2 : 0 < form519 x)
    (h3 : 0 < form429 x)
    (h4 : form116 x < 0)
    (h5 : 0 ≤ form1356 x)
    (h6 : form1588 x ≤ 0)
    : False := by
  unfold form629 form624 form519 form429 form116 form1356 form1588 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 156 would falsify these necessary sign disjuncts. -/
theorem conflict156 (x : Fin 35 → ℝ)
    (h0 : 0 < form624 x)
    (h1 : 0 < form620 x)
    (h2 : 0 < form615 x)
    (h3 : 0 < form510 x)
    (h4 : 0 < form429 x)
    (h5 : form1108 x ≤ 0)
    (h6 : 0 ≤ form1116 x)
    : False := by
  unfold form624 form620 form615 form510 form429 form1108 form1116 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 157 would falsify these necessary sign disjuncts. -/
theorem conflict157 (x : Fin 35 → ℝ)
    (h0 : 0 < form624 x)
    (h1 : 0 < form620 x)
    (h2 : 0 < form615 x)
    (h3 : 0 < form510 x)
    (h4 : 0 < form429 x)
    (h5 : form1164 x ≤ 0)
    (h6 : 0 ≤ form1172 x)
    : False := by
  unfold form624 form620 form615 form510 form429 form1164 form1172 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 158 would falsify these necessary sign disjuncts. -/
theorem conflict158 (x : Fin 35 → ℝ)
    (h0 : 0 < form522 x)
    (h1 : 0 < form519 x)
    (h2 : 0 < form515 x)
    (h3 : form470 x < 0)
    (h4 : 0 < form465 x)
    (h5 : form180 x < 0)
    (h6 : form1244 x ≤ 0)
    : False := by
  unfold form522 form519 form515 form470 form465 form180 form1244 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 159 would falsify these necessary sign disjuncts. -/
theorem conflict159 (x : Fin 35 → ℝ)
    (h0 : 0 < form522 x)
    (h1 : 0 < form519 x)
    (h2 : 0 < form515 x)
    (h3 : form470 x < 0)
    (h4 : 0 < form465 x)
    (h5 : 0 < form62 x)
    (h6 : form1236 x ≤ 0)
    : False := by
  unfold form522 form519 form515 form470 form465 form62 form1236 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 160 would falsify these necessary sign disjuncts. -/
theorem conflict160 (x : Fin 35 → ℝ)
    (h0 : 0 < form522 x)
    (h1 : form470 x < 0)
    (h2 : 0 < form429 x)
    (h3 : form180 x < 0)
    (h4 : 0 < form179 x)
    (h5 : form1028 x ≤ 0)
    (h6 : 0 ≤ form1068 x)
    : False := by
  unfold form522 form470 form429 form180 form179 form1028 form1068 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 161 would falsify these necessary sign disjuncts. -/
theorem conflict161 (x : Fin 35 → ℝ)
    (h0 : 0 < form522 x)
    (h1 : 0 < form465 x)
    (h2 : form180 x < 0)
    (h3 : 0 < form179 x)
    (h4 : 0 < form133 x)
    (h5 : 0 < form62 x)
    (h6 : form1534 x ≤ 0)
    : False := by
  unfold form522 form465 form180 form179 form133 form62 form1534 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 162 would falsify these necessary sign disjuncts. -/
theorem conflict162 (x : Fin 35 → ℝ)
    (h0 : 0 < form522 x)
    (h1 : form180 x < 0)
    (h2 : 0 < form179 x)
    (h3 : 0 < form133 x)
    (h4 : 0 < form62 x)
    (h5 : 0 ≤ form1330 x)
    (h6 : form1668 x ≤ 0)
    : False := by
  unfold form522 form180 form179 form133 form62 form1330 form1668 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 163 would falsify these necessary sign disjuncts. -/
theorem conflict163 (x : Fin 35 → ℝ)
    (h0 : form470 x < 0)
    (h1 : form116 x < 0)
    (h2 : form1028 x ≤ 0)
    (h3 : 0 ≤ form1108 x)
    (h4 : form1172 x ≤ 0)
    (h5 : form1340 x ≤ 0)
    (h6 : 0 ≤ form1604 x)
    : False := by
  unfold form470 form116 form1028 form1108 form1172 form1340 form1604 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 164 would falsify these necessary sign disjuncts. -/
theorem conflict164 (x : Fin 35 → ℝ)
    (h0 : form404 x < 0)
    (h1 : form180 x < 0)
    (h2 : form116 x < 0)
    (h3 : 0 < form62 x)
    (h4 : form1340 x ≤ 0)
    (h5 : 0 ≤ form1436 x)
    (h6 : 0 ≤ form1551 x)
    : False := by
  unfold form404 form180 form116 form62 form1340 form1436 form1551 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 165 would falsify these necessary sign disjuncts. -/
theorem conflict165 (x : Fin 35 → ℝ)
    (h0 : form1733 x < 0)
    (h1 : 0 < form522 x)
    (h2 : form470 x < 0)
    (h3 : 0 < form465 x)
    (h4 : form404 x < 0)
    (h5 : form180 x < 0)
    (h6 : 0 < form62 x)
    (h7 : 0 ≤ form1527 x)
    : False := by
  unfold form1733 form522 form470 form465 form404 form180 form62 form1527 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 166 would falsify these necessary sign disjuncts. -/
theorem conflict166 (x : Fin 35 → ℝ)
    (h0 : 0 < form1704 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form429 x)
    (h6 : form78 x < 0)
    (h7 : form1401 x ≤ 0)
    : False := by
  unfold form1704 form731 form729 form717 form522 form429 form78 form1401 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 167 would falsify these necessary sign disjuncts. -/
theorem conflict167 (x : Fin 35 → ℝ)
    (h0 : form1701 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form519 x)
    (h3 : 0 < form246 x)
    (h4 : form180 x < 0)
    (h5 : form116 x < 0)
    (h6 : form80 x < 0)
    (h7 : 0 < form62 x)
    : False := by
  unfold form1701 form719 form519 form246 form180 form116 form80 form62 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 168 would falsify these necessary sign disjuncts. -/
theorem conflict168 (x : Fin 35 → ℝ)
    (h0 : 0 < form1612 x)
    (h1 : 0 < form629 x)
    (h2 : 0 < form624 x)
    (h3 : 0 < form620 x)
    (h4 : 0 < form615 x)
    (h5 : 0 < form510 x)
    (h6 : 0 < form429 x)
    (h7 : form1364 x ≤ 0)
    : False := by
  unfold form1612 form629 form624 form620 form615 form510 form429 form1364 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 169 would falsify these necessary sign disjuncts. -/
theorem conflict169 (x : Fin 35 → ℝ)
    (h0 : form1557 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form246 x)
    (h3 : form180 x < 0)
    (h4 : 0 < form179 x)
    (h5 : 0 < form175 x)
    (h6 : form80 x < 0)
    (h7 : 0 < form62 x)
    : False := by
  unfold form1557 form719 form246 form180 form179 form175 form80 form62 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 170 would falsify these necessary sign disjuncts. -/
theorem conflict170 (x : Fin 35 → ℝ)
    (h0 : form1247 x < 0)
    (h1 : 0 < form522 x)
    (h2 : 0 < form519 x)
    (h3 : form470 x < 0)
    (h4 : 0 < form465 x)
    (h5 : form180 x < 0)
    (h6 : form80 x < 0)
    (h7 : 0 < form62 x)
    : False := by
  unfold form1247 form522 form519 form470 form465 form180 form80 form62 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 171 would falsify these necessary sign disjuncts. -/
theorem conflict171 (x : Fin 35 → ℝ)
    (h0 : form1151 x < 0)
    (h1 : 0 < form522 x)
    (h2 : 0 < form519 x)
    (h3 : form470 x < 0)
    (h4 : 0 < form465 x)
    (h5 : form180 x < 0)
    (h6 : form78 x < 0)
    (h7 : 0 < form62 x)
    : False := by
  unfold form1151 form522 form519 form470 form465 form180 form78 form62 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 172 would falsify these necessary sign disjuncts. -/
theorem conflict172 (x : Fin 35 → ℝ)
    (h0 : form1049 x < 0)
    (h1 : 0 < form522 x)
    (h2 : 0 < form519 x)
    (h3 : form470 x < 0)
    (h4 : 0 < form465 x)
    (h5 : form180 x < 0)
    (h6 : form116 x < 0)
    (h7 : 0 < form62 x)
    : False := by
  unfold form1049 form522 form519 form470 form465 form180 form116 form62 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 173 would falsify these necessary sign disjuncts. -/
theorem conflict173 (x : Fin 35 → ℝ)
    (h0 : form1037 x < 0)
    (h1 : 0 < form1028 x)
    (h2 : 0 < form522 x)
    (h3 : form470 x < 0)
    (h4 : 0 < form465 x)
    (h5 : form180 x < 0)
    (h6 : 0 < form62 x)
    (h7 : 0 < form0 x)
    : False := by
  unfold form1037 form1028 form522 form470 form465 form180 form62 form0 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 174 would falsify these necessary sign disjuncts. -/
theorem conflict174 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : 0 < form629 x)
    (h2 : 0 < form522 x)
    (h3 : form470 x < 0)
    (h4 : 0 < form429 x)
    (h5 : 0 < form62 x)
    (h6 : form1028 x ≤ 0)
    (h7 : 0 ≤ form1100 x)
    : False := by
  unfold form1013 form629 form522 form470 form429 form62 form1028 form1100 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 175 would falsify these necessary sign disjuncts. -/
theorem conflict175 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : 0 < form629 x)
    (h2 : 0 < form522 x)
    (h3 : form470 x < 0)
    (h4 : 0 < form429 x)
    (h5 : 0 < form62 x)
    (h6 : form1036 x ≤ 0)
    (h7 : 0 ≤ form1108 x)
    : False := by
  unfold form1013 form629 form522 form470 form429 form62 form1036 form1108 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 176 would falsify these necessary sign disjuncts. -/
theorem conflict176 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : 0 < form522 x)
    (h2 : 0 < form519 x)
    (h3 : form470 x < 0)
    (h4 : 0 < form429 x)
    (h5 : 0 < form175 x)
    (h6 : 0 ≤ form1100 x)
    (h7 : form1196 x ≤ 0)
    : False := by
  unfold form1013 form522 form519 form470 form429 form175 form1100 form1196 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 177 would falsify these necessary sign disjuncts. -/
theorem conflict177 (x : Fin 35 → ℝ)
    (h0 : form883 x < 0)
    (h1 : form470 x < 0)
    (h2 : 0 < form429 x)
    (h3 : form180 x < 0)
    (h4 : 0 < form61 x)
    (h5 : form1340 x ≤ 0)
    (h6 : 0 ≤ form1551 x)
    (h7 : form1733 x ≤ 0)
    : False := by
  unfold form883 form470 form429 form180 form61 form1340 form1551 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 178 would falsify these necessary sign disjuncts. -/
theorem conflict178 (x : Fin 35 → ℝ)
    (h0 : form867 x < 0)
    (h1 : 0 < form629 x)
    (h2 : form116 x < 0)
    (h3 : form1028 x ≤ 0)
    (h4 : 0 ≤ form1108 x)
    (h5 : form1172 x ≤ 0)
    (h6 : form1340 x ≤ 0)
    (h7 : 0 ≤ form1604 x)
    : False := by
  unfold form867 form629 form116 form1028 form1108 form1172 form1340 form1604 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 179 would falsify these necessary sign disjuncts. -/
theorem conflict179 (x : Fin 35 → ℝ)
    (h0 : form867 x < 0)
    (h1 : form116 x < 0)
    (h2 : 0 < form6 x)
    (h3 : form1028 x ≤ 0)
    (h4 : 0 ≤ form1108 x)
    (h5 : form1164 x ≤ 0)
    (h6 : form1340 x ≤ 0)
    (h7 : 0 ≤ form1604 x)
    : False := by
  unfold form867 form116 form6 form1028 form1108 form1164 form1340 form1604 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 180 would falsify these necessary sign disjuncts. -/
theorem conflict180 (x : Fin 35 → ℝ)
    (h0 : form867 x < 0)
    (h1 : form116 x < 0)
    (h2 : form1028 x ≤ 0)
    (h3 : 0 ≤ form1076 x)
    (h4 : form1164 x ≤ 0)
    (h5 : 0 ≤ form1196 x)
    (h6 : form1340 x ≤ 0)
    (h7 : 0 ≤ form1604 x)
    : False := by
  unfold form867 form116 form1028 form1076 form1164 form1196 form1340 form1604 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 181 would falsify these necessary sign disjuncts. -/
theorem conflict181 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form717 x)
    (h3 : 0 < form522 x)
    (h4 : form470 x < 0)
    (h5 : 0 < form465 x)
    (h6 : form78 x < 0)
    (h7 : form1154 x ≤ 0)
    : False := by
  unfold form731 form729 form717 form522 form470 form465 form78 form1154 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 182 would falsify these necessary sign disjuncts. -/
theorem conflict182 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form717 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form429 x)
    (h5 : form78 x < 0)
    (h6 : form1401 x ≤ 0)
    (h7 : 0 ≤ form1704 x)
    : False := by
  unfold form731 form729 form717 form522 form429 form78 form1401 form1704 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 183 would falsify these necessary sign disjuncts. -/
theorem conflict183 (x : Fin 35 → ℝ)
    (h0 : 0 < form729 x)
    (h1 : 0 < form717 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form519 x)
    (h4 : form116 x < 0)
    (h5 : 0 ≤ form955 x)
    (h6 : 0 ≤ form1065 x)
    (h7 : form1340 x ≤ 0)
    : False := by
  unfold form729 form717 form522 form519 form116 form955 form1065 form1340 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 184 would falsify these necessary sign disjuncts. -/
theorem conflict184 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form522 x)
    (h2 : form470 x < 0)
    (h3 : 0 < form465 x)
    (h4 : form180 x < 0)
    (h5 : form80 x < 0)
    (h6 : 0 < form62 x)
    (h7 : form1248 x ≤ 0)
    : False := by
  unfold form719 form522 form470 form465 form180 form80 form62 form1248 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 185 would falsify these necessary sign disjuncts. -/
theorem conflict185 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form519 x)
    (h2 : form180 x < 0)
    (h3 : form116 x < 0)
    (h4 : form80 x < 0)
    (h5 : 0 < form62 x)
    (h6 : form1340 x ≤ 0)
    (h7 : 0 ≤ form1452 x)
    : False := by
  unfold form719 form519 form180 form116 form80 form62 form1340 form1452 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 186 would falsify these necessary sign disjuncts. -/
theorem conflict186 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : form404 x < 0)
    (h2 : 0 < form179 x)
    (h3 : 0 < form175 x)
    (h4 : form116 x < 0)
    (h5 : form1058 x ≤ 0)
    (h6 : 0 ≤ form1092 x)
    (h7 : 0 ≤ form1551 x)
    : False := by
  unfold form719 form404 form179 form175 form116 form1058 form1092 form1551 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 187 would falsify these necessary sign disjuncts. -/
theorem conflict187 (x : Fin 35 → ℝ)
    (h0 : 0 < form629 x)
    (h1 : 0 < form624 x)
    (h2 : 0 < form620 x)
    (h3 : 0 < form615 x)
    (h4 : 0 < form510 x)
    (h5 : 0 < form429 x)
    (h6 : 0 < form62 x)
    (h7 : form1188 x ≤ 0)
    : False := by
  unfold form629 form624 form620 form615 form510 form429 form62 form1188 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 188 would falsify these necessary sign disjuncts. -/
theorem conflict188 (x : Fin 35 → ℝ)
    (h0 : 0 < form624 x)
    (h1 : 0 < form620 x)
    (h2 : 0 < form615 x)
    (h3 : 0 < form510 x)
    (h4 : 0 < form465 x)
    (h5 : 0 < form429 x)
    (h6 : 0 < form133 x)
    (h7 : form1268 x ≤ 0)
    : False := by
  unfold form624 form620 form615 form510 form465 form429 form133 form1268 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 189 would falsify these necessary sign disjuncts. -/
theorem conflict189 (x : Fin 35 → ℝ)
    (h0 : 0 < form624 x)
    (h1 : 0 < form620 x)
    (h2 : 0 < form615 x)
    (h3 : 0 < form510 x)
    (h4 : 0 < form429 x)
    (h5 : 0 < form133 x)
    (h6 : 0 ≤ form1330 x)
    (h7 : form1370 x ≤ 0)
    : False := by
  unfold form624 form620 form615 form510 form429 form133 form1330 form1370 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 190 would falsify these necessary sign disjuncts. -/
theorem conflict190 (x : Fin 35 → ℝ)
    (h0 : 0 < form624 x)
    (h1 : 0 < form620 x)
    (h2 : 0 < form615 x)
    (h3 : 0 < form510 x)
    (h4 : 0 < form429 x)
    (h5 : 0 < form41 x)
    (h6 : form1076 x ≤ 0)
    (h7 : 0 ≤ form1116 x)
    : False := by
  unfold form624 form620 form615 form510 form429 form41 form1076 form1116 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 191 would falsify these necessary sign disjuncts. -/
theorem conflict191 (x : Fin 35 → ℝ)
    (h0 : 0 < form624 x)
    (h1 : 0 < form620 x)
    (h2 : 0 < form615 x)
    (h3 : 0 < form510 x)
    (h4 : 0 < form429 x)
    (h5 : form1148 x ≤ 0)
    (h6 : 0 ≤ form1172 x)
    (h7 : form1196 x ≤ 0)
    : False := by
  unfold form624 form620 form615 form510 form429 form1148 form1172 form1196 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 192 would falsify these necessary sign disjuncts. -/
theorem conflict192 (x : Fin 35 → ℝ)
    (h0 : 0 < form620 x)
    (h1 : 0 < form615 x)
    (h2 : 0 < form510 x)
    (h3 : form180 x < 0)
    (h4 : form80 x < 0)
    (h5 : form1196 x ≤ 0)
    (h6 : form1340 x ≤ 0)
    (h7 : 0 ≤ form1660 x)
    : False := by
  unfold form620 form615 form510 form180 form80 form1196 form1340 form1660 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 193 would falsify these necessary sign disjuncts. -/
theorem conflict193 (x : Fin 35 → ℝ)
    (h0 : 0 < form522 x)
    (h1 : 0 < form519 x)
    (h2 : form470 x < 0)
    (h3 : 0 < form465 x)
    (h4 : form180 x < 0)
    (h5 : form116 x < 0)
    (h6 : 0 < form62 x)
    (h7 : form1049 x ≤ 0)
    : False := by
  unfold form522 form519 form470 form465 form180 form116 form62 form1049 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 194 would falsify these necessary sign disjuncts. -/
theorem conflict194 (x : Fin 35 → ℝ)
    (h0 : 0 < form522 x)
    (h1 : 0 < form519 x)
    (h2 : form470 x < 0)
    (h3 : 0 < form465 x)
    (h4 : form180 x < 0)
    (h5 : form78 x < 0)
    (h6 : 0 < form62 x)
    (h7 : form1151 x ≤ 0)
    : False := by
  unfold form522 form519 form470 form465 form180 form78 form62 form1151 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 195 would falsify these necessary sign disjuncts. -/
theorem conflict195 (x : Fin 35 → ℝ)
    (h0 : 0 < form522 x)
    (h1 : 0 < form519 x)
    (h2 : form180 x < 0)
    (h3 : 0 < form179 x)
    (h4 : 0 < form175 x)
    (h5 : 0 < form133 x)
    (h6 : 0 < form62 x)
    (h7 : form1684 x ≤ 0)
    : False := by
  unfold form522 form519 form180 form179 form175 form133 form62 form1684 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 196 would falsify these necessary sign disjuncts. -/
theorem conflict196 (x : Fin 35 → ℝ)
    (h0 : form470 x < 0)
    (h1 : form116 x < 0)
    (h2 : 0 < form62 x)
    (h3 : form1028 x ≤ 0)
    (h4 : 0 ≤ form1108 x)
    (h5 : form1148 x ≤ 0)
    (h6 : form1340 x ≤ 0)
    (h7 : 0 ≤ form1604 x)
    : False := by
  unfold form470 form116 form62 form1028 form1108 form1148 form1340 form1604 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 197 would falsify these necessary sign disjuncts. -/
theorem conflict197 (x : Fin 35 → ℝ)
    (h0 : form116 x < 0)
    (h1 : form867 x ≤ 0)
    (h2 : form1028 x ≤ 0)
    (h3 : 0 ≤ form1076 x)
    (h4 : form1164 x ≤ 0)
    (h5 : 0 ≤ form1196 x)
    (h6 : form1340 x ≤ 0)
    (h7 : 0 ≤ form1604 x)
    : False := by
  unfold form116 form867 form1028 form1076 form1164 form1196 form1340 form1604 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 198 would falsify these necessary sign disjuncts. -/
theorem conflict198 (x : Fin 35 → ℝ)
    (h0 : 0 < form1733 x)
    (h1 : form1076 x < 0)
    (h2 : 0 < form629 x)
    (h3 : 0 < form620 x)
    (h4 : 0 < form615 x)
    (h5 : 0 < form510 x)
    (h6 : 0 < form429 x)
    (h7 : 0 ≤ form1084 x)
    (h8 : form1734 x ≤ 0)
    : False := by
  unfold form1733 form1076 form629 form620 form615 form510 form429 form1084 form1734 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 199 would falsify these necessary sign disjuncts. -/
theorem conflict199 (x : Fin 35 → ℝ)
    (h0 : form1573 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form519 x)
    (h4 : 0 < form246 x)
    (h5 : form116 x < 0)
    (h6 : form80 x < 0)
    (h7 : form78 x < 0)
    (h8 : 0 < form62 x)
    : False := by
  unfold form1573 form719 form522 form519 form246 form116 form80 form78 form62 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

#print axioms conflict199
end E827Upper.Hard34327166976
