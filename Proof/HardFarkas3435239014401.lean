module

public import Proof.HardForms34352390144
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace E827Upper.Hard34352390144
set_option maxHeartbeats 0
set_option maxRecDepth 20000

/-- Falsifying clause 100 would falsify these necessary sign disjuncts. -/
theorem conflict100 (x : Fin 35 → ℝ)
    (h0 : 0 < form893 x)
    (h1 : form739 x < 0)
    (h2 : form908 x ≤ 0)
    : False := by
  unfold form893 form739 form908 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 101 would falsify these necessary sign disjuncts. -/
theorem conflict101 (x : Fin 35 → ℝ)
    (h0 : 0 < form463 x)
    (h1 : 0 ≤ form1154 x)
    (h2 : form1178 x ≤ 0)
    : False := by
  unfold form463 form1154 form1178 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 102 would falsify these necessary sign disjuncts. -/
theorem conflict102 (x : Fin 35 → ℝ)
    (h0 : 0 < form463 x)
    (h1 : 0 ≤ form1418 x)
    (h2 : form1442 x ≤ 0)
    : False := by
  unfold form463 form1418 form1442 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 103 would falsify these necessary sign disjuncts. -/
theorem conflict103 (x : Fin 35 → ℝ)
    (h0 : 0 < form463 x)
    (h1 : 0 ≤ form1497 x)
    (h2 : form1521 x ≤ 0)
    : False := by
  unfold form463 form1497 form1521 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 104 would falsify these necessary sign disjuncts. -/
theorem conflict104 (x : Fin 35 → ℝ)
    (h0 : 0 < form421 x)
    (h1 : 0 ≤ form1560 x)
    (h2 : form1584 x ≤ 0)
    : False := by
  unfold form421 form1560 form1584 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 105 would falsify these necessary sign disjuncts. -/
theorem conflict105 (x : Fin 35 → ℝ)
    (h0 : form402 x < 0)
    (h1 : 0 ≤ form1384 x)
    (h2 : 0 ≤ form1560 x)
    : False := by
  unfold form402 form1384 form1560 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 106 would falsify these necessary sign disjuncts. -/
theorem conflict106 (x : Fin 35 → ℝ)
    (h0 : form401 x < 0)
    (h1 : 0 ≤ form1344 x)
    (h2 : 0 ≤ form1384 x)
    : False := by
  unfold form401 form1344 form1384 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 107 would falsify these necessary sign disjuncts. -/
theorem conflict107 (x : Fin 35 → ℝ)
    (h0 : 0 < form375 x)
    (h1 : form1271 x ≤ 0)
    (h2 : 0 ≤ form1295 x)
    : False := by
  unfold form375 form1271 form1295 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 108 would falsify these necessary sign disjuncts. -/
theorem conflict108 (x : Fin 35 → ℝ)
    (h0 : 0 < form357 x)
    (h1 : form1167 x ≤ 0)
    (h2 : 0 ≤ form1191 x)
    : False := by
  unfold form357 form1167 form1191 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 109 would falsify these necessary sign disjuncts. -/
theorem conflict109 (x : Fin 35 → ℝ)
    (h0 : 0 < form319 x)
    (h1 : 0 ≤ form1292 x)
    (h2 : form1510 x ≤ 0)
    : False := by
  unfold form319 form1292 form1510 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 110 would falsify these necessary sign disjuncts. -/
theorem conflict110 (x : Fin 35 → ℝ)
    (h0 : 0 < form175 x)
    (h1 : 0 ≤ form1044 x)
    (h2 : form1292 x ≤ 0)
    : False := by
  unfold form175 form1044 form1292 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 111 would falsify these necessary sign disjuncts. -/
theorem conflict111 (x : Fin 35 → ℝ)
    (h0 : 0 < form175 x)
    (h1 : 0 ≤ form1084 x)
    (h2 : form1380 x ≤ 0)
    : False := by
  unfold form175 form1084 form1380 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 112 would falsify these necessary sign disjuncts. -/
theorem conflict112 (x : Fin 35 → ℝ)
    (h0 : 0 < form174 x)
    (h1 : form1065 x ≤ 0)
    (h2 : 0 ≤ form1092 x)
    : False := by
  unfold form174 form1065 form1092 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 113 would falsify these necessary sign disjuncts. -/
theorem conflict113 (x : Fin 35 → ℝ)
    (h0 : 0 < form129 x)
    (h1 : form1100 x ≤ 0)
    (h2 : form1732 x ≤ 0)
    : False := by
  unfold form129 form1100 form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 114 would falsify these necessary sign disjuncts. -/
theorem conflict114 (x : Fin 35 → ℝ)
    (h0 : 0 < form129 x)
    (h1 : 0 ≤ form1178 x)
    (h2 : form1226 x ≤ 0)
    : False := by
  unfold form129 form1178 form1226 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 115 would falsify these necessary sign disjuncts. -/
theorem conflict115 (x : Fin 35 → ℝ)
    (h0 : 0 < form126 x)
    (h1 : form1108 x ≤ 0)
    (h2 : 0 ≤ form1116 x)
    : False := by
  unfold form126 form1108 form1116 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 116 would falsify these necessary sign disjuncts. -/
theorem conflict116 (x : Fin 35 → ℝ)
    (h0 : form112 x < 0)
    (h1 : 0 ≤ form1740 x)
    (h2 : 0 ≤ form1764 x)
    : False := by
  unfold form112 form1740 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 117 would falsify these necessary sign disjuncts. -/
theorem conflict117 (x : Fin 35 → ℝ)
    (h0 : 0 < form90 x)
    (h1 : form1028 x ≤ 0)
    (h2 : form1636 x ≤ 0)
    : False := by
  unfold form90 form1028 form1636 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 118 would falsify these necessary sign disjuncts. -/
theorem conflict118 (x : Fin 35 → ℝ)
    (h0 : form80 x < 0)
    (h1 : 0 ≤ form1092 x)
    (h2 : form1124 x ≤ 0)
    : False := by
  unfold form80 form1092 form1124 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 119 would falsify these necessary sign disjuncts. -/
theorem conflict119 (x : Fin 35 → ℝ)
    (h0 : form78 x < 0)
    (h1 : 0 ≤ form1052 x)
    (h2 : form1092 x ≤ 0)
    : False := by
  unfold form78 form1052 form1092 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 120 would falsify these necessary sign disjuncts. -/
theorem conflict120 (x : Fin 35 → ℝ)
    (h0 : form62 x < 0)
    (h1 : 0 ≤ form1084 x)
    (h2 : form1116 x ≤ 0)
    : False := by
  unfold form62 form1084 form1116 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 121 would falsify these necessary sign disjuncts. -/
theorem conflict121 (x : Fin 35 → ℝ)
    (h0 : form61 x < 0)
    (h1 : 0 ≤ form1044 x)
    (h2 : form1116 x ≤ 0)
    : False := by
  unfold form61 form1044 form1116 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 122 would falsify these necessary sign disjuncts. -/
theorem conflict122 (x : Fin 35 → ℝ)
    (h0 : form60 x < 0)
    (h1 : 0 ≤ form1044 x)
    (h2 : form1084 x ≤ 0)
    : False := by
  unfold form60 form1044 form1084 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 123 would falsify these necessary sign disjuncts. -/
theorem conflict123 (x : Fin 35 → ℝ)
    (h0 : form60 x < 0)
    (h1 : 0 ≤ form1212 x)
    (h2 : form1228 x ≤ 0)
    : False := by
  unfold form60 form1212 form1228 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 124 would falsify these necessary sign disjuncts. -/
theorem conflict124 (x : Fin 35 → ℝ)
    (h0 : form60 x < 0)
    (h1 : 0 ≤ form1292 x)
    (h2 : form1380 x ≤ 0)
    : False := by
  unfold form60 form1292 form1380 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 125 would falsify these necessary sign disjuncts. -/
theorem conflict125 (x : Fin 35 → ℝ)
    (h0 : form60 x < 0)
    (h1 : 0 ≤ form1700 x)
    (h2 : form1740 x ≤ 0)
    : False := by
  unfold form60 form1700 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 126 would falsify these necessary sign disjuncts. -/
theorem conflict126 (x : Fin 35 → ℝ)
    (h0 : 0 < form59 x)
    (h1 : form1422 x ≤ 0)
    (h2 : 0 ≤ form1630 x)
    : False := by
  unfold form59 form1422 form1630 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 127 would falsify these necessary sign disjuncts. -/
theorem conflict127 (x : Fin 35 → ℝ)
    (h0 : 0 < form41 x)
    (h1 : form1068 x ≤ 0)
    (h2 : 0 ≤ form1100 x)
    : False := by
  unfold form41 form1068 form1100 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 128 would falsify these necessary sign disjuncts. -/
theorem conflict128 (x : Fin 35 → ℝ)
    (h0 : 0 < form41 x)
    (h1 : form1076 x ≤ 0)
    (h2 : 0 ≤ form1108 x)
    : False := by
  unfold form41 form1076 form1108 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 129 would falsify these necessary sign disjuncts. -/
theorem conflict129 (x : Fin 35 → ℝ)
    (h0 : 0 < form41 x)
    (h1 : 0 ≤ form1210 x)
    (h2 : form1313 x ≤ 0)
    : False := by
  unfold form41 form1210 form1313 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 130 would falsify these necessary sign disjuncts. -/
theorem conflict130 (x : Fin 35 → ℝ)
    (h0 : 0 < form39 x)
    (h1 : form1028 x ≤ 0)
    (h2 : 0 ≤ form1068 x)
    : False := by
  unfold form39 form1028 form1068 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 131 would falsify these necessary sign disjuncts. -/
theorem conflict131 (x : Fin 35 → ℝ)
    (h0 : 0 < form39 x)
    (h1 : form1036 x ≤ 0)
    (h2 : 0 ≤ form1076 x)
    : False := by
  unfold form39 form1036 form1076 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 132 would falsify these necessary sign disjuncts. -/
theorem conflict132 (x : Fin 35 → ℝ)
    (h0 : 0 < form1757 x)
    (h1 : 0 < form175 x)
    (h2 : 0 ≤ form1044 x)
    (h3 : form1212 x ≤ 0)
    : False := by
  unfold form1757 form175 form1044 form1212 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 133 would falsify these necessary sign disjuncts. -/
theorem conflict133 (x : Fin 35 → ℝ)
    (h0 : form1752 x < 0)
    (h1 : 0 < form463 x)
    (h2 : form1178 x ≤ 0)
    (h3 : 0 ≤ form1497 x)
    : False := by
  unfold form1752 form463 form1178 form1497 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 134 would falsify these necessary sign disjuncts. -/
theorem conflict134 (x : Fin 35 → ℝ)
    (h0 : form1740 x < 0)
    (h1 : form60 x < 0)
    (h2 : 0 ≤ form1044 x)
    (h3 : form1124 x ≤ 0)
    : False := by
  unfold form1740 form60 form1044 form1124 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 135 would falsify these necessary sign disjuncts. -/
theorem conflict135 (x : Fin 35 → ℝ)
    (h0 : 0 < form1644 x)
    (h1 : form78 x < 0)
    (h2 : form1044 x ≤ 0)
    (h3 : 0 ≤ form1052 x)
    : False := by
  unfold form1644 form78 form1044 form1052 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 136 would falsify these necessary sign disjuncts. -/
theorem conflict136 (x : Fin 35 → ℝ)
    (h0 : 0 < form1606 x)
    (h1 : 0 < form1380 x)
    (h2 : form401 x < 0)
    (h3 : form112 x < 0)
    : False := by
  unfold form1606 form1380 form401 form112 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 137 would falsify these necessary sign disjuncts. -/
theorem conflict137 (x : Fin 35 → ℝ)
    (h0 : form1584 x < 0)
    (h1 : 0 < form522 x)
    (h2 : 0 < form463 x)
    (h3 : 0 ≤ form1560 x)
    : False := by
  unfold form1584 form522 form463 form1560 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 138 would falsify these necessary sign disjuncts. -/
theorem conflict138 (x : Fin 35 → ℝ)
    (h0 : form1550 x < 0)
    (h1 : 0 < form689 x)
    (h2 : 0 < form238 x)
    (h3 : 0 ≤ form1335 x)
    : False := by
  unfold form1550 form689 form238 form1335 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 139 would falsify these necessary sign disjuncts. -/
theorem conflict139 (x : Fin 35 → ℝ)
    (h0 : 0 < form1499 x)
    (h1 : 0 < form754 x)
    (h2 : form750 x < 0)
    (h3 : form737 x < 0)
    : False := by
  unfold form1499 form754 form750 form737 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 140 would falsify these necessary sign disjuncts. -/
theorem conflict140 (x : Fin 35 → ℝ)
    (h0 : 0 < form1416 x)
    (h1 : form939 x < 0)
    (h2 : form832 x < 0)
    (h3 : 0 ≤ form1212 x)
    : False := by
  unfold form1416 form939 form832 form1212 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 141 would falsify these necessary sign disjuncts. -/
theorem conflict141 (x : Fin 35 → ℝ)
    (h0 : form1383 x < 0)
    (h1 : 0 < form238 x)
    (h2 : 0 < form175 x)
    (h3 : 0 ≤ form1092 x)
    : False := by
  unfold form1383 form238 form175 form1092 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 142 would falsify these necessary sign disjuncts. -/
theorem conflict142 (x : Fin 35 → ℝ)
    (h0 : 0 < form1347 x)
    (h1 : 0 < form754 x)
    (h2 : form750 x < 0)
    (h3 : form739 x < 0)
    : False := by
  unfold form1347 form754 form750 form739 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 143 would falsify these necessary sign disjuncts. -/
theorem conflict143 (x : Fin 35 → ℝ)
    (h0 : 0 < form1283 x)
    (h1 : 0 < form754 x)
    (h2 : form750 x < 0)
    (h3 : form735 x < 0)
    : False := by
  unfold form1283 form754 form750 form735 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 144 would falsify these necessary sign disjuncts. -/
theorem conflict144 (x : Fin 35 → ℝ)
    (h0 : form1178 x < 0)
    (h1 : 0 < form463 x)
    (h2 : 0 ≤ form1497 x)
    (h3 : form1752 x ≤ 0)
    : False := by
  unfold form1178 form463 form1497 form1752 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 145 would falsify these necessary sign disjuncts. -/
theorem conflict145 (x : Fin 35 → ℝ)
    (h0 : 0 < form1155 x)
    (h1 : 0 < form754 x)
    (h2 : form750 x < 0)
    (h3 : form740 x < 0)
    : False := by
  unfold form1155 form754 form750 form740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 146 would falsify these necessary sign disjuncts. -/
theorem conflict146 (x : Fin 35 → ℝ)
    (h0 : 0 < form1154 x)
    (h1 : 0 < form463 x)
    (h2 : 0 < form129 x)
    (h3 : form1226 x ≤ 0)
    : False := by
  unfold form1154 form463 form129 form1226 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 147 would falsify these necessary sign disjuncts. -/
theorem conflict147 (x : Fin 35 → ℝ)
    (h0 : 0 < form1124 x)
    (h1 : 0 < form515 x)
    (h2 : 0 < form238 x)
    (h3 : form1116 x ≤ 0)
    : False := by
  unfold form1124 form515 form238 form1116 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 148 would falsify these necessary sign disjuncts. -/
theorem conflict148 (x : Fin 35 → ℝ)
    (h0 : form1124 x < 0)
    (h1 : 0 < form689 x)
    (h2 : form62 x < 0)
    (h3 : 0 ≤ form1092 x)
    : False := by
  unfold form1124 form689 form62 form1092 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 149 would falsify these necessary sign disjuncts. -/
theorem conflict149 (x : Fin 35 → ℝ)
    (h0 : form1116 x < 0)
    (h1 : 0 < form515 x)
    (h2 : 0 < form238 x)
    (h3 : 0 ≤ form1124 x)
    : False := by
  unfold form1116 form515 form238 form1124 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 150 would falsify these necessary sign disjuncts. -/
theorem conflict150 (x : Fin 35 → ℝ)
    (h0 : 0 < form1101 x)
    (h1 : form892 x < 0)
    (h2 : form1044 x ≤ 0)
    (h3 : 0 ≤ form1316 x)
    : False := by
  unfold form1101 form892 form1044 form1316 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 151 would falsify these necessary sign disjuncts. -/
theorem conflict151 (x : Fin 35 → ℝ)
    (h0 : 0 < form1100 x)
    (h1 : 0 < form41 x)
    (h2 : 0 < form39 x)
    (h3 : form1028 x ≤ 0)
    : False := by
  unfold form1100 form41 form39 form1028 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 152 would falsify these necessary sign disjuncts. -/
theorem conflict152 (x : Fin 35 → ℝ)
    (h0 : form1092 x < 0)
    (h1 : 0 < form687 x)
    (h2 : form60 x < 0)
    (h3 : 0 ≤ form1052 x)
    : False := by
  unfold form1092 form687 form60 form1052 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 153 would falsify these necessary sign disjuncts. -/
theorem conflict153 (x : Fin 35 → ℝ)
    (h0 : form1077 x < 0)
    (h1 : 0 < form100 x)
    (h2 : 0 < form41 x)
    (h3 : 0 ≤ form1100 x)
    : False := by
  unfold form1077 form100 form41 form1100 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 154 would falsify these necessary sign disjuncts. -/
theorem conflict154 (x : Fin 35 → ℝ)
    (h0 : 0 < form1069 x)
    (h1 : form1044 x < 0)
    (h2 : form890 x ≤ 0)
    (h3 : 0 ≤ form1212 x)
    : False := by
  unfold form1069 form1044 form890 form1212 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 155 would falsify these necessary sign disjuncts. -/
theorem conflict155 (x : Fin 35 → ℝ)
    (h0 : 0 < form1069 x)
    (h1 : form890 x ≤ 0)
    (h2 : form1084 x ≤ 0)
    (h3 : 0 ≤ form1228 x)
    : False := by
  unfold form1069 form890 form1084 form1228 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 156 would falsify these necessary sign disjuncts. -/
theorem conflict156 (x : Fin 35 → ℝ)
    (h0 : 0 < form1068 x)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form522 x)
    (h3 : form1028 x ≤ 0)
    : False := by
  unfold form1068 form1013 form522 form1028 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 157 would falsify these necessary sign disjuncts. -/
theorem conflict157 (x : Fin 35 → ℝ)
    (h0 : form1046 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form522 x)
    (h3 : 0 ≤ form1086 x)
    : False := by
  unfold form1046 form1013 form522 form1086 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 158 would falsify these necessary sign disjuncts. -/
theorem conflict158 (x : Fin 35 → ℝ)
    (h0 : form1044 x < 0)
    (h1 : form78 x < 0)
    (h2 : 0 ≤ form1052 x)
    (h3 : 0 ≤ form1644 x)
    : False := by
  unfold form1044 form78 form1052 form1644 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 159 would falsify these necessary sign disjuncts. -/
theorem conflict159 (x : Fin 35 → ℝ)
    (h0 : form1037 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form522 x)
    (h3 : 0 ≤ form1077 x)
    : False := by
  unfold form1037 form1013 form522 form1077 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 160 would falsify these necessary sign disjuncts. -/
theorem conflict160 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : 0 < form522 x)
    (h2 : form1028 x ≤ 0)
    (h3 : 0 ≤ form1068 x)
    : False := by
  unfold form1013 form522 form1028 form1068 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 161 would falsify these necessary sign disjuncts. -/
theorem conflict161 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : 0 < form522 x)
    (h2 : form1036 x ≤ 0)
    (h3 : 0 ≤ form1076 x)
    : False := by
  unfold form1013 form522 form1036 form1076 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 162 would falsify these necessary sign disjuncts. -/
theorem conflict162 (x : Fin 35 → ℝ)
    (h0 : form939 x < 0)
    (h1 : 0 < form687 x)
    (h2 : form1257 x ≤ 0)
    (h3 : 0 ≤ form1497 x)
    : False := by
  unfold form939 form687 form1257 form1497 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 163 would falsify these necessary sign disjuncts. -/
theorem conflict163 (x : Fin 35 → ℝ)
    (h0 : form939 x < 0)
    (h1 : 0 < form687 x)
    (h2 : form1344 x ≤ 0)
    (h3 : 0 ≤ form1560 x)
    : False := by
  unfold form939 form687 form1344 form1560 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 164 would falsify these necessary sign disjuncts. -/
theorem conflict164 (x : Fin 35 → ℝ)
    (h0 : form939 x < 0)
    (h1 : 0 < form687 x)
    (h2 : form1368 x ≤ 0)
    (h3 : 0 ≤ form1584 x)
    : False := by
  unfold form939 form687 form1368 form1584 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 165 would falsify these necessary sign disjuncts. -/
theorem conflict165 (x : Fin 35 → ℝ)
    (h0 : form934 x < 0)
    (h1 : 0 < form882 x)
    (h2 : 0 < form754 x)
    (h3 : form750 x < 0)
    : False := by
  unfold form934 form882 form754 form750 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 166 would falsify these necessary sign disjuncts. -/
theorem conflict166 (x : Fin 35 → ℝ)
    (h0 : form934 x < 0)
    (h1 : 0 < form754 x)
    (h2 : form750 x < 0)
    (h3 : 0 ≤ form882 x)
    : False := by
  unfold form934 form754 form750 form882 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 167 would falsify these necessary sign disjuncts. -/
theorem conflict167 (x : Fin 35 → ℝ)
    (h0 : 0 < form906 x)
    (h1 : 0 < form823 x)
    (h2 : form750 x < 0)
    (h3 : form880 x ≤ 0)
    : False := by
  unfold form906 form823 form750 form880 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 168 would falsify these necessary sign disjuncts. -/
theorem conflict168 (x : Fin 35 → ℝ)
    (h0 : 0 < form893 x)
    (h1 : form878 x < 0)
    (h2 : 0 < form823 x)
    (h3 : form794 x ≤ 0)
    : False := by
  unfold form893 form878 form823 form794 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 169 would falsify these necessary sign disjuncts. -/
theorem conflict169 (x : Fin 35 → ℝ)
    (h0 : 0 < form893 x)
    (h1 : form867 x < 0)
    (h2 : 0 < form754 x)
    (h3 : form750 x < 0)
    : False := by
  unfold form893 form867 form754 form750 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 170 would falsify these necessary sign disjuncts. -/
theorem conflict170 (x : Fin 35 → ℝ)
    (h0 : 0 < form893 x)
    (h1 : 0 < form754 x)
    (h2 : form750 x < 0)
    (h3 : form867 x ≤ 0)
    : False := by
  unfold form893 form754 form750 form867 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 171 would falsify these necessary sign disjuncts. -/
theorem conflict171 (x : Fin 35 → ℝ)
    (h0 : 0 < form689 x)
    (h1 : form62 x < 0)
    (h2 : 0 ≤ form1092 x)
    (h3 : form1124 x ≤ 0)
    : False := by
  unfold form689 form62 form1092 form1124 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 172 would falsify these necessary sign disjuncts. -/
theorem conflict172 (x : Fin 35 → ℝ)
    (h0 : 0 < form689 x)
    (h1 : form62 x < 0)
    (h2 : form1644 x ≤ 0)
    (h3 : 0 ≤ form1700 x)
    : False := by
  unfold form689 form62 form1644 form1700 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 173 would falsify these necessary sign disjuncts. -/
theorem conflict173 (x : Fin 35 → ℝ)
    (h0 : 0 < form687 x)
    (h1 : form60 x < 0)
    (h2 : 0 ≤ form1052 x)
    (h3 : form1092 x ≤ 0)
    : False := by
  unfold form687 form60 form1052 form1092 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 174 would falsify these necessary sign disjuncts. -/
theorem conflict174 (x : Fin 35 → ℝ)
    (h0 : 0 < form522 x)
    (h1 : 0 < form463 x)
    (h2 : 0 ≤ form1344 x)
    (h3 : form1368 x ≤ 0)
    : False := by
  unfold form522 form463 form1344 form1368 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 175 would falsify these necessary sign disjuncts. -/
theorem conflict175 (x : Fin 35 → ℝ)
    (h0 : 0 < form522 x)
    (h1 : 0 < form463 x)
    (h2 : 0 ≤ form1560 x)
    (h3 : form1584 x ≤ 0)
    : False := by
  unfold form522 form463 form1560 form1584 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 176 would falsify these necessary sign disjuncts. -/
theorem conflict176 (x : Fin 35 → ℝ)
    (h0 : 0 < form522 x)
    (h1 : form60 x < 0)
    (h2 : 0 ≤ form1486 x)
    (h3 : form1550 x ≤ 0)
    : False := by
  unfold form522 form60 form1486 form1550 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 177 would falsify these necessary sign disjuncts. -/
theorem conflict177 (x : Fin 35 → ℝ)
    (h0 : 0 < form515 x)
    (h1 : 0 < form238 x)
    (h2 : form1116 x ≤ 0)
    (h3 : 0 ≤ form1124 x)
    : False := by
  unfold form515 form238 form1116 form1124 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 178 would falsify these necessary sign disjuncts. -/
theorem conflict178 (x : Fin 35 → ℝ)
    (h0 : 0 < form515 x)
    (h1 : 0 < form238 x)
    (h2 : form1756 x ≤ 0)
    (h3 : 0 ≤ form1764 x)
    : False := by
  unfold form515 form238 form1756 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 179 would falsify these necessary sign disjuncts. -/
theorem conflict179 (x : Fin 35 → ℝ)
    (h0 : 0 < form463 x)
    (h1 : form411 x < 0)
    (h2 : form1281 x ≤ 0)
    (h3 : 0 ≤ form1497 x)
    : False := by
  unfold form463 form411 form1281 form1497 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 180 would falsify these necessary sign disjuncts. -/
theorem conflict180 (x : Fin 35 → ℝ)
    (h0 : 0 < form463 x)
    (h1 : form1159 x ≤ 0)
    (h2 : 0 ≤ form1497 x)
    (h3 : 0 ≤ form1732 x)
    : False := by
  unfold form463 form1159 form1497 form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 181 would falsify these necessary sign disjuncts. -/
theorem conflict181 (x : Fin 35 → ℝ)
    (h0 : 0 < form463 x)
    (h1 : form1178 x ≤ 0)
    (h2 : 0 ≤ form1497 x)
    (h3 : form1752 x ≤ 0)
    : False := by
  unfold form463 form1178 form1497 form1752 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 182 would falsify these necessary sign disjuncts. -/
theorem conflict182 (x : Fin 35 → ℝ)
    (h0 : form411 x < 0)
    (h1 : 0 ≤ form1234 x)
    (h2 : 0 ≤ form1560 x)
    (h3 : form1630 x ≤ 0)
    : False := by
  unfold form411 form1234 form1560 form1630 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 183 would falsify these necessary sign disjuncts. -/
theorem conflict183 (x : Fin 35 → ℝ)
    (h0 : form295 x < 0)
    (h1 : 0 < form175 x)
    (h2 : 0 ≤ form1084 x)
    (h3 : 0 ≤ form1606 x)
    : False := by
  unfold form295 form175 form1084 form1606 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 184 would falsify these necessary sign disjuncts. -/
theorem conflict184 (x : Fin 35 → ℝ)
    (h0 : 0 < form238 x)
    (h1 : 0 < form175 x)
    (h2 : 0 ≤ form1092 x)
    (h3 : form1383 x ≤ 0)
    : False := by
  unfold form238 form175 form1092 form1383 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 185 would falsify these necessary sign disjuncts. -/
theorem conflict185 (x : Fin 35 → ℝ)
    (h0 : 0 < form238 x)
    (h1 : form1212 x ≤ 0)
    (h2 : 0 ≤ form1292 x)
    (h3 : 0 ≤ form1765 x)
    : False := by
  unfold form238 form1212 form1292 form1765 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 186 would falsify these necessary sign disjuncts. -/
theorem conflict186 (x : Fin 35 → ℝ)
    (h0 : 0 < form235 x)
    (h1 : form1100 x ≤ 0)
    (h2 : form1159 x ≤ 0)
    (h3 : 0 ≤ form1497 x)
    : False := by
  unfold form235 form1100 form1159 form1497 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 187 would falsify these necessary sign disjuncts. -/
theorem conflict187 (x : Fin 35 → ℝ)
    (h0 : 0 < form175 x)
    (h1 : 0 ≤ form1044 x)
    (h2 : form1212 x ≤ 0)
    (h3 : 0 ≤ form1757 x)
    : False := by
  unfold form175 form1044 form1212 form1757 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 188 would falsify these necessary sign disjuncts. -/
theorem conflict188 (x : Fin 35 → ℝ)
    (h0 : 0 < form175 x)
    (h1 : 0 ≤ form1092 x)
    (h2 : form1292 x ≤ 0)
    (h3 : 0 ≤ form1644 x)
    : False := by
  unfold form175 form1092 form1292 form1644 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 189 would falsify these necessary sign disjuncts. -/
theorem conflict189 (x : Fin 35 → ℝ)
    (h0 : 0 < form129 x)
    (h1 : 0 < form41 x)
    (h2 : 0 < form39 x)
    (h3 : form1588 x ≤ 0)
    : False := by
  unfold form129 form41 form39 form1588 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 190 would falsify these necessary sign disjuncts. -/
theorem conflict190 (x : Fin 35 → ℝ)
    (h0 : 0 < form129 x)
    (h1 : 0 < form41 x)
    (h2 : form1068 x ≤ 0)
    (h3 : form1732 x ≤ 0)
    : False := by
  unfold form129 form41 form1068 form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 191 would falsify these necessary sign disjuncts. -/
theorem conflict191 (x : Fin 35 → ℝ)
    (h0 : 0 < form129 x)
    (h1 : 0 < form41 x)
    (h2 : form1460 x ≤ 0)
    (h3 : 0 ≤ form1521 x)
    : False := by
  unfold form129 form41 form1460 form1521 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 192 would falsify these necessary sign disjuncts. -/
theorem conflict192 (x : Fin 35 → ℝ)
    (h0 : 0 < form129 x)
    (h1 : form1100 x ≤ 0)
    (h2 : form1159 x ≤ 0)
    (h3 : 0 ≤ form1521 x)
    : False := by
  unfold form129 form1100 form1159 form1521 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 193 would falsify these necessary sign disjuncts. -/
theorem conflict193 (x : Fin 35 → ℝ)
    (h0 : form79 x < 0)
    (h1 : 0 ≤ form1052 x)
    (h2 : form1084 x ≤ 0)
    (h3 : 0 ≤ form1740 x)
    : False := by
  unfold form79 form1052 form1084 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 194 would falsify these necessary sign disjuncts. -/
theorem conflict194 (x : Fin 35 → ℝ)
    (h0 : form60 x < 0)
    (h1 : 0 ≤ form1044 x)
    (h2 : form1124 x ≤ 0)
    (h3 : form1740 x ≤ 0)
    : False := by
  unfold form60 form1044 form1124 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 195 would falsify these necessary sign disjuncts. -/
theorem conflict195 (x : Fin 35 → ℝ)
    (h0 : form60 x < 0)
    (h1 : form1228 x ≤ 0)
    (h2 : 0 ≤ form1292 x)
    (h3 : 0 ≤ form1757 x)
    : False := by
  unfold form60 form1228 form1292 form1757 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 196 would falsify these necessary sign disjuncts. -/
theorem conflict196 (x : Fin 35 → ℝ)
    (h0 : 0 < form41 x)
    (h1 : 0 < form39 x)
    (h2 : form1028 x ≤ 0)
    (h3 : 0 ≤ form1100 x)
    : False := by
  unfold form41 form39 form1028 form1100 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 197 would falsify these necessary sign disjuncts. -/
theorem conflict197 (x : Fin 35 → ℝ)
    (h0 : 0 < form41 x)
    (h1 : 0 < form39 x)
    (h2 : form1036 x ≤ 0)
    (h3 : 0 ≤ form1108 x)
    : False := by
  unfold form41 form39 form1036 form1108 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 198 would falsify these necessary sign disjuncts. -/
theorem conflict198 (x : Fin 35 → ℝ)
    (h0 : 0 < form1764 x)
    (h1 : 0 < form515 x)
    (h2 : 0 < form238 x)
    (h3 : form1234 x ≤ 0)
    (h4 : 0 ≤ form1384 x)
    : False := by
  unfold form1764 form515 form238 form1234 form1384 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 199 would falsify these necessary sign disjuncts. -/
theorem conflict199 (x : Fin 35 → ℝ)
    (h0 : form1749 x < 0)
    (h1 : 0 < form689 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form238 x)
    (h4 : form62 x < 0)
    : False := by
  unfold form1749 form689 form524 form238 form62 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

#print axioms conflict199
end E827Upper.Hard34352390144
