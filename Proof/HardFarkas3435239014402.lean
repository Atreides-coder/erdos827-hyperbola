module

public import Proof.HardForms34352390144
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace E827Upper.Hard34352390144
set_option maxHeartbeats 0
set_option maxRecDepth 20000

/-- Falsifying clause 200 would falsify these necessary sign disjuncts. -/
theorem conflict200 (x : Fin 35 → ℝ)
    (h0 : form1741 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form519 x)
    (h3 : form1065 x ≤ 0)
    (h4 : 0 ≤ form1384 x)
    : False := by
  unfold form1741 form719 form519 form1065 form1384 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 201 would falsify these necessary sign disjuncts. -/
theorem conflict201 (x : Fin 35 → ℝ)
    (h0 : 0 < form1740 x)
    (h1 : 0 < form1606 x)
    (h2 : 0 < form1066 x)
    (h3 : form401 x < 0)
    (h4 : form112 x < 0)
    : False := by
  unfold form1740 form1606 form1066 form401 form112 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 202 would falsify these necessary sign disjuncts. -/
theorem conflict202 (x : Fin 35 → ℝ)
    (h0 : form1740 x < 0)
    (h1 : form1064 x < 0)
    (h2 : form60 x < 0)
    (h3 : 0 ≤ form1005 x)
    (h4 : 0 ≤ form1044 x)
    : False := by
  unfold form1740 form1064 form60 form1005 form1044 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 203 would falsify these necessary sign disjuncts. -/
theorem conflict203 (x : Fin 35 → ℝ)
    (h0 : form1740 x < 0)
    (h1 : 0 < form515 x)
    (h2 : 0 < form238 x)
    (h3 : 0 ≤ form1084 x)
    (h4 : form1116 x ≤ 0)
    : False := by
  unfold form1740 form515 form238 form1084 form1116 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 204 would falsify these necessary sign disjuncts. -/
theorem conflict204 (x : Fin 35 → ℝ)
    (h0 : form1740 x < 0)
    (h1 : 0 < form175 x)
    (h2 : form60 x < 0)
    (h3 : 0 ≤ form1044 x)
    (h4 : form1066 x ≤ 0)
    : False := by
  unfold form1740 form175 form60 form1044 form1066 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 205 would falsify these necessary sign disjuncts. -/
theorem conflict205 (x : Fin 35 → ℝ)
    (h0 : 0 < form1676 x)
    (h1 : form939 x < 0)
    (h2 : 0 < form687 x)
    (h3 : form401 x < 0)
    (h4 : form112 x < 0)
    : False := by
  unfold form1676 form939 form687 form401 form112 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 206 would falsify these necessary sign disjuncts. -/
theorem conflict206 (x : Fin 35 → ℝ)
    (h0 : 0 < form1658 x)
    (h1 : 0 < form719 x)
    (h2 : form80 x < 0)
    (h3 : 0 < form20 x)
    (h4 : form1713 x ≤ 0)
    : False := by
  unfold form1658 form719 form80 form20 form1713 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 2 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 207 would falsify these necessary sign disjuncts. -/
theorem conflict207 (x : Fin 35 → ℝ)
    (h0 : 0 < form1630 x)
    (h1 : 0 < form719 x)
    (h2 : 0 < form689 x)
    (h3 : form112 x < 0)
    (h4 : form1368 x ≤ 0)
    : False := by
  unfold form1630 form719 form689 form112 form1368 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 208 would falsify these necessary sign disjuncts. -/
theorem conflict208 (x : Fin 35 → ℝ)
    (h0 : 0 < form1606 x)
    (h1 : form1344 x < 0)
    (h2 : 0 < form519 x)
    (h3 : 0 < form515 x)
    (h4 : form131 x < 0)
    : False := by
  unfold form1606 form1344 form519 form515 form131 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 209 would falsify these necessary sign disjuncts. -/
theorem conflict209 (x : Fin 35 → ℝ)
    (h0 : 0 < form1563 x)
    (h1 : 0 < form754 x)
    (h2 : form750 x < 0)
    (h3 : form739 x < 0)
    (h4 : form737 x < 0)
    : False := by
  unfold form1563 form754 form750 form739 form737 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 210 would falsify these necessary sign disjuncts. -/
theorem conflict210 (x : Fin 35 → ℝ)
    (h0 : 0 < form1523 x)
    (h1 : 0 < form754 x)
    (h2 : form750 x < 0)
    (h3 : form737 x < 0)
    (h4 : form735 x < 0)
    : False := by
  unfold form1523 form754 form750 form737 form735 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 211 would falsify these necessary sign disjuncts. -/
theorem conflict211 (x : Fin 35 → ℝ)
    (h0 : form1468 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form524 x)
    (h3 : 0 ≤ form1384 x)
    (h4 : 0 ≤ form1764 x)
    : False := by
  unfold form1468 form719 form524 form1384 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 212 would falsify these necessary sign disjuncts. -/
theorem conflict212 (x : Fin 35 → ℝ)
    (h0 : 0 < form1419 x)
    (h1 : 0 < form754 x)
    (h2 : form750 x < 0)
    (h3 : form740 x < 0)
    (h4 : form737 x < 0)
    : False := by
  unfold form1419 form754 form750 form740 form737 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 213 would falsify these necessary sign disjuncts. -/
theorem conflict213 (x : Fin 35 → ℝ)
    (h0 : 0 < form1371 x)
    (h1 : 0 < form754 x)
    (h2 : form750 x < 0)
    (h3 : form739 x < 0)
    (h4 : form735 x < 0)
    : False := by
  unfold form1371 form754 form750 form739 form735 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 214 would falsify these necessary sign disjuncts. -/
theorem conflict214 (x : Fin 35 → ℝ)
    (h0 : 0 < form1226 x)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form41 x)
    (h4 : form1308 x ≤ 0)
    : False := by
  unfold form1226 form1013 form522 form41 form1308 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 215 would falsify these necessary sign disjuncts. -/
theorem conflict215 (x : Fin 35 → ℝ)
    (h0 : 0 < form1212 x)
    (h1 : 0 < form519 x)
    (h2 : 0 < form515 x)
    (h3 : form112 x < 0)
    (h4 : form1188 x ≤ 0)
    : False := by
  unfold form1212 form519 form515 form112 form1188 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 216 would falsify these necessary sign disjuncts. -/
theorem conflict216 (x : Fin 35 → ℝ)
    (h0 : form1193 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form524 x)
    (h3 : form1497 x ≤ 0)
    (h4 : 0 ≤ form1584 x)
    : False := by
  unfold form1193 form731 form524 form1497 form1584 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 217 would falsify these necessary sign disjuncts. -/
theorem conflict217 (x : Fin 35 → ℝ)
    (h0 : 0 < form1191 x)
    (h1 : 0 < form522 x)
    (h2 : 0 < form515 x)
    (h3 : form1060 x ≤ 0)
    (h4 : form1644 x ≤ 0)
    : False := by
  unfold form1191 form522 form515 form1060 form1644 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 218 would falsify these necessary sign disjuncts. -/
theorem conflict218 (x : Fin 35 → ℝ)
    (h0 : 0 < form1179 x)
    (h1 : 0 < form754 x)
    (h2 : form750 x < 0)
    (h3 : form740 x < 0)
    (h4 : form735 x < 0)
    : False := by
  unfold form1179 form754 form750 form740 form735 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 219 would falsify these necessary sign disjuncts. -/
theorem conflict219 (x : Fin 35 → ℝ)
    (h0 : 0 < form1152 x)
    (h1 : form943 x < 0)
    (h2 : form807 x < 0)
    (h3 : 0 ≤ form1468 x)
    (h4 : 0 ≤ form1644 x)
    : False := by
  unfold form1152 form943 form807 form1468 form1644 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 220 would falsify these necessary sign disjuncts. -/
theorem conflict220 (x : Fin 35 → ℝ)
    (h0 : form1084 x < 0)
    (h1 : 0 < form689 x)
    (h2 : 0 < form515 x)
    (h3 : 0 < form238 x)
    (h4 : 0 ≤ form1092 x)
    : False := by
  unfold form1084 form689 form515 form238 form1092 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 221 would falsify these necessary sign disjuncts. -/
theorem conflict221 (x : Fin 35 → ℝ)
    (h0 : 0 < form1069 x)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : form892 x < 0)
    (h4 : 0 ≤ form1693 x)
    : False := by
  unfold form1069 form1020 form1013 form892 form1693 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 222 would falsify these necessary sign disjuncts. -/
theorem conflict222 (x : Fin 35 → ℝ)
    (h0 : 0 < form1067 x)
    (h1 : 0 < form893 x)
    (h2 : 0 < form754 x)
    (h3 : form750 x < 0)
    (h4 : form825 x ≤ 0)
    : False := by
  unfold form1067 form893 form754 form750 form825 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 223 would falsify these necessary sign disjuncts. -/
theorem conflict223 (x : Fin 35 → ℝ)
    (h0 : form1044 x < 0)
    (h1 : 0 < form1029 x)
    (h2 : form890 x ≤ 0)
    (h3 : form1013 x ≤ 0)
    (h4 : 0 ≤ form1212 x)
    : False := by
  unfold form1044 form1029 form890 form1013 form1212 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 224 would falsify these necessary sign disjuncts. -/
theorem conflict224 (x : Fin 35 → ℝ)
    (h0 : form1037 x < 0)
    (h1 : form1020 x < 0)
    (h2 : 0 < form41 x)
    (h3 : 0 < form39 x)
    (h4 : 0 ≤ form1109 x)
    : False := by
  unfold form1037 form1020 form41 form39 form1109 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 2 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 225 would falsify these necessary sign disjuncts. -/
theorem conflict225 (x : Fin 35 → ℝ)
    (h0 : 0 < form1029 x)
    (h1 : form1020 x < 0)
    (h2 : form892 x < 0)
    (h3 : form1116 x ≤ 0)
    (h4 : 0 ≤ form1234 x)
    : False := by
  unfold form1029 form1020 form892 form1116 form1234 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 226 would falsify these necessary sign disjuncts. -/
theorem conflict226 (x : Fin 35 → ℝ)
    (h0 : 0 < form1029 x)
    (h1 : form890 x ≤ 0)
    (h2 : form1013 x ≤ 0)
    (h3 : form1084 x ≤ 0)
    (h4 : 0 ≤ form1228 x)
    : False := by
  unfold form1029 form890 form1013 form1084 form1228 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 227 would falsify these necessary sign disjuncts. -/
theorem conflict227 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : 0 < form890 x)
    (h2 : form1029 x ≤ 0)
    (h3 : 0 ≤ form1044 x)
    (h4 : form1212 x ≤ 0)
    : False := by
  unfold form1013 form890 form1029 form1044 form1212 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 228 would falsify these necessary sign disjuncts. -/
theorem conflict228 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : 0 < form522 x)
    (h2 : 0 < form41 x)
    (h3 : form1028 x ≤ 0)
    (h4 : 0 ≤ form1100 x)
    : False := by
  unfold form1013 form522 form41 form1028 form1100 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 229 would falsify these necessary sign disjuncts. -/
theorem conflict229 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : 0 < form522 x)
    (h2 : 0 < form41 x)
    (h3 : form1036 x ≤ 0)
    (h4 : 0 ≤ form1108 x)
    : False := by
  unfold form1013 form522 form41 form1036 form1108 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 230 would falsify these necessary sign disjuncts. -/
theorem conflict230 (x : Fin 35 → ℝ)
    (h0 : form944 x < 0)
    (h1 : 0 < form717 x)
    (h2 : 0 < form522 x)
    (h3 : form1060 x ≤ 0)
    (h4 : 0 ≤ form1468 x)
    : False := by
  unfold form944 form717 form522 form1060 form1468 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 231 would falsify these necessary sign disjuncts. -/
theorem conflict231 (x : Fin 35 → ℝ)
    (h0 : form939 x < 0)
    (h1 : 0 < form689 x)
    (h2 : 0 < form687 x)
    (h3 : form1178 x ≤ 0)
    (h4 : 0 ≤ form1442 x)
    : False := by
  unfold form939 form689 form687 form1178 form1442 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 232 would falsify these necessary sign disjuncts. -/
theorem conflict232 (x : Fin 35 → ℝ)
    (h0 : form939 x < 0)
    (h1 : 0 < form689 x)
    (h2 : 0 < form687 x)
    (h3 : form1313 x ≤ 0)
    (h4 : 0 ≤ form1529 x)
    : False := by
  unfold form939 form689 form687 form1313 form1529 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 233 would falsify these necessary sign disjuncts. -/
theorem conflict233 (x : Fin 35 → ℝ)
    (h0 : form939 x < 0)
    (h1 : 0 < form687 x)
    (h2 : form401 x < 0)
    (h3 : form112 x < 0)
    (h4 : 0 ≤ form1676 x)
    : False := by
  unfold form939 form687 form401 form112 form1676 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 234 would falsify these necessary sign disjuncts. -/
theorem conflict234 (x : Fin 35 → ℝ)
    (h0 : form939 x < 0)
    (h1 : 0 < form687 x)
    (h2 : form401 x < 0)
    (h3 : 0 ≤ form1297 x)
    (h4 : 0 ≤ form1497 x)
    : False := by
  unfold form939 form687 form401 form1297 form1497 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 235 would falsify these necessary sign disjuncts. -/
theorem conflict235 (x : Fin 35 → ℝ)
    (h0 : form939 x < 0)
    (h1 : 0 < form687 x)
    (h2 : form401 x < 0)
    (h3 : 0 ≤ form1384 x)
    (h4 : 0 ≤ form1560 x)
    : False := by
  unfold form939 form687 form401 form1384 form1560 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 236 would falsify these necessary sign disjuncts. -/
theorem conflict236 (x : Fin 35 → ℝ)
    (h0 : 0 < form754 x)
    (h1 : form750 x < 0)
    (h2 : form740 x < 0)
    (h3 : form735 x < 0)
    (h4 : form949 x ≤ 0)
    : False := by
  unfold form754 form750 form740 form735 form949 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 237 would falsify these necessary sign disjuncts. -/
theorem conflict237 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form519 x)
    (h2 : 0 < form375 x)
    (h3 : form1359 x ≤ 0)
    (h4 : 0 ≤ form1384 x)
    : False := by
  unfold form719 form519 form375 form1359 form1384 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 238 would falsify these necessary sign disjuncts. -/
theorem conflict238 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : form80 x < 0)
    (h2 : 0 < form41 x)
    (h3 : form890 x ≤ 0)
    (h4 : 0 ≤ form892 x)
    : False := by
  unfold form719 form80 form41 form890 form892 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 239 would falsify these necessary sign disjuncts. -/
theorem conflict239 (x : Fin 35 → ℝ)
    (h0 : 0 < form717 x)
    (h1 : 0 < form522 x)
    (h2 : form944 x ≤ 0)
    (h3 : form1060 x ≤ 0)
    (h4 : 0 ≤ form1468 x)
    : False := by
  unfold form717 form522 form944 form1060 form1468 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 240 would falsify these necessary sign disjuncts. -/
theorem conflict240 (x : Fin 35 → ℝ)
    (h0 : 0 < form689 x)
    (h1 : 0 < form524 x)
    (h2 : 0 < form238 x)
    (h3 : form62 x < 0)
    (h4 : form1749 x ≤ 0)
    : False := by
  unfold form689 form524 form238 form62 form1749 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 241 would falsify these necessary sign disjuncts. -/
theorem conflict241 (x : Fin 35 → ℝ)
    (h0 : 0 < form689 x)
    (h1 : 0 < form524 x)
    (h2 : form62 x < 0)
    (h3 : form1191 x ≤ 0)
    (h4 : 0 ≤ form1295 x)
    : False := by
  unfold form689 form524 form62 form1191 form1295 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 242 would falsify these necessary sign disjuncts. -/
theorem conflict242 (x : Fin 35 → ℝ)
    (h0 : 0 < form689 x)
    (h1 : 0 < form515 x)
    (h2 : 0 < form238 x)
    (h3 : form62 x < 0)
    (h4 : form1748 x ≤ 0)
    : False := by
  unfold form689 form515 form238 form62 form1748 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 243 would falsify these necessary sign disjuncts. -/
theorem conflict243 (x : Fin 35 → ℝ)
    (h0 : 0 < form689 x)
    (h1 : 0 < form515 x)
    (h2 : 0 < form238 x)
    (h3 : form1084 x ≤ 0)
    (h4 : 0 ≤ form1092 x)
    : False := by
  unfold form689 form515 form238 form1084 form1092 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 244 would falsify these necessary sign disjuncts. -/
theorem conflict244 (x : Fin 35 → ℝ)
    (h0 : 0 < form689 x)
    (h1 : 0 < form515 x)
    (h2 : 0 < form238 x)
    (h3 : form1228 x ≤ 0)
    (h4 : 0 ≤ form1468 x)
    : False := by
  unfold form689 form515 form238 form1228 form1468 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 245 would falsify these necessary sign disjuncts. -/
theorem conflict245 (x : Fin 35 → ℝ)
    (h0 : 0 < form689 x)
    (h1 : form62 x < 0)
    (h2 : 0 ≤ form1044 x)
    (h3 : form1124 x ≤ 0)
    (h4 : form1644 x ≤ 0)
    : False := by
  unfold form689 form62 form1044 form1124 form1644 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 246 would falsify these necessary sign disjuncts. -/
theorem conflict246 (x : Fin 35 → ℝ)
    (h0 : 0 < form689 x)
    (h1 : form62 x < 0)
    (h2 : form1044 x ≤ 0)
    (h3 : 0 ≤ form1092 x)
    (h4 : 0 ≤ form1700 x)
    : False := by
  unfold form689 form62 form1044 form1092 form1700 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 247 would falsify these necessary sign disjuncts. -/
theorem conflict247 (x : Fin 35 → ℝ)
    (h0 : 0 < form687 x)
    (h1 : 0 < form515 x)
    (h2 : form1065 x ≤ 0)
    (h3 : 0 ≤ form1191 x)
    (h4 : form1644 x ≤ 0)
    : False := by
  unfold form687 form515 form1065 form1191 form1644 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 248 would falsify these necessary sign disjuncts. -/
theorem conflict248 (x : Fin 35 → ℝ)
    (h0 : 0 < form524 x)
    (h1 : 0 < form515 x)
    (h2 : form1084 x ≤ 0)
    (h3 : 0 ≤ form1124 x)
    (h4 : 0 ≤ form1741 x)
    : False := by
  unfold form524 form515 form1084 form1124 form1741 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 249 would falsify these necessary sign disjuncts. -/
theorem conflict249 (x : Fin 35 → ℝ)
    (h0 : 0 < form522 x)
    (h1 : 0 < form515 x)
    (h2 : form1060 x ≤ 0)
    (h3 : 0 ≤ form1191 x)
    (h4 : form1644 x ≤ 0)
    : False := by
  unfold form522 form515 form1060 form1191 form1644 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 250 would falsify these necessary sign disjuncts. -/
theorem conflict250 (x : Fin 35 → ℝ)
    (h0 : 0 < form519 x)
    (h1 : 0 < form515 x)
    (h2 : form112 x < 0)
    (h3 : form1065 x ≤ 0)
    (h4 : 0 ≤ form1468 x)
    : False := by
  unfold form519 form515 form112 form1065 form1468 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 251 would falsify these necessary sign disjuncts. -/
theorem conflict251 (x : Fin 35 → ℝ)
    (h0 : 0 < form515 x)
    (h1 : 0 < form238 x)
    (h2 : form80 x < 0)
    (h3 : 0 ≤ form1092 x)
    (h4 : form1116 x ≤ 0)
    : False := by
  unfold form515 form238 form80 form1092 form1116 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 252 would falsify these necessary sign disjuncts. -/
theorem conflict252 (x : Fin 35 → ℝ)
    (h0 : 0 < form515 x)
    (h1 : 0 < form238 x)
    (h2 : 0 < form59 x)
    (h3 : form1636 x ≤ 0)
    (h4 : 0 ≤ form1764 x)
    : False := by
  unfold form515 form238 form59 form1636 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 253 would falsify these necessary sign disjuncts. -/
theorem conflict253 (x : Fin 35 → ℝ)
    (h0 : 0 < form515 x)
    (h1 : 0 < form238 x)
    (h2 : 0 ≤ form1084 x)
    (h3 : form1116 x ≤ 0)
    (h4 : form1740 x ≤ 0)
    : False := by
  unfold form515 form238 form1084 form1116 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 254 would falsify these necessary sign disjuncts. -/
theorem conflict254 (x : Fin 35 → ℝ)
    (h0 : 0 < form463 x)
    (h1 : 0 < form129 x)
    (h2 : 0 < form41 x)
    (h3 : 0 < form39 x)
    (h4 : form1612 x ≤ 0)
    : False := by
  unfold form463 form129 form41 form39 form1612 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 255 would falsify these necessary sign disjuncts. -/
theorem conflict255 (x : Fin 35 → ℝ)
    (h0 : 0 < form463 x)
    (h1 : 0 < form129 x)
    (h2 : 0 < form41 x)
    (h3 : form1460 x ≤ 0)
    (h4 : 0 ≤ form1497 x)
    : False := by
  unfold form463 form129 form41 form1460 form1497 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 256 would falsify these necessary sign disjuncts. -/
theorem conflict256 (x : Fin 35 → ℝ)
    (h0 : 0 < form463 x)
    (h1 : 0 < form129 x)
    (h2 : form1100 x ≤ 0)
    (h3 : form1159 x ≤ 0)
    (h4 : 0 ≤ form1497 x)
    : False := by
  unfold form463 form129 form1100 form1159 form1497 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 257 would falsify these necessary sign disjuncts. -/
theorem conflict257 (x : Fin 35 → ℝ)
    (h0 : 0 < form463 x)
    (h1 : 0 < form129 x)
    (h2 : form1108 x ≤ 0)
    (h3 : form1135 x ≤ 0)
    (h4 : 0 ≤ form1497 x)
    : False := by
  unfold form463 form129 form1108 form1135 form1497 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 258 would falsify these necessary sign disjuncts. -/
theorem conflict258 (x : Fin 35 → ℝ)
    (h0 : 0 < form463 x)
    (h1 : 0 < form129 x)
    (h2 : form1226 x ≤ 0)
    (h3 : 0 ≤ form1497 x)
    (h4 : form1752 x ≤ 0)
    : False := by
  unfold form463 form129 form1226 form1497 form1752 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 259 would falsify these necessary sign disjuncts. -/
theorem conflict259 (x : Fin 35 → ℝ)
    (h0 : form402 x < 0)
    (h1 : form112 x < 0)
    (h2 : 0 ≤ form1084 x)
    (h3 : form1124 x ≤ 0)
    (h4 : 0 ≤ form1631 x)
    : False := by
  unfold form402 form112 form1084 form1124 form1631 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 260 would falsify these necessary sign disjuncts. -/
theorem conflict260 (x : Fin 35 → ℝ)
    (h0 : form401 x < 0)
    (h1 : form112 x < 0)
    (h2 : form60 x < 0)
    (h3 : 0 ≤ form1044 x)
    (h4 : 0 ≤ form1398 x)
    : False := by
  unfold form401 form112 form60 form1044 form1398 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 261 would falsify these necessary sign disjuncts. -/
theorem conflict261 (x : Fin 35 → ℝ)
    (h0 : 0 < form375 x)
    (h1 : 0 < form238 x)
    (h2 : 0 < form175 x)
    (h3 : 0 ≤ form1092 x)
    (h4 : form1359 x ≤ 0)
    : False := by
  unfold form375 form238 form175 form1092 form1359 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 262 would falsify these necessary sign disjuncts. -/
theorem conflict262 (x : Fin 35 → ℝ)
    (h0 : 0 < form375 x)
    (h1 : 0 < form238 x)
    (h2 : form60 x < 0)
    (h3 : 0 ≤ form1292 x)
    (h4 : form1574 x ≤ 0)
    : False := by
  unfold form375 form238 form60 form1292 form1574 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 263 would falsify these necessary sign disjuncts. -/
theorem conflict263 (x : Fin 35 → ℝ)
    (h0 : 0 < form238 x)
    (h1 : 0 < form175 x)
    (h2 : 0 ≤ form1092 x)
    (h3 : form1468 x ≤ 0)
    (h4 : 0 ≤ form1765 x)
    : False := by
  unfold form238 form175 form1092 form1468 form1765 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 264 would falsify these necessary sign disjuncts. -/
theorem conflict264 (x : Fin 35 → ℝ)
    (h0 : 0 < form175 x)
    (h1 : 0 < form92 x)
    (h2 : form60 x < 0)
    (h3 : 0 ≤ form1052 x)
    (h4 : form1380 x ≤ 0)
    : False := by
  unfold form175 form92 form60 form1052 form1380 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 265 would falsify these necessary sign disjuncts. -/
theorem conflict265 (x : Fin 35 → ℝ)
    (h0 : 0 < form129 x)
    (h1 : 0 < form41 x)
    (h2 : 0 < form39 x)
    (h3 : 0 ≤ form1178 x)
    (h4 : form1308 x ≤ 0)
    : False := by
  unfold form129 form41 form39 form1178 form1308 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 266 would falsify these necessary sign disjuncts. -/
theorem conflict266 (x : Fin 35 → ℝ)
    (h0 : 0 < form129 x)
    (h1 : 0 < form41 x)
    (h2 : 0 < form39 x)
    (h3 : form1444 x ≤ 0)
    (h4 : 0 ≤ form1521 x)
    : False := by
  unfold form129 form41 form39 form1444 form1521 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 267 would falsify these necessary sign disjuncts. -/
theorem conflict267 (x : Fin 35 → ℝ)
    (h0 : 0 < form129 x)
    (h1 : 0 < form41 x)
    (h2 : form1068 x ≤ 0)
    (h3 : form1159 x ≤ 0)
    (h4 : 0 ≤ form1521 x)
    : False := by
  unfold form129 form41 form1068 form1159 form1521 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 268 would falsify these necessary sign disjuncts. -/
theorem conflict268 (x : Fin 35 → ℝ)
    (h0 : 0 < form126 x)
    (h1 : form62 x < 0)
    (h2 : form60 x < 0)
    (h3 : 0 ≤ form1044 x)
    (h4 : form1108 x ≤ 0)
    : False := by
  unfold form126 form62 form60 form1044 form1108 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 269 would falsify these necessary sign disjuncts. -/
theorem conflict269 (x : Fin 35 → ℝ)
    (h0 : 0 < form126 x)
    (h1 : 0 < form41 x)
    (h2 : 0 < form39 x)
    (h3 : form1036 x ≤ 0)
    (h4 : 0 ≤ form1116 x)
    : False := by
  unfold form126 form41 form39 form1036 form1116 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 270 would falsify these necessary sign disjuncts. -/
theorem conflict270 (x : Fin 35 → ℝ)
    (h0 : form112 x < 0)
    (h1 : form60 x < 0)
    (h2 : 0 ≤ form1044 x)
    (h3 : form1124 x ≤ 0)
    (h4 : 0 ≤ form1764 x)
    : False := by
  unfold form112 form60 form1044 form1124 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 271 would falsify these necessary sign disjuncts. -/
theorem conflict271 (x : Fin 35 → ℝ)
    (h0 : form1740 x < 0)
    (h1 : form1124 x < 0)
    (h2 : 0 < form689 x)
    (h3 : 0 < form515 x)
    (h4 : 0 < form238 x)
    (h5 : 0 ≤ form1092 x)
    : False := by
  unfold form1740 form1124 form689 form515 form238 form1092 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 272 would falsify these necessary sign disjuncts. -/
theorem conflict272 (x : Fin 35 → ℝ)
    (h0 : form1740 x < 0)
    (h1 : 0 < form689 x)
    (h2 : 0 < form515 x)
    (h3 : 0 < form238 x)
    (h4 : 0 ≤ form1092 x)
    (h5 : form1116 x ≤ 0)
    : False := by
  unfold form1740 form689 form515 form238 form1092 form1116 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 2 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 273 would falsify these necessary sign disjuncts. -/
theorem conflict273 (x : Fin 35 → ℝ)
    (h0 : form1740 x < 0)
    (h1 : 0 < form689 x)
    (h2 : 0 < form515 x)
    (h3 : 0 < form238 x)
    (h4 : 0 ≤ form1092 x)
    (h5 : form1124 x ≤ 0)
    : False := by
  unfold form1740 form689 form515 form238 form1092 form1124 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 274 would falsify these necessary sign disjuncts. -/
theorem conflict274 (x : Fin 35 → ℝ)
    (h0 : form1653 x < 0)
    (h1 : 0 < form689 x)
    (h2 : 0 < form687 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form238 x)
    (h5 : form60 x < 0)
    : False := by
  unfold form1653 form689 form687 form522 form238 form60 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 275 would falsify these necessary sign disjuncts. -/
theorem conflict275 (x : Fin 35 → ℝ)
    (h0 : 0 < form1587 x)
    (h1 : 0 < form754 x)
    (h2 : form750 x < 0)
    (h3 : form739 x < 0)
    (h4 : form737 x < 0)
    (h5 : form735 x < 0)
    : False := by
  unfold form1587 form754 form750 form739 form737 form735 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 276 would falsify these necessary sign disjuncts. -/
theorem conflict276 (x : Fin 35 → ℝ)
    (h0 : 0 < form1452 x)
    (h1 : 0 < form689 x)
    (h2 : 0 < form687 x)
    (h3 : 0 < form515 x)
    (h4 : 0 < form238 x)
    (h5 : form1212 x ≤ 0)
    : False := by
  unfold form1452 form689 form687 form515 form238 form1212 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 277 would falsify these necessary sign disjuncts. -/
theorem conflict277 (x : Fin 35 → ℝ)
    (h0 : 0 < form1443 x)
    (h1 : 0 < form754 x)
    (h2 : form750 x < 0)
    (h3 : form740 x < 0)
    (h4 : form737 x < 0)
    (h5 : form735 x < 0)
    : False := by
  unfold form1443 form754 form750 form740 form737 form735 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 278 would falsify these necessary sign disjuncts. -/
theorem conflict278 (x : Fin 35 → ℝ)
    (h0 : form1341 x < 0)
    (h1 : 0 < form620 x)
    (h2 : 0 < form615 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form375 x)
    (h5 : form62 x < 0)
    : False := by
  unfold form1341 form620 form615 form524 form375 form62 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 279 would falsify these necessary sign disjuncts. -/
theorem conflict279 (x : Fin 35 → ℝ)
    (h0 : 0 < form1316 x)
    (h1 : form1234 x < 0)
    (h2 : 0 < form515 x)
    (h3 : 0 < form238 x)
    (h4 : form60 x < 0)
    (h5 : form1740 x ≤ 0)
    : False := by
  unfold form1316 form1234 form515 form238 form60 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 280 would falsify these necessary sign disjuncts. -/
theorem conflict280 (x : Fin 35 → ℝ)
    (h0 : 0 < form1316 x)
    (h1 : 0 < form719 x)
    (h2 : 0 < form689 x)
    (h3 : 0 < form524 x)
    (h4 : form62 x < 0)
    (h5 : form1212 x ≤ 0)
    : False := by
  unfold form1316 form719 form689 form524 form62 form1212 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 281 would falsify these necessary sign disjuncts. -/
theorem conflict281 (x : Fin 35 → ℝ)
    (h0 : 0 < form1295 x)
    (h1 : 0 < form689 x)
    (h2 : 0 < form687 x)
    (h3 : 0 < form515 x)
    (h4 : form60 x < 0)
    (h5 : form1380 x ≤ 0)
    : False := by
  unfold form1295 form689 form687 form515 form60 form1380 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 282 would falsify these necessary sign disjuncts. -/
theorem conflict282 (x : Fin 35 → ℝ)
    (h0 : form1210 x < 0)
    (h1 : form939 x < 0)
    (h2 : 0 < form689 x)
    (h3 : 0 < form687 x)
    (h4 : 0 ≤ form1100 x)
    (h5 : 0 ≤ form1351 x)
    : False := by
  unfold form1210 form939 form689 form687 form1100 form1351 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 283 would falsify these necessary sign disjuncts. -/
theorem conflict283 (x : Fin 35 → ℝ)
    (h0 : 0 < form1193 x)
    (h1 : 0 < form1153 x)
    (h2 : 0 < form515 x)
    (h3 : 0 < form238 x)
    (h4 : form1630 x ≤ 0)
    (h5 : 0 ≤ form1764 x)
    : False := by
  unfold form1193 form1153 form515 form238 form1630 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 284 would falsify these necessary sign disjuncts. -/
theorem conflict284 (x : Fin 35 → ℝ)
    (h0 : 0 < form1153 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form524 x)
    (h3 : form401 x < 0)
    (h4 : form1497 x ≤ 0)
    (h5 : 0 ≤ form1584 x)
    : False := by
  unfold form1153 form731 form524 form401 form1497 form1584 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 285 would falsify these necessary sign disjuncts. -/
theorem conflict285 (x : Fin 35 → ℝ)
    (h0 : form1109 x < 0)
    (h1 : 0 < form463 x)
    (h2 : 0 < form129 x)
    (h3 : 0 < form121 x)
    (h4 : form1159 x ≤ 0)
    (h5 : 0 ≤ form1497 x)
    : False := by
  unfold form1109 form463 form129 form121 form1159 form1497 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 286 would falsify these necessary sign disjuncts. -/
theorem conflict286 (x : Fin 35 → ℝ)
    (h0 : 0 < form1069 x)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : form892 x < 0)
    (h4 : form1116 x ≤ 0)
    (h5 : 0 ≤ form1234 x)
    : False := by
  unfold form1069 form1020 form1013 form892 form1116 form1234 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 287 would falsify these necessary sign disjuncts. -/
theorem conflict287 (x : Fin 35 → ℝ)
    (h0 : form1065 x < 0)
    (h1 : 0 < form524 x)
    (h2 : 0 < form175 x)
    (h3 : form62 x < 0)
    (h4 : 0 ≤ form1044 x)
    (h5 : form1644 x ≤ 0)
    : False := by
  unfold form1065 form524 form175 form62 form1044 form1644 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 288 would falsify these necessary sign disjuncts. -/
theorem conflict288 (x : Fin 35 → ℝ)
    (h0 : form1044 x < 0)
    (h1 : 0 < form689 x)
    (h2 : 0 < form687 x)
    (h3 : 0 < form515 x)
    (h4 : 0 < form238 x)
    (h5 : 0 ≤ form1052 x)
    : False := by
  unfold form1044 form689 form687 form515 form238 form1052 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 289 would falsify these necessary sign disjuncts. -/
theorem conflict289 (x : Fin 35 → ℝ)
    (h0 : form1037 x < 0)
    (h1 : 0 < form1028 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form463 x)
    (h5 : 0 < form0 x)
    : False := by
  unfold form1037 form1028 form524 form522 form463 form0 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 2 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 290 would falsify these necessary sign disjuncts. -/
theorem conflict290 (x : Fin 35 → ℝ)
    (h0 : form1024 x < 0)
    (h1 : form401 x < 0)
    (h2 : form62 x < 0)
    (h3 : 0 < form41 x)
    (h4 : 0 ≤ form1584 x)
    (h5 : form1752 x ≤ 0)
    : False := by
  unfold form1024 form401 form62 form41 form1584 form1752 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 291 would falsify these necessary sign disjuncts. -/
theorem conflict291 (x : Fin 35 → ℝ)
    (h0 : form1024 x < 0)
    (h1 : 0 < form175 x)
    (h2 : form62 x < 0)
    (h3 : 0 < form41 x)
    (h4 : 0 ≤ form1044 x)
    (h5 : form1188 x ≤ 0)
    : False := by
  unfold form1024 form175 form62 form41 form1044 form1188 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 292 would falsify these necessary sign disjuncts. -/
theorem conflict292 (x : Fin 35 → ℝ)
    (h0 : form1024 x < 0)
    (h1 : form62 x < 0)
    (h2 : 0 < form41 x)
    (h3 : form1065 x ≤ 0)
    (h4 : 0 ≤ form1292 x)
    (h5 : form1644 x ≤ 0)
    : False := by
  unfold form1024 form62 form41 form1065 form1292 form1644 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 293 would falsify these necessary sign disjuncts. -/
theorem conflict293 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : 0 < form522 x)
    (h2 : form1028 x ≤ 0)
    (h3 : form1263 x ≤ 0)
    (h4 : 0 ≤ form1313 x)
    (h5 : 0 ≤ form1658 x)
    : False := by
  unfold form1013 form522 form1028 form1263 form1313 form1658 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 294 would falsify these necessary sign disjuncts. -/
theorem conflict294 (x : Fin 35 → ℝ)
    (h0 : form944 x < 0)
    (h1 : 0 < form717 x)
    (h2 : 0 < form522 x)
    (h3 : form1060 x ≤ 0)
    (h4 : 0 ≤ form1212 x)
    (h5 : form1644 x ≤ 0)
    : False := by
  unfold form944 form717 form522 form1060 form1212 form1644 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 295 would falsify these necessary sign disjuncts. -/
theorem conflict295 (x : Fin 35 → ℝ)
    (h0 : form939 x < 0)
    (h1 : 0 < form689 x)
    (h2 : 0 < form687 x)
    (h3 : 0 < form41 x)
    (h4 : form1313 x ≤ 0)
    (h5 : 0 ≤ form1450 x)
    : False := by
  unfold form939 form689 form687 form41 form1313 form1450 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 296 would falsify these necessary sign disjuncts. -/
theorem conflict296 (x : Fin 35 → ℝ)
    (h0 : form939 x < 0)
    (h1 : 0 < form687 x)
    (h2 : form401 x < 0)
    (h3 : form112 x < 0)
    (h4 : form60 x < 0)
    (h5 : 0 ≤ form1660 x)
    : False := by
  unfold form939 form687 form401 form112 form60 form1660 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 297 would falsify these necessary sign disjuncts. -/
theorem conflict297 (x : Fin 35 → ℝ)
    (h0 : form939 x < 0)
    (h1 : 0 < form687 x)
    (h2 : 0 < form129 x)
    (h3 : 0 < form41 x)
    (h4 : form1220 x ≤ 0)
    (h5 : 0 ≤ form1521 x)
    : False := by
  unfold form939 form687 form129 form41 form1220 form1521 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 298 would falsify these necessary sign disjuncts. -/
theorem conflict298 (x : Fin 35 → ℝ)
    (h0 : form934 x < 0)
    (h1 : 0 < form893 x)
    (h2 : 0 < form823 x)
    (h3 : form808 x < 0)
    (h4 : 0 < form754 x)
    (h5 : form750 x < 0)
    : False := by
  unfold form934 form893 form823 form808 form754 form750 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 2 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 299 would falsify these necessary sign disjuncts. -/
theorem conflict299 (x : Fin 35 → ℝ)
    (h0 : form934 x < 0)
    (h1 : 0 < form893 x)
    (h2 : form808 x < 0)
    (h3 : 0 < form754 x)
    (h4 : form750 x < 0)
    (h5 : 0 ≤ form823 x)
    : False := by
  unfold form934 form893 form808 form754 form750 form823 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 2 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

#print axioms conflict299
end E827Upper.Hard34352390144
