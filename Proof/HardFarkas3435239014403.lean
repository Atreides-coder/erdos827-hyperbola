module

public import Proof.HardForms34352390144
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace E827Upper.Hard34352390144
set_option maxHeartbeats 0
set_option maxRecDepth 20000

/-- Falsifying clause 300 would falsify these necessary sign disjuncts. -/
theorem conflict300 (x : Fin 35 → ℝ)
    (h0 : 0 < form754 x)
    (h1 : form750 x < 0)
    (h2 : form740 x < 0)
    (h3 : form737 x < 0)
    (h4 : form735 x < 0)
    (h5 : form940 x ≤ 0)
    : False := by
  unfold form754 form750 form740 form737 form735 form940 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 301 would falsify these necessary sign disjuncts. -/
theorem conflict301 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form689 x)
    (h2 : 0 < form524 x)
    (h3 : form62 x < 0)
    (h4 : form1212 x ≤ 0)
    (h5 : 0 ≤ form1316 x)
    : False := by
  unfold form719 form689 form524 form62 form1212 form1316 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 302 would falsify these necessary sign disjuncts. -/
theorem conflict302 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form524 x)
    (h2 : form1212 x ≤ 0)
    (h3 : 0 ≤ form1384 x)
    (h4 : 0 ≤ form1644 x)
    (h5 : 0 ≤ form1764 x)
    : False := by
  unfold form719 form524 form1212 form1384 form1644 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 303 would falsify these necessary sign disjuncts. -/
theorem conflict303 (x : Fin 35 → ℝ)
    (h0 : 0 < form689 x)
    (h1 : 0 < form687 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form238 x)
    (h4 : form60 x < 0)
    (h5 : form1653 x ≤ 0)
    : False := by
  unfold form689 form687 form522 form238 form60 form1653 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 304 would falsify these necessary sign disjuncts. -/
theorem conflict304 (x : Fin 35 → ℝ)
    (h0 : 0 < form689 x)
    (h1 : 0 < form687 x)
    (h2 : 0 < form515 x)
    (h3 : 0 < form238 x)
    (h4 : form60 x < 0)
    (h5 : form1652 x ≤ 0)
    : False := by
  unfold form689 form687 form515 form238 form60 form1652 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 305 would falsify these necessary sign disjuncts. -/
theorem conflict305 (x : Fin 35 → ℝ)
    (h0 : 0 < form689 x)
    (h1 : 0 < form687 x)
    (h2 : 0 < form515 x)
    (h3 : 0 < form238 x)
    (h4 : form1044 x ≤ 0)
    (h5 : 0 ≤ form1052 x)
    : False := by
  unfold form689 form687 form515 form238 form1044 form1052 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 306 would falsify these necessary sign disjuncts. -/
theorem conflict306 (x : Fin 35 → ℝ)
    (h0 : 0 < form689 x)
    (h1 : 0 < form687 x)
    (h2 : 0 < form515 x)
    (h3 : 0 < form238 x)
    (h4 : form1212 x ≤ 0)
    (h5 : 0 ≤ form1452 x)
    : False := by
  unfold form689 form687 form515 form238 form1212 form1452 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 307 would falsify these necessary sign disjuncts. -/
theorem conflict307 (x : Fin 35 → ℝ)
    (h0 : 0 < form689 x)
    (h1 : 0 < form687 x)
    (h2 : form62 x < 0)
    (h3 : form60 x < 0)
    (h4 : 0 ≤ form1052 x)
    (h5 : form1124 x ≤ 0)
    : False := by
  unfold form689 form687 form62 form60 form1052 form1124 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 308 would falsify these necessary sign disjuncts. -/
theorem conflict308 (x : Fin 35 → ℝ)
    (h0 : 0 < form689 x)
    (h1 : 0 < form524 x)
    (h2 : 0 < form375 x)
    (h3 : form62 x < 0)
    (h4 : 0 < form41 x)
    (h5 : form1343 x ≤ 0)
    : False := by
  unfold form689 form524 form375 form62 form41 form1343 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 309 would falsify these necessary sign disjuncts. -/
theorem conflict309 (x : Fin 35 → ℝ)
    (h0 : 0 < form689 x)
    (h1 : 0 < form515 x)
    (h2 : form401 x < 0)
    (h3 : 0 < form238 x)
    (h4 : form112 x < 0)
    (h5 : 0 ≤ form1684 x)
    : False := by
  unfold form689 form515 form401 form238 form112 form1684 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 310 would falsify these necessary sign disjuncts. -/
theorem conflict310 (x : Fin 35 → ℝ)
    (h0 : 0 < form689 x)
    (h1 : 0 < form515 x)
    (h2 : 0 < form238 x)
    (h3 : form62 x < 0)
    (h4 : 0 ≤ form1092 x)
    (h5 : form1116 x ≤ 0)
    : False := by
  unfold form689 form515 form238 form62 form1092 form1116 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 311 would falsify these necessary sign disjuncts. -/
theorem conflict311 (x : Fin 35 → ℝ)
    (h0 : 0 < form689 x)
    (h1 : 0 < form515 x)
    (h2 : 0 < form238 x)
    (h3 : 0 ≤ form1044 x)
    (h4 : form1084 x ≤ 0)
    (h5 : form1644 x ≤ 0)
    : False := by
  unfold form689 form515 form238 form1044 form1084 form1644 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 312 would falsify these necessary sign disjuncts. -/
theorem conflict312 (x : Fin 35 → ℝ)
    (h0 : 0 < form524 x)
    (h1 : form401 x < 0)
    (h2 : form62 x < 0)
    (h3 : 0 < form41 x)
    (h4 : 0 ≤ form1584 x)
    (h5 : form1752 x ≤ 0)
    : False := by
  unfold form524 form401 form62 form41 form1584 form1752 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 313 would falsify these necessary sign disjuncts. -/
theorem conflict313 (x : Fin 35 → ℝ)
    (h0 : 0 < form515 x)
    (h1 : 0 < form238 x)
    (h2 : form112 x < 0)
    (h3 : 0 ≤ form1084 x)
    (h4 : form1116 x ≤ 0)
    (h5 : 0 ≤ form1764 x)
    : False := by
  unfold form515 form238 form112 form1084 form1116 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 314 would falsify these necessary sign disjuncts. -/
theorem conflict314 (x : Fin 35 → ℝ)
    (h0 : 0 < form463 x)
    (h1 : 0 < form129 x)
    (h2 : 0 < form41 x)
    (h3 : 0 < form39 x)
    (h4 : form1444 x ≤ 0)
    (h5 : 0 ≤ form1497 x)
    : False := by
  unfold form463 form129 form41 form39 form1444 form1497 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 315 would falsify these necessary sign disjuncts. -/
theorem conflict315 (x : Fin 35 → ℝ)
    (h0 : 0 < form463 x)
    (h1 : 0 < form129 x)
    (h2 : 0 < form41 x)
    (h3 : form1068 x ≤ 0)
    (h4 : form1159 x ≤ 0)
    (h5 : 0 ≤ form1497 x)
    : False := by
  unfold form463 form129 form41 form1068 form1159 form1497 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 316 would falsify these necessary sign disjuncts. -/
theorem conflict316 (x : Fin 35 → ℝ)
    (h0 : 0 < form463 x)
    (h1 : 0 < form129 x)
    (h2 : 0 < form40 x)
    (h3 : form1308 x ≤ 0)
    (h4 : 0 ≤ form1497 x)
    (h5 : form1752 x ≤ 0)
    : False := by
  unfold form463 form129 form40 form1308 form1497 form1752 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 317 would falsify these necessary sign disjuncts. -/
theorem conflict317 (x : Fin 35 → ℝ)
    (h0 : form94 x < 0)
    (h1 : 0 < form20 x)
    (h2 : 0 ≤ form1644 x)
    (h3 : 0 ≤ form1658 x)
    (h4 : form1713 x ≤ 0)
    (h5 : 0 ≤ form1764 x)
    : False := by
  unfold form94 form20 form1644 form1658 form1713 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 318 would falsify these necessary sign disjuncts. -/
theorem conflict318 (x : Fin 35 → ℝ)
    (h0 : form1753 x < 0)
    (h1 : 0 < form731 x)
    (h2 : form60 x < 0)
    (h3 : 0 ≤ form1052 x)
    (h4 : form1092 x ≤ 0)
    (h5 : 0 ≤ form1159 x)
    (h6 : form1502 x ≤ 0)
    : False := by
  unfold form1753 form731 form60 form1052 form1092 form1159 form1502 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 319 would falsify these necessary sign disjuncts. -/
theorem conflict319 (x : Fin 35 → ℝ)
    (h0 : form1740 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form519 x)
    (h4 : 0 < form515 x)
    (h5 : form1065 x ≤ 0)
    (h6 : 0 ≤ form1384 x)
    : False := by
  unfold form1740 form719 form524 form519 form515 form1065 form1384 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 320 would falsify these necessary sign disjuncts. -/
theorem conflict320 (x : Fin 35 → ℝ)
    (h0 : form1740 x < 0)
    (h1 : 0 < form689 x)
    (h2 : 0 < form515 x)
    (h3 : 0 < form238 x)
    (h4 : form1044 x ≤ 0)
    (h5 : 0 ≤ form1092 x)
    (h6 : 0 ≤ form1700 x)
    : False := by
  unfold form1740 form689 form515 form238 form1044 form1092 form1700 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 321 would falsify these necessary sign disjuncts. -/
theorem conflict321 (x : Fin 35 → ℝ)
    (h0 : form1740 x < 0)
    (h1 : 0 < form515 x)
    (h2 : 0 < form375 x)
    (h3 : 0 < form238 x)
    (h4 : 0 < form41 x)
    (h5 : form1167 x ≤ 0)
    (h6 : 0 ≤ form1191 x)
    : False := by
  unfold form1740 form515 form375 form238 form41 form1167 form1191 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 322 would falsify these necessary sign disjuncts. -/
theorem conflict322 (x : Fin 35 → ℝ)
    (h0 : 0 < form1606 x)
    (h1 : 0 < form689 x)
    (h2 : form401 x < 0)
    (h3 : 0 < form175 x)
    (h4 : 0 < form130 x)
    (h5 : form112 x < 0)
    (h6 : 0 ≤ form1092 x)
    : False := by
  unfold form1606 form689 form401 form175 form130 form112 form1092 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 323 would falsify these necessary sign disjuncts. -/
theorem conflict323 (x : Fin 35 → ℝ)
    (h0 : 0 < form1606 x)
    (h1 : 0 < form615 x)
    (h2 : 0 < form421 x)
    (h3 : form401 x < 0)
    (h4 : 0 < form318 x)
    (h5 : 0 < form41 x)
    (h6 : form890 x ≤ 0)
    : False := by
  unfold form1606 form615 form421 form401 form318 form41 form890 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 324 would falsify these necessary sign disjuncts. -/
theorem conflict324 (x : Fin 35 → ℝ)
    (h0 : form1584 x < 0)
    (h1 : 0 < form1066 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form221 x)
    (h4 : 0 < form130 x)
    (h5 : form112 x < 0)
    (h6 : 0 ≤ form1607 x)
    : False := by
  unfold form1584 form1066 form719 form221 form130 form112 form1607 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 325 would falsify these necessary sign disjuncts. -/
theorem conflict325 (x : Fin 35 → ℝ)
    (h0 : form1584 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form689 x)
    (h3 : 0 < form515 x)
    (h4 : 0 < form238 x)
    (h5 : form112 x < 0)
    (h6 : 0 ≤ form1631 x)
    : False := by
  unfold form1584 form719 form689 form515 form238 form112 form1631 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 326 would falsify these necessary sign disjuncts. -/
theorem conflict326 (x : Fin 35 → ℝ)
    (h0 : form1498 x < 0)
    (h1 : 0 < form734 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : form1384 x ≤ 0)
    (h6 : 0 ≤ form1442 x)
    : False := by
  unfold form1498 form734 form731 form524 form522 form1384 form1442 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 327 would falsify these necessary sign disjuncts. -/
theorem conflict327 (x : Fin 35 → ℝ)
    (h0 : form1497 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form522 x)
    (h5 : form78 x < 0)
    (h6 : 0 ≤ form1560 x)
    : False := by
  unfold form1497 form731 form729 form717 form522 form78 form1560 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 328 would falsify these necessary sign disjuncts. -/
theorem conflict328 (x : Fin 35 → ℝ)
    (h0 : form1497 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form689 x)
    (h3 : 0 < form524 x)
    (h4 : form62 x < 0)
    (h5 : 0 < form41 x)
    (h6 : 0 ≤ form1418 x)
    : False := by
  unfold form1497 form719 form689 form524 form62 form41 form1418 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 329 would falsify these necessary sign disjuncts. -/
theorem conflict329 (x : Fin 35 → ℝ)
    (h0 : form1391 x < 0)
    (h1 : 0 < form689 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form519 x)
    (h5 : 0 < form463 x)
    (h6 : form62 x < 0)
    : False := by
  unfold form1391 form689 form524 form522 form519 form463 form62 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 330 would falsify these necessary sign disjuncts. -/
theorem conflict330 (x : Fin 35 → ℝ)
    (h0 : 0 < form1296 x)
    (h1 : 0 < form717 x)
    (h2 : 0 < form515 x)
    (h3 : form402 x < 0)
    (h4 : 0 < form205 x)
    (h5 : 0 ≤ form1560 x)
    (h6 : form1644 x ≤ 0)
    : False := by
  unfold form1296 form717 form515 form402 form205 form1560 form1644 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 331 would falsify these necessary sign disjuncts. -/
theorem conflict331 (x : Fin 35 → ℝ)
    (h0 : 0 < form1246 x)
    (h1 : 0 < form1060 x)
    (h2 : 0 < form927 x)
    (h3 : 0 < form524 x)
    (h4 : form62 x < 0)
    (h5 : 0 < form41 x)
    (h6 : form1167 x ≤ 0)
    : False := by
  unfold form1246 form1060 form927 form524 form62 form41 form1167 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 332 would falsify these necessary sign disjuncts. -/
theorem conflict332 (x : Fin 35 → ℝ)
    (h0 : 0 < form1212 x)
    (h1 : form1044 x < 0)
    (h2 : form944 x < 0)
    (h3 : 0 < form717 x)
    (h4 : 0 < form522 x)
    (h5 : form1060 x ≤ 0)
    (h6 : 0 ≤ form1092 x)
    : False := by
  unfold form1212 form1044 form944 form717 form522 form1060 form1092 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 333 would falsify these necessary sign disjuncts. -/
theorem conflict333 (x : Fin 35 → ℝ)
    (h0 : 0 < form1212 x)
    (h1 : form1044 x < 0)
    (h2 : 0 < form717 x)
    (h3 : 0 < form522 x)
    (h4 : form944 x ≤ 0)
    (h5 : form1060 x ≤ 0)
    (h6 : 0 ≤ form1092 x)
    : False := by
  unfold form1212 form1044 form717 form522 form944 form1060 form1092 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 334 would falsify these necessary sign disjuncts. -/
theorem conflict334 (x : Fin 35 → ℝ)
    (h0 : form1199 x < 0)
    (h1 : 0 < form687 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form519 x)
    (h5 : 0 < form463 x)
    (h6 : form60 x < 0)
    : False := by
  unfold form1199 form687 form524 form522 form519 form463 form60 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 335 would falsify these necessary sign disjuncts. -/
theorem conflict335 (x : Fin 35 → ℝ)
    (h0 : form1194 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form689 x)
    (h3 : 0 < form515 x)
    (h4 : 0 < form238 x)
    (h5 : 0 ≤ form1297 x)
    (h6 : form1740 x ≤ 0)
    : False := by
  unfold form1194 form719 form689 form515 form238 form1297 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 336 would falsify these necessary sign disjuncts. -/
theorem conflict336 (x : Fin 35 → ℝ)
    (h0 : 0 < form1153 x)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : 0 < form731 x)
    (h4 : form401 x < 0)
    (h5 : 0 < form41 x)
    (h6 : 0 ≤ form1194 x)
    : False := by
  unfold form1153 form1020 form1013 form731 form401 form41 form1194 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 337 would falsify these necessary sign disjuncts. -/
theorem conflict337 (x : Fin 35 → ℝ)
    (h0 : 0 < form1101 x)
    (h1 : 0 < form719 x)
    (h2 : 0 < form41 x)
    (h3 : form890 x ≤ 0)
    (h4 : form1092 x ≤ 0)
    (h5 : 0 ≤ form1384 x)
    (h6 : 0 ≤ form1764 x)
    : False := by
  unfold form1101 form719 form41 form890 form1092 form1384 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 338 would falsify these necessary sign disjuncts. -/
theorem conflict338 (x : Fin 35 → ℝ)
    (h0 : 0 < form1101 x)
    (h1 : 0 < form522 x)
    (h2 : 0 < form463 x)
    (h3 : 0 < form90 x)
    (h4 : 0 < form41 x)
    (h5 : form890 x ≤ 0)
    (h6 : form1036 x ≤ 0)
    : False := by
  unfold form1101 form522 form463 form90 form41 form890 form1036 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 339 would falsify these necessary sign disjuncts. -/
theorem conflict339 (x : Fin 35 → ℝ)
    (h0 : 0 < form1101 x)
    (h1 : 0 < form522 x)
    (h2 : 0 < form463 x)
    (h3 : 0 < form41 x)
    (h4 : form890 x ≤ 0)
    (h5 : form1124 x ≤ 0)
    (h6 : 0 ≤ form1764 x)
    : False := by
  unfold form1101 form522 form463 form41 form890 form1124 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 340 would falsify these necessary sign disjuncts. -/
theorem conflict340 (x : Fin 35 → ℝ)
    (h0 : 0 < form1084 x)
    (h1 : 0 < form522 x)
    (h2 : 0 < form519 x)
    (h3 : 0 < form463 x)
    (h4 : 0 < form375 x)
    (h5 : form1124 x ≤ 0)
    (h6 : form1574 x ≤ 0)
    : False := by
  unfold form1084 form522 form519 form463 form375 form1124 form1574 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 341 would falsify these necessary sign disjuncts. -/
theorem conflict341 (x : Fin 35 → ℝ)
    (h0 : form1065 x < 0)
    (h1 : 0 < form524 x)
    (h2 : form62 x < 0)
    (h3 : 0 < form41 x)
    (h4 : 0 ≤ form1066 x)
    (h5 : form1167 x ≤ 0)
    (h6 : 0 ≤ form1271 x)
    : False := by
  unfold form1065 form524 form62 form41 form1066 form1167 form1271 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 342 would falsify these necessary sign disjuncts. -/
theorem conflict342 (x : Fin 35 → ℝ)
    (h0 : 0 < form1060 x)
    (h1 : 0 < form689 x)
    (h2 : 0 < form524 x)
    (h3 : form62 x < 0)
    (h4 : 0 < form41 x)
    (h5 : form1167 x ≤ 0)
    (h6 : 0 ≤ form1486 x)
    : False := by
  unfold form1060 form689 form524 form62 form41 form1167 form1486 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 343 would falsify these necessary sign disjuncts. -/
theorem conflict343 (x : Fin 35 → ℝ)
    (h0 : form1057 x < 0)
    (h1 : 0 < form524 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form519 x)
    (h4 : 0 < form515 x)
    (h5 : 0 < form463 x)
    (h6 : form112 x < 0)
    : False := by
  unfold form1057 form524 form522 form519 form515 form463 form112 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 344 would falsify these necessary sign disjuncts. -/
theorem conflict344 (x : Fin 35 → ℝ)
    (h0 : 0 < form1029 x)
    (h1 : form1020 x < 0)
    (h2 : 0 < form463 x)
    (h3 : 0 < form140 x)
    (h4 : 0 < form41 x)
    (h5 : 0 < form18 x)
    (h6 : form1036 x ≤ 0)
    : False := by
  unfold form1029 form1020 form463 form140 form41 form18 form1036 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 2 * h5 + 2 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 345 would falsify these necessary sign disjuncts. -/
theorem conflict345 (x : Fin 35 → ℝ)
    (h0 : 0 < form1029 x)
    (h1 : 0 < form515 x)
    (h2 : 0 < form510 x)
    (h3 : form112 x < 0)
    (h4 : form1028 x ≤ 0)
    (h5 : form1065 x ≤ 0)
    (h6 : 0 ≤ form1468 x)
    : False := by
  unfold form1029 form515 form510 form112 form1028 form1065 form1468 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 346 would falsify these necessary sign disjuncts. -/
theorem conflict346 (x : Fin 35 → ℝ)
    (h0 : 0 < form1028 x)
    (h1 : form1020 x < 0)
    (h2 : 0 < form522 x)
    (h3 : 0 < form519 x)
    (h4 : 0 < form515 x)
    (h5 : 0 < form463 x)
    (h6 : form1108 x ≤ 0)
    : False := by
  unfold form1028 form1020 form522 form519 form515 form463 form1108 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 347 would falsify these necessary sign disjuncts. -/
theorem conflict347 (x : Fin 35 → ℝ)
    (h0 : form1024 x < 0)
    (h1 : 0 < form175 x)
    (h2 : form62 x < 0)
    (h3 : 0 < form41 x)
    (h4 : 0 ≤ form1044 x)
    (h5 : form1065 x ≤ 0)
    (h6 : form1644 x ≤ 0)
    : False := by
  unfold form1024 form175 form62 form41 form1044 form1065 form1644 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 348 would falsify these necessary sign disjuncts. -/
theorem conflict348 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form41 x)
    (h4 : form1212 x ≤ 0)
    (h5 : 0 ≤ form1474 x)
    (h6 : 0 ≤ form1644 x)
    : False := by
  unfold form1020 form1013 form719 form41 form1212 form1474 form1644 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 349 would falsify these necessary sign disjuncts. -/
theorem conflict349 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form175 x)
    (h3 : form62 x < 0)
    (h4 : 0 < form41 x)
    (h5 : 0 ≤ form1044 x)
    (h6 : form1188 x ≤ 0)
    : False := by
  unfold form1020 form1013 form175 form62 form41 form1044 form1188 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 350 would falsify these necessary sign disjuncts. -/
theorem conflict350 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : 0 < form522 x)
    (h2 : 0 < form129 x)
    (h3 : 0 < form41 x)
    (h4 : form1028 x ≤ 0)
    (h5 : form1159 x ≤ 0)
    (h6 : 0 ≤ form1521 x)
    : False := by
  unfold form1013 form522 form129 form41 form1028 form1159 form1521 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 351 would falsify these necessary sign disjuncts. -/
theorem conflict351 (x : Fin 35 → ℝ)
    (h0 : form952 x < 0)
    (h1 : 0 < form463 x)
    (h2 : 0 < form129 x)
    (h3 : form112 x < 0)
    (h4 : form1100 x ≤ 0)
    (h5 : form1167 x ≤ 0)
    (h6 : 0 ≤ form1497 x)
    : False := by
  unfold form952 form463 form129 form112 form1100 form1167 form1497 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 352 would falsify these necessary sign disjuncts. -/
theorem conflict352 (x : Fin 35 → ℝ)
    (h0 : form939 x < 0)
    (h1 : 0 < form687 x)
    (h2 : 0 < form463 x)
    (h3 : 0 < form129 x)
    (h4 : 0 < form41 x)
    (h5 : form1220 x ≤ 0)
    (h6 : 0 ≤ form1497 x)
    : False := by
  unfold form939 form687 form463 form129 form41 form1220 form1497 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 353 would falsify these necessary sign disjuncts. -/
theorem conflict353 (x : Fin 35 → ℝ)
    (h0 : form939 x < 0)
    (h1 : 0 < form687 x)
    (h2 : 0 < form463 x)
    (h3 : 0 < form129 x)
    (h4 : form1100 x ≤ 0)
    (h5 : form1422 x ≤ 0)
    (h6 : 0 ≤ form1497 x)
    : False := by
  unfold form939 form687 form463 form129 form1100 form1422 form1497 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 354 would falsify these necessary sign disjuncts. -/
theorem conflict354 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form717 x)
    (h3 : 0 < form687 x)
    (h4 : form60 x < 0)
    (h5 : form1521 x ≤ 0)
    (h6 : 0 ≤ form1584 x)
    : False := by
  unfold form731 form729 form717 form687 form60 form1521 form1584 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 355 would falsify these necessary sign disjuncts. -/
theorem conflict355 (x : Fin 35 → ℝ)
    (h0 : 0 < form729 x)
    (h1 : 0 < form717 x)
    (h2 : 0 < form687 x)
    (h3 : 0 < form522 x)
    (h4 : form60 x < 0)
    (h5 : form890 x ≤ 0)
    (h6 : 0 ≤ form905 x)
    : False := by
  unfold form729 form717 form687 form522 form60 form890 form905 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 356 would falsify these necessary sign disjuncts. -/
theorem conflict356 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form689 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form463 x)
    (h5 : form62 x < 0)
    (h6 : form1392 x ≤ 0)
    : False := by
  unfold form719 form689 form524 form522 form463 form62 form1392 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 357 would falsify these necessary sign disjuncts. -/
theorem conflict357 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form689 x)
    (h2 : 0 < form524 x)
    (h3 : form62 x < 0)
    (h4 : 0 ≤ form1044 x)
    (h5 : form1212 x ≤ 0)
    (h6 : 0 ≤ form1693 x)
    : False := by
  unfold form719 form689 form524 form62 form1044 form1212 form1693 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 358 would falsify these necessary sign disjuncts. -/
theorem conflict358 (x : Fin 35 → ℝ)
    (h0 : 0 < form689 x)
    (h1 : 0 < form687 x)
    (h2 : 0 < form515 x)
    (h3 : 0 < form238 x)
    (h4 : form62 x < 0)
    (h5 : form60 x < 0)
    (h6 : form1708 x ≤ 0)
    : False := by
  unfold form689 form687 form515 form238 form62 form60 form1708 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 359 would falsify these necessary sign disjuncts. -/
theorem conflict359 (x : Fin 35 → ℝ)
    (h0 : 0 < form689 x)
    (h1 : 0 < form687 x)
    (h2 : 0 < form515 x)
    (h3 : 0 < form238 x)
    (h4 : 0 ≤ form1052 x)
    (h5 : form1084 x ≤ 0)
    (h6 : form1644 x ≤ 0)
    : False := by
  unfold form689 form687 form515 form238 form1052 form1084 form1644 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 2 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 360 would falsify these necessary sign disjuncts. -/
theorem conflict360 (x : Fin 35 → ℝ)
    (h0 : 0 < form689 x)
    (h1 : 0 < form687 x)
    (h2 : 0 < form515 x)
    (h3 : 0 < form238 x)
    (h4 : 0 ≤ form1052 x)
    (h5 : form1092 x ≤ 0)
    (h6 : form1644 x ≤ 0)
    : False := by
  unfold form689 form687 form515 form238 form1052 form1092 form1644 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 361 would falsify these necessary sign disjuncts. -/
theorem conflict361 (x : Fin 35 → ℝ)
    (h0 : 0 < form689 x)
    (h1 : 0 < form687 x)
    (h2 : 0 < form515 x)
    (h3 : 0 < form238 x)
    (h4 : form1228 x ≤ 0)
    (h5 : 0 ≤ form1452 x)
    (h6 : form1644 x ≤ 0)
    : False := by
  unfold form689 form687 form515 form238 form1228 form1452 form1644 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 2 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 362 would falsify these necessary sign disjuncts. -/
theorem conflict362 (x : Fin 35 → ℝ)
    (h0 : 0 < form689 x)
    (h1 : 0 < form524 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form519 x)
    (h4 : 0 < form463 x)
    (h5 : form62 x < 0)
    (h6 : form1391 x ≤ 0)
    : False := by
  unfold form689 form524 form522 form519 form463 form62 form1391 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 363 would falsify these necessary sign disjuncts. -/
theorem conflict363 (x : Fin 35 → ℝ)
    (h0 : 0 < form689 x)
    (h1 : 0 < form524 x)
    (h2 : 0 < form375 x)
    (h3 : 0 < form238 x)
    (h4 : form62 x < 0)
    (h5 : 0 < form41 x)
    (h6 : form1558 x ≤ 0)
    : False := by
  unfold form689 form524 form375 form238 form62 form41 form1558 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 364 would falsify these necessary sign disjuncts. -/
theorem conflict364 (x : Fin 35 → ℝ)
    (h0 : 0 < form689 x)
    (h1 : 0 < form515 x)
    (h2 : 0 < form375 x)
    (h3 : 0 < form238 x)
    (h4 : 0 < form175 x)
    (h5 : 0 ≤ form1092 x)
    (h6 : form1574 x ≤ 0)
    : False := by
  unfold form689 form515 form375 form238 form175 form1092 form1574 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 365 would falsify these necessary sign disjuncts. -/
theorem conflict365 (x : Fin 35 → ℝ)
    (h0 : 0 < form689 x)
    (h1 : 0 < form515 x)
    (h2 : 0 < form238 x)
    (h3 : 0 < form126 x)
    (h4 : form62 x < 0)
    (h5 : 0 ≤ form1092 x)
    (h6 : form1108 x ≤ 0)
    : False := by
  unfold form689 form515 form238 form126 form62 form1092 form1108 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 366 would falsify these necessary sign disjuncts. -/
theorem conflict366 (x : Fin 35 → ℝ)
    (h0 : 0 < form689 x)
    (h1 : 0 < form515 x)
    (h2 : 0 < form238 x)
    (h3 : form1044 x ≤ 0)
    (h4 : 0 ≤ form1092 x)
    (h5 : 0 ≤ form1700 x)
    (h6 : form1740 x ≤ 0)
    : False := by
  unfold form689 form515 form238 form1044 form1092 form1700 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 367 would falsify these necessary sign disjuncts. -/
theorem conflict367 (x : Fin 35 → ℝ)
    (h0 : 0 < form689 x)
    (h1 : 0 < form515 x)
    (h2 : 0 < form238 x)
    (h3 : form1084 x ≤ 0)
    (h4 : 0 ≤ form1124 x)
    (h5 : form1644 x ≤ 0)
    (h6 : 0 ≤ form1700 x)
    : False := by
  unfold form689 form515 form238 form1084 form1124 form1644 form1700 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 368 would falsify these necessary sign disjuncts. -/
theorem conflict368 (x : Fin 35 → ℝ)
    (h0 : 0 < form687 x)
    (h1 : 0 < form524 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form519 x)
    (h4 : 0 < form463 x)
    (h5 : form60 x < 0)
    (h6 : form1199 x ≤ 0)
    : False := by
  unfold form687 form524 form522 form519 form463 form60 form1199 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 369 would falsify these necessary sign disjuncts. -/
theorem conflict369 (x : Fin 35 → ℝ)
    (h0 : 0 < form524 x)
    (h1 : 0 < form522 x)
    (h2 : 0 < form519 x)
    (h3 : 0 < form515 x)
    (h4 : 0 < form463 x)
    (h5 : form112 x < 0)
    (h6 : form1057 x ≤ 0)
    : False := by
  unfold form524 form522 form519 form515 form463 form112 form1057 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 370 would falsify these necessary sign disjuncts. -/
theorem conflict370 (x : Fin 35 → ℝ)
    (h0 : 0 < form524 x)
    (h1 : 0 < form522 x)
    (h2 : 0 < form519 x)
    (h3 : 0 < form515 x)
    (h4 : 0 < form463 x)
    (h5 : form62 x < 0)
    (h6 : form1388 x ≤ 0)
    : False := by
  unfold form524 form522 form519 form515 form463 form62 form1388 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 371 would falsify these necessary sign disjuncts. -/
theorem conflict371 (x : Fin 35 → ℝ)
    (h0 : 0 < form524 x)
    (h1 : 0 < form522 x)
    (h2 : 0 < form519 x)
    (h3 : 0 < form515 x)
    (h4 : 0 < form463 x)
    (h5 : form60 x < 0)
    (h6 : form1196 x ≤ 0)
    : False := by
  unfold form524 form522 form519 form515 form463 form60 form1196 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 372 would falsify these necessary sign disjuncts. -/
theorem conflict372 (x : Fin 35 → ℝ)
    (h0 : 0 < form522 x)
    (h1 : 0 < form519 x)
    (h2 : 0 < form515 x)
    (h3 : form112 x < 0)
    (h4 : form60 x < 0)
    (h5 : form1060 x ≤ 0)
    (h6 : 0 ≤ form1452 x)
    : False := by
  unfold form522 form519 form515 form112 form60 form1060 form1452 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 373 would falsify these necessary sign disjuncts. -/
theorem conflict373 (x : Fin 35 → ℝ)
    (h0 : 0 < form522 x)
    (h1 : 0 < form463 x)
    (h2 : 0 < form236 x)
    (h3 : 0 < form41 x)
    (h4 : form890 x ≤ 0)
    (h5 : form1066 x ≤ 0)
    (h6 : 0 ≤ form1764 x)
    : False := by
  unfold form522 form463 form236 form41 form890 form1066 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 374 would falsify these necessary sign disjuncts. -/
theorem conflict374 (x : Fin 35 → ℝ)
    (h0 : 0 < form515 x)
    (h1 : 0 < form238 x)
    (h2 : 0 < form126 x)
    (h3 : 0 < form41 x)
    (h4 : 0 < form39 x)
    (h5 : form1036 x ≤ 0)
    (h6 : 0 ≤ form1124 x)
    : False := by
  unfold form515 form238 form126 form41 form39 form1036 form1124 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 375 would falsify these necessary sign disjuncts. -/
theorem conflict375 (x : Fin 35 → ℝ)
    (h0 : 0 < form515 x)
    (h1 : 0 < form238 x)
    (h2 : 0 < form39 x)
    (h3 : form1344 x ≤ 0)
    (h4 : 0 ≤ form1497 x)
    (h5 : form1644 x ≤ 0)
    (h6 : form1658 x ≤ 0)
    : False := by
  unfold form515 form238 form39 form1344 form1497 form1644 form1658 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 376 would falsify these necessary sign disjuncts. -/
theorem conflict376 (x : Fin 35 → ℝ)
    (h0 : 0 < form463 x)
    (h1 : 0 < form129 x)
    (h2 : form112 x < 0)
    (h3 : form952 x ≤ 0)
    (h4 : form1100 x ≤ 0)
    (h5 : form1167 x ≤ 0)
    (h6 : 0 ≤ form1497 x)
    : False := by
  unfold form463 form129 form112 form952 form1100 form1167 form1497 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 377 would falsify these necessary sign disjuncts. -/
theorem conflict377 (x : Fin 35 → ℝ)
    (h0 : 0 < form463 x)
    (h1 : 0 < form129 x)
    (h2 : 0 < form41 x)
    (h3 : 0 < form39 x)
    (h4 : 0 < form36 x)
    (h5 : form1183 x ≤ 0)
    (h6 : 0 ≤ form1497 x)
    : False := by
  unfold form463 form129 form41 form39 form36 form1183 form1497 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 378 would falsify these necessary sign disjuncts. -/
theorem conflict378 (x : Fin 35 → ℝ)
    (h0 : 0 < form1764 x)
    (h1 : 0 < form1295 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form515 x)
    (h5 : 0 < form463 x)
    (h6 : form1060 x ≤ 0)
    (h7 : form1212 x ≤ 0)
    : False := by
  unfold form1764 form1295 form524 form522 form515 form463 form1060 form1212 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 379 would falsify these necessary sign disjuncts. -/
theorem conflict379 (x : Fin 35 → ℝ)
    (h0 : form1753 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form689 x)
    (h3 : 0 < form515 x)
    (h4 : 0 < form238 x)
    (h5 : form1212 x ≤ 0)
    (h6 : 0 ≤ form1452 x)
    (h7 : 0 ≤ form1752 x)
    : False := by
  unfold form1753 form731 form689 form515 form238 form1212 form1452 form1752 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 380 would falsify these necessary sign disjuncts. -/
theorem conflict380 (x : Fin 35 → ℝ)
    (h0 : form1740 x < 0)
    (h1 : 0 < form620 x)
    (h2 : 0 < form615 x)
    (h3 : 0 < form515 x)
    (h4 : 0 < form41 x)
    (h5 : form890 x ≤ 0)
    (h6 : 0 ≤ form1550 x)
    (h7 : 0 ≤ form1757 x)
    : False := by
  unfold form1740 form620 form615 form515 form41 form890 form1550 form1757 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 381 would falsify these necessary sign disjuncts. -/
theorem conflict381 (x : Fin 35 → ℝ)
    (h0 : form1709 x < 0)
    (h1 : 0 < form689 x)
    (h2 : 0 < form687 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form238 x)
    (h6 : form62 x < 0)
    (h7 : form60 x < 0)
    : False := by
  unfold form1709 form689 form687 form524 form522 form238 form62 form60 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 382 would falsify these necessary sign disjuncts. -/
theorem conflict382 (x : Fin 35 → ℝ)
    (h0 : form1700 x < 0)
    (h1 : 0 < form1295 x)
    (h2 : form1020 x < 0)
    (h3 : 0 < form1013 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form41 x)
    (h7 : form1060 x ≤ 0)
    : False := by
  unfold form1700 form1295 form1020 form1013 form522 form515 form41 form1060 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 383 would falsify these necessary sign disjuncts. -/
theorem conflict383 (x : Fin 35 → ℝ)
    (h0 : form1700 x < 0)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form515 x)
    (h5 : 0 < form41 x)
    (h6 : form1060 x ≤ 0)
    (h7 : 0 ≤ form1295 x)
    : False := by
  unfold form1700 form1020 form1013 form522 form515 form41 form1060 form1295 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 384 would falsify these necessary sign disjuncts. -/
theorem conflict384 (x : Fin 35 → ℝ)
    (h0 : form1637 x < 0)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form689 x)
    (h5 : 0 < form41 x)
    (h6 : form1084 x ≤ 0)
    (h7 : 0 ≤ form1234 x)
    : False := by
  unfold form1637 form1020 form1013 form719 form689 form41 form1084 form1234 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 385 would falsify these necessary sign disjuncts. -/
theorem conflict385 (x : Fin 35 → ℝ)
    (h0 : 0 < form1635 x)
    (h1 : form763 x < 0)
    (h2 : 0 < form754 x)
    (h3 : form750 x < 0)
    (h4 : form740 x < 0)
    (h5 : form739 x < 0)
    (h6 : form737 x < 0)
    (h7 : form735 x < 0)
    : False := by
  unfold form1635 form763 form754 form750 form740 form739 form737 form735 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 386 would falsify these necessary sign disjuncts. -/
theorem conflict386 (x : Fin 35 → ℝ)
    (h0 : 0 < form1611 x)
    (h1 : form763 x < 0)
    (h2 : 0 < form754 x)
    (h3 : form750 x < 0)
    (h4 : form740 x < 0)
    (h5 : form739 x < 0)
    (h6 : form737 x < 0)
    (h7 : form735 x < 0)
    : False := by
  unfold form1611 form763 form754 form750 form740 form739 form737 form735 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 387 would falsify these necessary sign disjuncts. -/
theorem conflict387 (x : Fin 35 → ℝ)
    (h0 : form1557 x < 0)
    (h1 : 0 < form689 x)
    (h2 : 0 < form620 x)
    (h3 : 0 < form615 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form375 x)
    (h6 : 0 < form238 x)
    (h7 : form62 x < 0)
    : False := by
  unfold form1557 form689 form620 form615 form524 form375 form238 form62 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 388 would falsify these necessary sign disjuncts. -/
theorem conflict388 (x : Fin 35 → ℝ)
    (h0 : form1497 x < 0)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form689 x)
    (h5 : form62 x < 0)
    (h6 : 0 < form41 x)
    (h7 : 0 ≤ form1418 x)
    : False := by
  unfold form1497 form1020 form1013 form719 form689 form62 form41 form1418 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 2 * h4 + 2 * h5 + 2 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 389 would falsify these necessary sign disjuncts. -/
theorem conflict389 (x : Fin 35 → ℝ)
    (h0 : form1497 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form687 x)
    (h5 : 0 < form522 x)
    (h6 : form60 x < 0)
    (h7 : 0 ≤ form1560 x)
    : False := by
  unfold form1497 form731 form729 form717 form687 form522 form60 form1560 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 390 would falsify these necessary sign disjuncts. -/
theorem conflict390 (x : Fin 35 → ℝ)
    (h0 : 0 < form1416 x)
    (h1 : form939 x < 0)
    (h2 : form807 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 ≤ form1194 x)
    : False := by
  unfold form1416 form939 form807 form731 form729 form524 form522 form1194 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 391 would falsify these necessary sign disjuncts. -/
theorem conflict391 (x : Fin 35 → ℝ)
    (h0 : 0 < form1383 x)
    (h1 : 0 < form1029 x)
    (h2 : 0 < form515 x)
    (h3 : 0 < form510 x)
    (h4 : form112 x < 0)
    (h5 : form1028 x ≤ 0)
    (h6 : form1065 x ≤ 0)
    (h7 : 0 ≤ form1765 x)
    : False := by
  unfold form1383 form1029 form515 form510 form112 form1028 form1065 form1765 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 392 would falsify these necessary sign disjuncts. -/
theorem conflict392 (x : Fin 35 → ℝ)
    (h0 : 0 < form1296 x)
    (h1 : 0 < form1013 x)
    (h2 : form807 x < 0)
    (h3 : 0 < form717 x)
    (h4 : 0 < form687 x)
    (h5 : 0 < form522 x)
    (h6 : form60 x < 0)
    (h7 : 0 ≤ form1344 x)
    : False := by
  unfold form1296 form1013 form807 form717 form687 form522 form60 form1344 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 2 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 393 would falsify these necessary sign disjuncts. -/
theorem conflict393 (x : Fin 35 → ℝ)
    (h0 : form1253 x < 0)
    (h1 : 0 < form620 x)
    (h2 : 0 < form615 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form375 x)
    (h6 : form62 x < 0)
    (h7 : form60 x < 0)
    : False := by
  unfold form1253 form620 form615 form524 form522 form375 form62 form60 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 394 would falsify these necessary sign disjuncts. -/
theorem conflict394 (x : Fin 35 → ℝ)
    (h0 : form1234 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form687 x)
    (h5 : 0 < form522 x)
    (h6 : form60 x < 0)
    (h7 : 0 ≤ form1218 x)
    : False := by
  unfold form1234 form731 form729 form717 form687 form522 form60 form1218 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 395 would falsify these necessary sign disjuncts. -/
theorem conflict395 (x : Fin 35 → ℝ)
    (h0 : form1209 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form689 x)
    (h4 : 0 < form524 x)
    (h5 : form62 x < 0)
    (h6 : 0 < form41 x)
    (h7 : 0 ≤ form1313 x)
    : False := by
  unfold form1209 form731 form719 form689 form524 form62 form41 form1313 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 396 would falsify these necessary sign disjuncts. -/
theorem conflict396 (x : Fin 35 → ℝ)
    (h0 : form1149 x < 0)
    (h1 : 0 < form620 x)
    (h2 : 0 < form615 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form375 x)
    (h5 : form62 x < 0)
    (h6 : form60 x < 0)
    (h7 : 0 < form41 x)
    : False := by
  unfold form1149 form620 form615 form522 form375 form62 form60 form41 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 397 would falsify these necessary sign disjuncts. -/
theorem conflict397 (x : Fin 35 → ℝ)
    (h0 : 0 < form1101 x)
    (h1 : form1064 x < 0)
    (h2 : 0 < form522 x)
    (h3 : 0 < form463 x)
    (h4 : 0 < form41 x)
    (h5 : form890 x ≤ 0)
    (h6 : 0 ≤ form1005 x)
    (h7 : 0 ≤ form1764 x)
    : False := by
  unfold form1101 form1064 form522 form463 form41 form890 form1005 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 398 would falsify these necessary sign disjuncts. -/
theorem conflict398 (x : Fin 35 → ℝ)
    (h0 : 0 < form1100 x)
    (h1 : form1037 x < 0)
    (h2 : 0 < form522 x)
    (h3 : 0 < form463 x)
    (h4 : 0 < form41 x)
    (h5 : 0 < form39 x)
    (h6 : 0 < form19 x)
    (h7 : 0 < form0 x)
    : False := by
  unfold form1100 form1037 form522 form463 form41 form39 form19 form0 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 2 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 399 would falsify these necessary sign disjuncts. -/
theorem conflict399 (x : Fin 35 → ℝ)
    (h0 : form1096 x < 0)
    (h1 : 0 < form524 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form519 x)
    (h4 : 0 < form515 x)
    (h5 : 0 < form463 x)
    (h6 : form112 x < 0)
    (h7 : form60 x < 0)
    : False := by
  unfold form1096 form524 form522 form519 form515 form463 form112 form60 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

#print axioms conflict399
end E827Upper.Hard34352390144
