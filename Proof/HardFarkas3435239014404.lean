module

public import Proof.HardForms34352390144
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace E827Upper.Hard34352390144
set_option maxHeartbeats 0
set_option maxRecDepth 20000

/-- Falsifying clause 400 would falsify these necessary sign disjuncts. -/
theorem conflict400 (x : Fin 35 → ℝ)
    (h0 : 0 < form1069 x)
    (h1 : form1020 x < 0)
    (h2 : 0 < form463 x)
    (h3 : 0 < form41 x)
    (h4 : 0 < form39 x)
    (h5 : form890 x ≤ 0)
    (h6 : form1124 x ≤ 0)
    (h7 : 0 ≤ form1764 x)
    : False := by
  unfold form1069 form1020 form463 form41 form39 form890 form1124 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 401 would falsify these necessary sign disjuncts. -/
theorem conflict401 (x : Fin 35 → ℝ)
    (h0 : 0 < form1065 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form717 x)
    (h3 : 0 < form522 x)
    (h4 : form60 x < 0)
    (h5 : form890 x ≤ 0)
    (h6 : 0 ≤ form905 x)
    (h7 : form1060 x ≤ 0)
    : False := by
  unfold form1065 form729 form717 form522 form60 form890 form905 form1060 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 402 would falsify these necessary sign disjuncts. -/
theorem conflict402 (x : Fin 35 → ℝ)
    (h0 : form1065 x < 0)
    (h1 : 0 < form524 x)
    (h2 : 0 < form375 x)
    (h3 : form62 x < 0)
    (h4 : 0 < form41 x)
    (h5 : 0 ≤ form1066 x)
    (h6 : form1167 x ≤ 0)
    (h7 : 0 ≤ form1295 x)
    : False := by
  unfold form1065 form524 form375 form62 form41 form1066 form1167 form1295 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 403 would falsify these necessary sign disjuncts. -/
theorem conflict403 (x : Fin 35 → ℝ)
    (h0 : 0 < form1060 x)
    (h1 : 0 < form689 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form375 x)
    (h4 : form62 x < 0)
    (h5 : 0 < form41 x)
    (h6 : form1167 x ≤ 0)
    (h7 : 0 ≤ form1701 x)
    : False := by
  unfold form1060 form689 form524 form375 form62 form41 form1167 form1701 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 404 would falsify these necessary sign disjuncts. -/
theorem conflict404 (x : Fin 35 → ℝ)
    (h0 : form1060 x < 0)
    (h1 : form1024 x < 0)
    (h2 : 0 < form522 x)
    (h3 : 0 < form175 x)
    (h4 : form62 x < 0)
    (h5 : form60 x < 0)
    (h6 : 0 < form41 x)
    (h7 : 0 ≤ form1052 x)
    : False := by
  unfold form1060 form1024 form522 form175 form62 form60 form41 form1052 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 405 would falsify these necessary sign disjuncts. -/
theorem conflict405 (x : Fin 35 → ℝ)
    (h0 : form1037 x < 0)
    (h1 : 0 < form1028 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form510 x)
    (h5 : 0 < form504 x)
    (h6 : form62 x < 0)
    (h7 : 0 ≤ form1380 x)
    : False := by
  unfold form1037 form1028 form524 form522 form510 form504 form62 form1380 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 406 would falsify these necessary sign disjuncts. -/
theorem conflict406 (x : Fin 35 → ℝ)
    (h0 : 0 < form1029 x)
    (h1 : form1020 x < 0)
    (h2 : 0 < form522 x)
    (h3 : 0 < form463 x)
    (h4 : 0 < form41 x)
    (h5 : form890 x ≤ 0)
    (h6 : form1124 x ≤ 0)
    (h7 : 0 ≤ form1764 x)
    : False := by
  unfold form1029 form1020 form522 form463 form41 form890 form1124 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 407 would falsify these necessary sign disjuncts. -/
theorem conflict407 (x : Fin 35 → ℝ)
    (h0 : 0 < form1029 x)
    (h1 : form1020 x < 0)
    (h2 : 0 < form421 x)
    (h3 : 0 < form175 x)
    (h4 : 0 < form41 x)
    (h5 : form890 x ≤ 0)
    (h6 : form1066 x ≤ 0)
    (h7 : 0 ≤ form1764 x)
    : False := by
  unfold form1029 form1020 form421 form175 form41 form890 form1066 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 408 would falsify these necessary sign disjuncts. -/
theorem conflict408 (x : Fin 35 → ℝ)
    (h0 : 0 < form1028 x)
    (h1 : form1020 x < 0)
    (h2 : 0 < form522 x)
    (h3 : 0 < form519 x)
    (h4 : 0 < form515 x)
    (h5 : 0 < form463 x)
    (h6 : 0 < form41 x)
    (h7 : form1076 x ≤ 0)
    : False := by
  unfold form1028 form1020 form522 form519 form515 form463 form41 form1076 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 409 would falsify these necessary sign disjuncts. -/
theorem conflict409 (x : Fin 35 → ℝ)
    (h0 : form1024 x < 0)
    (h1 : 0 < form522 x)
    (h2 : 0 < form519 x)
    (h3 : 0 < form175 x)
    (h4 : 0 < form41 x)
    (h5 : 0 ≤ form1234 x)
    (h6 : form1384 x ≤ 0)
    (h7 : form1636 x ≤ 0)
    : False := by
  unfold form1024 form522 form519 form175 form41 form1234 form1384 form1636 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 410 would falsify these necessary sign disjuncts. -/
theorem conflict410 (x : Fin 35 → ℝ)
    (h0 : form1024 x < 0)
    (h1 : 0 < form522 x)
    (h2 : 0 < form463 x)
    (h3 : form401 x < 0)
    (h4 : form62 x < 0)
    (h5 : 0 < form41 x)
    (h6 : 0 ≤ form1560 x)
    (h7 : form1752 x ≤ 0)
    : False := by
  unfold form1024 form522 form463 form401 form62 form41 form1560 form1752 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 411 would falsify these necessary sign disjuncts. -/
theorem conflict411 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form689 x)
    (h4 : form62 x < 0)
    (h5 : 0 < form41 x)
    (h6 : form1212 x ≤ 0)
    (h7 : 0 ≤ form1316 x)
    : False := by
  unfold form1020 form1013 form719 form689 form62 form41 form1212 form1316 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 412 would falsify these necessary sign disjuncts. -/
theorem conflict412 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form515 x)
    (h3 : 0 < form41 x)
    (h4 : form1271 x ≤ 0)
    (h5 : 0 ≤ form1295 x)
    (h6 : 0 ≤ form1550 x)
    (h7 : form1740 x ≤ 0)
    : False := by
  unfold form1020 form1013 form515 form41 form1271 form1295 form1550 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 413 would falsify these necessary sign disjuncts. -/
theorem conflict413 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : form401 x < 0)
    (h2 : form62 x < 0)
    (h3 : form60 x < 0)
    (h4 : 0 < form41 x)
    (h5 : 0 < form39 x)
    (h6 : 0 ≤ form1442 x)
    (h7 : form1658 x ≤ 0)
    : False := by
  unfold form1020 form401 form62 form60 form41 form39 form1442 form1658 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 2 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 414 would falsify these necessary sign disjuncts. -/
theorem conflict414 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : form939 x < 0)
    (h2 : form807 x < 0)
    (h3 : 0 < form687 x)
    (h4 : 0 < form522 x)
    (h5 : form60 x < 0)
    (h6 : 0 ≤ form1384 x)
    (h7 : 0 ≤ form1560 x)
    : False := by
  unfold form1013 form939 form807 form687 form522 form60 form1384 form1560 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 415 would falsify these necessary sign disjuncts. -/
theorem conflict415 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : 0 < form522 x)
    (h2 : 0 < form515 x)
    (h3 : 0 < form238 x)
    (h4 : form1344 x ≤ 0)
    (h5 : 0 ≤ form1497 x)
    (h6 : form1644 x ≤ 0)
    (h7 : form1658 x ≤ 0)
    : False := by
  unfold form1013 form522 form515 form238 form1344 form1497 form1644 form1658 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 416 would falsify these necessary sign disjuncts. -/
theorem conflict416 (x : Fin 35 → ℝ)
    (h0 : form944 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form717 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : form1060 x ≤ 0)
    (h6 : 0 ≤ form1384 x)
    (h7 : 0 ≤ form1764 x)
    : False := by
  unfold form944 form719 form717 form524 form522 form1060 form1384 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 417 would falsify these necessary sign disjuncts. -/
theorem conflict417 (x : Fin 35 → ℝ)
    (h0 : form939 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form687 x)
    (h5 : form176 x < 0)
    (h6 : form1257 x ≤ 0)
    (h7 : 0 ≤ form1560 x)
    : False := by
  unfold form939 form731 form729 form717 form687 form176 form1257 form1560 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 418 would falsify these necessary sign disjuncts. -/
theorem conflict418 (x : Fin 35 → ℝ)
    (h0 : form939 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form687 x)
    (h5 : form60 x < 0)
    (h6 : form1281 x ≤ 0)
    (h7 : 0 ≤ form1584 x)
    : False := by
  unfold form939 form731 form729 form717 form687 form60 form1281 form1584 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 419 would falsify these necessary sign disjuncts. -/
theorem conflict419 (x : Fin 35 → ℝ)
    (h0 : form939 x < 0)
    (h1 : 0 < form687 x)
    (h2 : 0 < form463 x)
    (h3 : 0 < form129 x)
    (h4 : 0 < form41 x)
    (h5 : 0 < form39 x)
    (h6 : form1204 x ≤ 0)
    (h7 : 0 ≤ form1497 x)
    : False := by
  unfold form939 form687 form463 form129 form41 form39 form1204 form1497 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 420 would falsify these necessary sign disjuncts. -/
theorem conflict420 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form717 x)
    (h3 : 0 < form687 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form463 x)
    (h6 : form60 x < 0)
    (h7 : form1202 x ≤ 0)
    : False := by
  unfold form731 form729 form717 form687 form522 form463 form60 form1202 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 421 would falsify these necessary sign disjuncts. -/
theorem conflict421 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form717 x)
    (h3 : 0 < form687 x)
    (h4 : 0 < form129 x)
    (h5 : form60 x < 0)
    (h6 : 0 < form41 x)
    (h7 : form1596 x ≤ 0)
    : False := by
  unfold form731 form729 form717 form687 form129 form60 form41 form1596 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 422 would falsify these necessary sign disjuncts. -/
theorem conflict422 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form717 x)
    (h3 : 0 < form687 x)
    (h4 : 0 < form129 x)
    (h5 : form60 x < 0)
    (h6 : form1100 x ≤ 0)
    (h7 : form1692 x ≤ 0)
    : False := by
  unfold form731 form729 form717 form687 form129 form60 form1100 form1692 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 423 would falsify these necessary sign disjuncts. -/
theorem conflict423 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form129 x)
    (h3 : form97 x < 0)
    (h4 : form94 x < 0)
    (h5 : 0 ≤ form1092 x)
    (h6 : form1108 x ≤ 0)
    (h7 : 0 ≤ form1644 x)
    : False := by
  unfold form731 form729 form129 form97 form94 form1092 form1108 form1644 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 424 would falsify these necessary sign disjuncts. -/
theorem conflict424 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form719 x)
    (h2 : 0 < form689 x)
    (h3 : 0 < form524 x)
    (h4 : form62 x < 0)
    (h5 : 0 < form41 x)
    (h6 : form1209 x ≤ 0)
    (h7 : 0 ≤ form1313 x)
    : False := by
  unfold form731 form719 form689 form524 form62 form41 form1209 form1313 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 425 would falsify these necessary sign disjuncts. -/
theorem conflict425 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form717 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : form944 x ≤ 0)
    (h5 : form1060 x ≤ 0)
    (h6 : 0 ≤ form1384 x)
    (h7 : 0 ≤ form1764 x)
    : False := by
  unfold form719 form717 form524 form522 form944 form1060 form1384 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 426 would falsify these necessary sign disjuncts. -/
theorem conflict426 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form689 x)
    (h2 : 0 < form524 x)
    (h3 : form1084 x ≤ 0)
    (h4 : 0 ≤ form1124 x)
    (h5 : form1212 x ≤ 0)
    (h6 : 0 ≤ form1234 x)
    (h7 : 0 ≤ form1700 x)
    : False := by
  unfold form719 form689 form524 form1084 form1124 form1212 form1234 form1700 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 427 would falsify these necessary sign disjuncts. -/
theorem conflict427 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form689 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form519 x)
    (h4 : 0 < form515 x)
    (h5 : 0 < form463 x)
    (h6 : form112 x < 0)
    (h7 : form1058 x ≤ 0)
    : False := by
  unfold form719 form689 form522 form519 form515 form463 form112 form1058 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 428 would falsify these necessary sign disjuncts. -/
theorem conflict428 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form689 x)
    (h2 : 0 < form519 x)
    (h3 : 0 < form515 x)
    (h4 : 0 < form375 x)
    (h5 : 0 < form238 x)
    (h6 : form112 x < 0)
    (h7 : form1034 x ≤ 0)
    : False := by
  unfold form719 form689 form519 form515 form375 form238 form112 form1034 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 429 would falsify these necessary sign disjuncts. -/
theorem conflict429 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form689 x)
    (h2 : 0 < form519 x)
    (h3 : 0 < form515 x)
    (h4 : 0 < form238 x)
    (h5 : form1228 x ≤ 0)
    (h6 : 0 ≤ form1384 x)
    (h7 : 0 ≤ form1765 x)
    : False := by
  unfold form719 form689 form519 form515 form238 form1228 form1384 form1765 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 430 would falsify these necessary sign disjuncts. -/
theorem conflict430 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : form112 x < 0)
    (h2 : form60 x < 0)
    (h3 : 0 < form39 x)
    (h4 : 0 ≤ form1234 x)
    (h5 : form1368 x ≤ 0)
    (h6 : 0 ≤ form1497 x)
    (h7 : form1658 x ≤ 0)
    : False := by
  unfold form719 form112 form60 form39 form1234 form1368 form1497 form1658 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 431 would falsify these necessary sign disjuncts. -/
theorem conflict431 (x : Fin 35 → ℝ)
    (h0 : 0 < form689 x)
    (h1 : 0 < form687 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form238 x)
    (h5 : form62 x < 0)
    (h6 : form60 x < 0)
    (h7 : form1709 x ≤ 0)
    : False := by
  unfold form689 form687 form524 form522 form238 form62 form60 form1709 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 432 would falsify these necessary sign disjuncts. -/
theorem conflict432 (x : Fin 35 → ℝ)
    (h0 : 0 < form689 x)
    (h1 : 0 < form687 x)
    (h2 : 0 < form515 x)
    (h3 : form401 x < 0)
    (h4 : 0 < form238 x)
    (h5 : form112 x < 0)
    (h6 : form60 x < 0)
    (h7 : 0 ≤ form1668 x)
    : False := by
  unfold form689 form687 form515 form401 form238 form112 form60 form1668 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 433 would falsify these necessary sign disjuncts. -/
theorem conflict433 (x : Fin 35 → ℝ)
    (h0 : 0 < form689 x)
    (h1 : 0 < form524 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form515 x)
    (h4 : form62 x < 0)
    (h5 : form1060 x ≤ 0)
    (h6 : 0 ≤ form1295 x)
    (h7 : form1644 x ≤ 0)
    : False := by
  unfold form689 form524 form522 form515 form62 form1060 form1295 form1644 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 434 would falsify these necessary sign disjuncts. -/
theorem conflict434 (x : Fin 35 → ℝ)
    (h0 : 0 < form689 x)
    (h1 : 0 < form524 x)
    (h2 : 0 < form522 x)
    (h3 : form62 x < 0)
    (h4 : 0 < form41 x)
    (h5 : form1384 x ≤ 0)
    (h6 : 0 ≤ form1442 x)
    (h7 : form1497 x ≤ 0)
    : False := by
  unfold form689 form524 form522 form62 form41 form1384 form1442 form1497 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 435 would falsify these necessary sign disjuncts. -/
theorem conflict435 (x : Fin 35 → ℝ)
    (h0 : 0 < form689 x)
    (h1 : 0 < form515 x)
    (h2 : form401 x < 0)
    (h3 : 0 < form238 x)
    (h4 : 0 < form175 x)
    (h5 : form112 x < 0)
    (h6 : 0 ≤ form1092 x)
    (h7 : 0 ≤ form1606 x)
    : False := by
  unfold form689 form515 form401 form238 form175 form112 form1092 form1606 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 436 would falsify these necessary sign disjuncts. -/
theorem conflict436 (x : Fin 35 → ℝ)
    (h0 : 0 < form689 x)
    (h1 : 0 < form515 x)
    (h2 : 0 < form238 x)
    (h3 : form112 x < 0)
    (h4 : 0 ≤ form1044 x)
    (h5 : form1124 x ≤ 0)
    (h6 : form1644 x ≤ 0)
    (h7 : 0 ≤ form1764 x)
    : False := by
  unfold form689 form515 form238 form112 form1044 form1124 form1644 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 437 would falsify these necessary sign disjuncts. -/
theorem conflict437 (x : Fin 35 → ℝ)
    (h0 : 0 < form687 x)
    (h1 : 0 < form522 x)
    (h2 : 0 < form375 x)
    (h3 : form62 x < 0)
    (h4 : form60 x < 0)
    (h5 : 0 < form41 x)
    (h6 : 0 < form39 x)
    (h7 : form1151 x ≤ 0)
    : False := by
  unfold form687 form522 form375 form62 form60 form41 form39 form1151 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 438 would falsify these necessary sign disjuncts. -/
theorem conflict438 (x : Fin 35 → ℝ)
    (h0 : 0 < form524 x)
    (h1 : 0 < form522 x)
    (h2 : 0 < form519 x)
    (h3 : 0 < form515 x)
    (h4 : 0 < form463 x)
    (h5 : form112 x < 0)
    (h6 : form60 x < 0)
    (h7 : form1096 x ≤ 0)
    : False := by
  unfold form524 form522 form519 form515 form463 form112 form60 form1096 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 439 would falsify these necessary sign disjuncts. -/
theorem conflict439 (x : Fin 35 → ℝ)
    (h0 : 0 < form524 x)
    (h1 : 0 < form522 x)
    (h2 : 0 < form519 x)
    (h3 : 0 < form515 x)
    (h4 : 0 < form463 x)
    (h5 : form62 x < 0)
    (h6 : form60 x < 0)
    (h7 : form1300 x ≤ 0)
    : False := by
  unfold form524 form522 form519 form515 form463 form62 form60 form1300 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 440 would falsify these necessary sign disjuncts. -/
theorem conflict440 (x : Fin 35 → ℝ)
    (h0 : 0 < form524 x)
    (h1 : 0 < form522 x)
    (h2 : 0 < form515 x)
    (h3 : form60 x < 0)
    (h4 : form1060 x ≤ 0)
    (h5 : form1084 x ≤ 0)
    (h6 : 0 ≤ form1124 x)
    (h7 : 0 ≤ form1295 x)
    : False := by
  unfold form524 form522 form515 form60 form1060 form1084 form1124 form1295 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 441 would falsify these necessary sign disjuncts. -/
theorem conflict441 (x : Fin 35 → ℝ)
    (h0 : 0 < form515 x)
    (h1 : form401 x < 0)
    (h2 : 0 < form238 x)
    (h3 : 0 < form39 x)
    (h4 : 0 ≤ form1384 x)
    (h5 : 0 ≤ form1497 x)
    (h6 : form1644 x ≤ 0)
    (h7 : form1658 x ≤ 0)
    : False := by
  unfold form515 form401 form238 form39 form1384 form1497 form1644 form1658 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 442 would falsify these necessary sign disjuncts. -/
theorem conflict442 (x : Fin 35 → ℝ)
    (h0 : 0 < form515 x)
    (h1 : 0 < form375 x)
    (h2 : 0 < form238 x)
    (h3 : form112 x < 0)
    (h4 : 0 < form41 x)
    (h5 : form1167 x ≤ 0)
    (h6 : 0 ≤ form1191 x)
    (h7 : 0 ≤ form1764 x)
    : False := by
  unfold form515 form375 form238 form112 form41 form1167 form1191 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 443 would falsify these necessary sign disjuncts. -/
theorem conflict443 (x : Fin 35 → ℝ)
    (h0 : 0 < form515 x)
    (h1 : 0 < form238 x)
    (h2 : 0 < form39 x)
    (h3 : 0 ≤ form1234 x)
    (h4 : 0 ≤ form1497 x)
    (h5 : form1630 x ≤ 0)
    (h6 : form1644 x ≤ 0)
    (h7 : form1658 x ≤ 0)
    : False := by
  unfold form515 form238 form39 form1234 form1497 form1630 form1644 form1658 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 444 would falsify these necessary sign disjuncts. -/
theorem conflict444 (x : Fin 35 → ℝ)
    (h0 : 0 < form1758 x)
    (h1 : form1344 x < 0)
    (h2 : 0 < form719 x)
    (h3 : 0 < form689 x)
    (h4 : 0 < form620 x)
    (h5 : 0 < form519 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form375 x)
    (h8 : form112 x < 0)
    : False := by
  unfold form1758 form1344 form719 form689 form620 form519 form515 form375 form112 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 445 would falsify these necessary sign disjuncts. -/
theorem conflict445 (x : Fin 35 → ℝ)
    (h0 : 0 < form1758 x)
    (h1 : 0 < form620 x)
    (h2 : 0 < form615 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form463 x)
    (h5 : form401 x < 0)
    (h6 : 0 < form375 x)
    (h7 : 0 < form41 x)
    (h8 : form890 x ≤ 0)
    : False := by
  unfold form1758 form620 form615 form522 form463 form401 form375 form41 form890 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 446 would falsify these necessary sign disjuncts. -/
theorem conflict446 (x : Fin 35 → ℝ)
    (h0 : form1753 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form689 x)
    (h3 : 0 < form515 x)
    (h4 : 0 < form238 x)
    (h5 : form1228 x ≤ 0)
    (h6 : 0 ≤ form1452 x)
    (h7 : form1644 x ≤ 0)
    (h8 : 0 ≤ form1752 x)
    : False := by
  unfold form1753 form731 form689 form515 form238 form1228 form1452 form1644 form1752 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 2 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 447 would falsify these necessary sign disjuncts. -/
theorem conflict447 (x : Fin 35 → ℝ)
    (h0 : form1740 x < 0)
    (h1 : 0 < form1657 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form515 x)
    (h4 : 0 < form238 x)
    (h5 : 0 ≤ form1044 x)
    (h6 : form1124 x ≤ 0)
    (h7 : form1644 x ≤ 0)
    (h8 : form1658 x ≤ 0)
    : False := by
  unfold form1740 form1657 form731 form515 form238 form1044 form1124 form1644 form1658 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 448 would falsify these necessary sign disjuncts. -/
theorem conflict448 (x : Fin 35 → ℝ)
    (h0 : form1740 x < 0)
    (h1 : 0 < form1644 x)
    (h2 : form944 x < 0)
    (h3 : 0 < form717 x)
    (h4 : 0 < form375 x)
    (h5 : 0 < form238 x)
    (h6 : 0 < form41 x)
    (h7 : form1167 x ≤ 0)
    (h8 : 0 ≤ form1468 x)
    : False := by
  unfold form1740 form1644 form944 form717 form375 form238 form41 form1167 form1468 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 449 would falsify these necessary sign disjuncts. -/
theorem conflict449 (x : Fin 35 → ℝ)
    (h0 : form1740 x < 0)
    (h1 : form1497 x < 0)
    (h2 : 0 < form1417 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form689 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form238 x)
    : False := by
  unfold form1740 form1497 form1417 form731 form719 form689 form524 form515 form238 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 450 would falsify these necessary sign disjuncts. -/
theorem conflict450 (x : Fin 35 → ℝ)
    (h0 : form1740 x < 0)
    (h1 : form944 x < 0)
    (h2 : 0 < form717 x)
    (h3 : 0 < form375 x)
    (h4 : 0 < form238 x)
    (h5 : 0 < form41 x)
    (h6 : form1167 x ≤ 0)
    (h7 : 0 ≤ form1292 x)
    (h8 : 0 ≤ form1757 x)
    : False := by
  unfold form1740 form944 form717 form375 form238 form41 form1167 form1292 form1757 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 451 would falsify these necessary sign disjuncts. -/
theorem conflict451 (x : Fin 35 → ℝ)
    (h0 : form1645 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form519 x)
    (h7 : form1060 x ≤ 0)
    (h8 : 0 ≤ form1194 x)
    : False := by
  unfold form1645 form731 form729 form717 form524 form522 form519 form1060 form1194 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 452 would falsify these necessary sign disjuncts. -/
theorem conflict452 (x : Fin 35 → ℝ)
    (h0 : 0 < form1630 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form689 x)
    (h6 : 0 < form687 x)
    (h7 : form93 x < 0)
    (h8 : form1281 x ≤ 0)
    : False := by
  unfold form1630 form731 form729 form719 form717 form689 form687 form93 form1281 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 453 would falsify these necessary sign disjuncts. -/
theorem conflict453 (x : Fin 35 → ℝ)
    (h0 : 0 < form1606 x)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form463 x)
    (h5 : form401 x < 0)
    (h6 : 0 < form41 x)
    (h7 : form1212 x ≤ 0)
    (h8 : 0 ≤ form1292 x)
    : False := by
  unfold form1606 form1020 form1013 form522 form463 form401 form41 form1212 form1292 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 454 would falsify these necessary sign disjuncts. -/
theorem conflict454 (x : Fin 35 → ℝ)
    (h0 : 0 < form1606 x)
    (h1 : 0 < form620 x)
    (h2 : 0 < form615 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form463 x)
    (h5 : form401 x < 0)
    (h6 : 0 < form375 x)
    (h7 : 0 < form41 x)
    (h8 : form890 x ≤ 0)
    : False := by
  unfold form1606 form620 form615 form522 form463 form401 form375 form41 form890 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 455 would falsify these necessary sign disjuncts. -/
theorem conflict455 (x : Fin 35 → ℝ)
    (h0 : 0 < form1584 x)
    (h1 : 0 < form524 x)
    (h2 : 0 < form515 x)
    (h3 : form401 x < 0)
    (h4 : 0 < form238 x)
    (h5 : 0 < form41 x)
    (h6 : form1084 x ≤ 0)
    (h7 : 0 ≤ form1124 x)
    (h8 : form1752 x ≤ 0)
    : False := by
  unfold form1584 form524 form515 form401 form238 form41 form1084 form1124 form1752 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 456 would falsify these necessary sign disjuncts. -/
theorem conflict456 (x : Fin 35 → ℝ)
    (h0 : form1497 x < 0)
    (h1 : 0 < form1065 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form522 x)
    (h6 : form60 x < 0)
    (h7 : form1060 x ≤ 0)
    (h8 : 0 ≤ form1560 x)
    : False := by
  unfold form1497 form1065 form731 form729 form717 form522 form60 form1060 form1560 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 457 would falsify these necessary sign disjuncts. -/
theorem conflict457 (x : Fin 35 → ℝ)
    (h0 : form1466 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : form401 x < 0)
    (h5 : form62 x < 0)
    (h6 : form60 x < 0)
    (h7 : 0 ≤ form1313 x)
    (h8 : 0 ≤ form1442 x)
    : False := by
  unfold form1466 form1013 form524 form522 form401 form62 form60 form1313 form1442 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 458 would falsify these necessary sign disjuncts. -/
theorem conflict458 (x : Fin 35 → ℝ)
    (h0 : 0 < form1457 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form717 x)
    (h3 : 0 < form689 x)
    (h4 : 0 < form687 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form238 x)
    (h8 : form1212 x ≤ 0)
    : False := by
  unfold form1457 form729 form717 form689 form687 form522 form515 form238 form1212 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 459 would falsify these necessary sign disjuncts. -/
theorem conflict459 (x : Fin 35 → ℝ)
    (h0 : 0 < form1457 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form717 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form519 x)
    (h5 : 0 < form515 x)
    (h6 : form112 x < 0)
    (h7 : form60 x < 0)
    (h8 : form1060 x ≤ 0)
    : False := by
  unfold form1457 form729 form717 form522 form519 form515 form112 form60 form1060 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 460 would falsify these necessary sign disjuncts. -/
theorem conflict460 (x : Fin 35 → ℝ)
    (h0 : 0 < form1442 x)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : form401 x < 0)
    (h5 : form62 x < 0)
    (h6 : form60 x < 0)
    (h7 : 0 < form41 x)
    (h8 : form1658 x ≤ 0)
    : False := by
  unfold form1442 form1013 form524 form522 form401 form62 form60 form41 form1658 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 461 would falsify these necessary sign disjuncts. -/
theorem conflict461 (x : Fin 35 → ℝ)
    (h0 : 0 < form1441 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form515 x)
    (h4 : form401 x < 0)
    (h5 : 0 < form238 x)
    (h6 : 0 < form39 x)
    (h7 : form1644 x ≤ 0)
    (h8 : form1658 x ≤ 0)
    : False := by
  unfold form1441 form731 form522 form515 form401 form238 form39 form1644 form1658 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 462 would falsify these necessary sign disjuncts. -/
theorem conflict462 (x : Fin 35 → ℝ)
    (h0 : 0 < form1344 x)
    (h1 : 0 < form1065 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form522 x)
    (h6 : form60 x < 0)
    (h7 : form1060 x ≤ 0)
    (h8 : form1257 x ≤ 0)
    : False := by
  unfold form1344 form1065 form731 form729 form717 form522 form60 form1060 form1257 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 463 would falsify these necessary sign disjuncts. -/
theorem conflict463 (x : Fin 35 → ℝ)
    (h0 : form1344 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form689 x)
    (h3 : 0 < form519 x)
    (h4 : 0 < form515 x)
    (h5 : 0 < form375 x)
    (h6 : 0 < form238 x)
    (h7 : form112 x < 0)
    (h8 : 0 ≤ form1766 x)
    : False := by
  unfold form1344 form719 form689 form519 form515 form375 form238 form112 form1766 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 464 would falsify these necessary sign disjuncts. -/
theorem conflict464 (x : Fin 35 → ℝ)
    (h0 : form1303 x < 0)
    (h1 : 0 < form689 x)
    (h2 : 0 < form687 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form519 x)
    (h6 : 0 < form463 x)
    (h7 : form62 x < 0)
    (h8 : form60 x < 0)
    : False := by
  unfold form1303 form689 form687 form524 form522 form519 form463 form62 form60 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 465 would falsify these necessary sign disjuncts. -/
theorem conflict465 (x : Fin 35 → ℝ)
    (h0 : 0 < form1295 x)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form515 x)
    (h5 : form60 x < 0)
    (h6 : 0 < form41 x)
    (h7 : form1060 x ≤ 0)
    (h8 : form1740 x ≤ 0)
    : False := by
  unfold form1295 form1020 form1013 form522 form515 form60 form41 form1060 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 466 would falsify these necessary sign disjuncts. -/
theorem conflict466 (x : Fin 35 → ℝ)
    (h0 : 0 < form1295 x)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form515 x)
    (h5 : 0 < form41 x)
    (h6 : form1044 x ≤ 0)
    (h7 : form1060 x ≤ 0)
    (h8 : 0 ≤ form1124 x)
    : False := by
  unfold form1295 form1020 form1013 form522 form515 form41 form1044 form1060 form1124 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 467 would falsify these necessary sign disjuncts. -/
theorem conflict467 (x : Fin 35 → ℝ)
    (h0 : form1226 x < 0)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : 0 < form522 x)
    (h4 : form60 x < 0)
    (h5 : 0 ≤ form793 x)
    (h6 : 0 ≤ form1068 x)
    (h7 : form1194 x ≤ 0)
    (h8 : 0 ≤ form1566 x)
    : False := by
  unfold form1226 form1020 form1013 form522 form60 form793 form1068 form1194 form1566 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 4 * h2 + 2 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 468 would falsify these necessary sign disjuncts. -/
theorem conflict468 (x : Fin 35 → ℝ)
    (h0 : form1226 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form522 x)
    (h6 : form78 x < 0)
    (h7 : form60 x < 0)
    (h8 : 0 ≤ form1210 x)
    : False := by
  unfold form1226 form1013 form731 form729 form717 form522 form78 form60 form1210 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 469 would falsify these necessary sign disjuncts. -/
theorem conflict469 (x : Fin 35 → ℝ)
    (h0 : form1194 x < 0)
    (h1 : 0 < form1066 x)
    (h2 : form1020 x < 0)
    (h3 : 0 < form1013 x)
    (h4 : 0 < form719 x)
    (h5 : form112 x < 0)
    (h6 : 0 < form41 x)
    (h7 : form1065 x ≤ 0)
    (h8 : 0 ≤ form1218 x)
    : False := by
  unfold form1194 form1066 form1020 form1013 form719 form112 form41 form1065 form1218 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 470 would falsify these necessary sign disjuncts. -/
theorem conflict470 (x : Fin 35 → ℝ)
    (h0 : form1193 x < 0)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form689 x)
    (h6 : form112 x < 0)
    (h7 : 0 < form41 x)
    (h8 : 0 ≤ form1218 x)
    : False := by
  unfold form1193 form1020 form1013 form731 form719 form689 form112 form41 form1218 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 471 would falsify these necessary sign disjuncts. -/
theorem conflict471 (x : Fin 35 → ℝ)
    (h0 : form1193 x < 0)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form463 x)
    (h6 : form60 x < 0)
    (h7 : form1226 x ≤ 0)
    (h8 : 0 ≤ form1313 x)
    : False := by
  unfold form1193 form1020 form1013 form731 form522 form463 form60 form1226 form1313 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 4 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 472 would falsify these necessary sign disjuncts. -/
theorem conflict472 (x : Fin 35 → ℝ)
    (h0 : form1191 x < 0)
    (h1 : form1024 x < 0)
    (h2 : form824 x < 0)
    (h3 : 0 < form522 x)
    (h4 : 0 < form519 x)
    (h5 : 0 < form41 x)
    (h6 : 0 < form39 x)
    (h7 : 0 ≤ form1384 x)
    (h8 : 0 ≤ form1584 x)
    : False := by
  unfold form1191 form1024 form824 form522 form519 form41 form39 form1384 form1584 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 473 would falsify these necessary sign disjuncts. -/
theorem conflict473 (x : Fin 35 → ℝ)
    (h0 : 0 < form1184 x)
    (h1 : form1020 x < 0)
    (h2 : form948 x < 0)
    (h3 : 0 < form463 x)
    (h4 : form401 x < 0)
    (h5 : form112 x < 0)
    (h6 : 0 < form53 x)
    (h7 : form1100 x ≤ 0)
    (h8 : form1212 x ≤ 0)
    : False := by
  unfold form1184 form1020 form948 form463 form401 form112 form53 form1100 form1212 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 474 would falsify these necessary sign disjuncts. -/
theorem conflict474 (x : Fin 35 → ℝ)
    (h0 : 0 < form1153 x)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : form807 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form522 x)
    (h6 : form60 x < 0)
    (h7 : 0 < form41 x)
    (h8 : 0 ≤ form1194 x)
    : False := by
  unfold form1153 form1020 form1013 form807 form731 form522 form60 form41 form1194 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 4 * h2 + 2 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 475 would falsify these necessary sign disjuncts. -/
theorem conflict475 (x : Fin 35 → ℝ)
    (h0 : 0 < form1101 x)
    (h1 : form892 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form687 x)
    (h6 : 0 < form522 x)
    (h7 : form1044 x ≤ 0)
    (h8 : 0 ≤ form1321 x)
    : False := by
  unfold form1101 form892 form731 form729 form717 form687 form522 form1044 form1321 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 476 would falsify these necessary sign disjuncts. -/
theorem conflict476 (x : Fin 35 → ℝ)
    (h0 : 0 < form1101 x)
    (h1 : 0 < form719 x)
    (h2 : 0 < form689 x)
    (h3 : 0 < form41 x)
    (h4 : form890 x ≤ 0)
    (h5 : form1044 x ≤ 0)
    (h6 : 0 ≤ form1234 x)
    (h7 : 0 ≤ form1700 x)
    (h8 : form1740 x ≤ 0)
    : False := by
  unfold form1101 form719 form689 form41 form890 form1044 form1234 form1700 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 477 would falsify these necessary sign disjuncts. -/
theorem conflict477 (x : Fin 35 → ℝ)
    (h0 : 0 < form1101 x)
    (h1 : 0 < form522 x)
    (h2 : 0 < form515 x)
    (h3 : 0 < form463 x)
    (h4 : 0 < form238 x)
    (h5 : 0 < form41 x)
    (h6 : form890 x ≤ 0)
    (h7 : form1116 x ≤ 0)
    (h8 : 0 ≤ form1764 x)
    : False := by
  unfold form1101 form522 form515 form463 form238 form41 form890 form1116 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 478 would falsify these necessary sign disjuncts. -/
theorem conflict478 (x : Fin 35 → ℝ)
    (h0 : 0 < form1065 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form522 x)
    (h5 : form60 x < 0)
    (h6 : form1060 x ≤ 0)
    (h7 : form1521 x ≤ 0)
    (h8 : 0 ≤ form1584 x)
    : False := by
  unfold form1065 form731 form729 form717 form522 form60 form1060 form1521 form1584 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 479 would falsify these necessary sign disjuncts. -/
theorem conflict479 (x : Fin 35 → ℝ)
    (h0 : form1065 x < 0)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form519 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form41 x)
    (h7 : 0 ≤ form1384 x)
    (h8 : form1740 x ≤ 0)
    : False := by
  unfold form1065 form1020 form1013 form719 form519 form515 form41 form1384 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 480 would falsify these necessary sign disjuncts. -/
theorem conflict480 (x : Fin 35 → ℝ)
    (h0 : form1049 x < 0)
    (h1 : 0 < form689 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form519 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form463 x)
    (h7 : 0 < form238 x)
    (h8 : form112 x < 0)
    : False := by
  unfold form1049 form689 form524 form522 form519 form515 form463 form238 form112 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 481 would falsify these necessary sign disjuncts. -/
theorem conflict481 (x : Fin 35 → ℝ)
    (h0 : form1037 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form890 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form515 x)
    (h5 : 0 < form510 x)
    (h6 : 0 < form504 x)
    (h7 : form112 x < 0)
    (h8 : 0 ≤ form1084 x)
    : False := by
  unfold form1037 form1013 form890 form522 form515 form510 form504 form112 form1084 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 482 would falsify these necessary sign disjuncts. -/
theorem conflict482 (x : Fin 35 → ℝ)
    (h0 : form1037 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form504 x)
    (h4 : 0 < form463 x)
    (h5 : 0 < form40 x)
    (h6 : 0 < form21 x)
    (h7 : 0 < form20 x)
    (h8 : 0 ≤ form1100 x)
    : False := by
  unfold form1037 form1013 form522 form504 form463 form40 form21 form20 form1100 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 3 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 2 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 483 would falsify these necessary sign disjuncts. -/
theorem conflict483 (x : Fin 35 → ℝ)
    (h0 : form1033 x < 0)
    (h1 : 0 < form689 x)
    (h2 : 0 < form519 x)
    (h3 : 0 < form515 x)
    (h4 : 0 < form375 x)
    (h5 : 0 < form238 x)
    (h6 : form112 x < 0)
    (h7 : form62 x < 0)
    (h8 : 0 < form41 x)
    : False := by
  unfold form1033 form689 form519 form515 form375 form238 form112 form62 form41 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 484 would falsify these necessary sign disjuncts. -/
theorem conflict484 (x : Fin 35 → ℝ)
    (h0 : 0 < form1028 x)
    (h1 : form1020 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form519 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form463 x)
    (h7 : 0 < form41 x)
    (h8 : form1036 x ≤ 0)
    : False := by
  unfold form1028 form1020 form1013 form522 form519 form515 form463 form41 form1036 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 2 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 485 would falsify these necessary sign disjuncts. -/
theorem conflict485 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form41 x)
    (h6 : 0 ≤ form943 x)
    (h7 : 0 ≤ form1194 x)
    (h8 : form1212 x ≤ 0)
    : False := by
  unfold form1020 form1013 form731 form729 form522 form41 form943 form1194 form1212 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 486 would falsify these necessary sign disjuncts. -/
theorem conflict486 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form689 x)
    (h4 : form62 x < 0)
    (h5 : 0 < form41 x)
    (h6 : 0 ≤ form1044 x)
    (h7 : form1212 x ≤ 0)
    (h8 : 0 ≤ form1693 x)
    : False := by
  unfold form1020 form1013 form719 form689 form62 form41 form1044 form1212 form1693 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 487 would falsify these necessary sign disjuncts. -/
theorem conflict487 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form519 x)
    (h4 : 0 < form515 x)
    (h5 : 0 < form41 x)
    (h6 : form1065 x ≤ 0)
    (h7 : 0 ≤ form1384 x)
    (h8 : form1740 x ≤ 0)
    : False := by
  unfold form1020 form1013 form719 form519 form515 form41 form1065 form1384 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 488 would falsify these necessary sign disjuncts. -/
theorem conflict488 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form463 x)
    (h4 : form401 x < 0)
    (h5 : 0 < form41 x)
    (h6 : 0 ≤ form1044 x)
    (h7 : form1212 x ≤ 0)
    (h8 : 0 ≤ form1398 x)
    : False := by
  unfold form1020 form1013 form522 form463 form401 form41 form1044 form1212 form1398 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 489 would falsify these necessary sign disjuncts. -/
theorem conflict489 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form175 x)
    (h4 : form62 x < 0)
    (h5 : form60 x < 0)
    (h6 : 0 < form41 x)
    (h7 : 0 ≤ form1052 x)
    (h8 : form1060 x ≤ 0)
    : False := by
  unfold form1020 form1013 form522 form175 form62 form60 form41 form1052 form1060 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 490 would falsify these necessary sign disjuncts. -/
theorem conflict490 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form175 x)
    (h3 : form62 x < 0)
    (h4 : 0 < form41 x)
    (h5 : 0 ≤ form1044 x)
    (h6 : form1065 x ≤ 0)
    (h7 : form1212 x ≤ 0)
    (h8 : 0 ≤ form1468 x)
    : False := by
  unfold form1020 form1013 form175 form62 form41 form1044 form1065 form1212 form1468 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 491 would falsify these necessary sign disjuncts. -/
theorem conflict491 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : form944 x < 0)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form41 x)
    (h5 : 0 < form39 x)
    (h6 : form1060 x ≤ 0)
    (h7 : 0 ≤ form1384 x)
    (h8 : 0 ≤ form1764 x)
    : False := by
  unfold form1020 form944 form719 form717 form41 form39 form1060 form1384 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 492 would falsify these necessary sign disjuncts. -/
theorem conflict492 (x : Fin 35 → ℝ)
    (h0 : form1020 x < 0)
    (h1 : 0 < form463 x)
    (h2 : form401 x < 0)
    (h3 : form62 x < 0)
    (h4 : form60 x < 0)
    (h5 : 0 < form41 x)
    (h6 : 0 < form39 x)
    (h7 : 0 ≤ form1497 x)
    (h8 : form1713 x ≤ 0)
    : False := by
  unfold form1020 form463 form401 form62 form60 form41 form39 form1497 form1713 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 2 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 493 would falsify these necessary sign disjuncts. -/
theorem conflict493 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form687 x)
    (h5 : 0 < form522 x)
    (h6 : form60 x < 0)
    (h7 : 0 ≤ form1210 x)
    (h8 : form1226 x ≤ 0)
    : False := by
  unfold form1013 form731 form729 form717 form687 form522 form60 form1210 form1226 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 2 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 494 would falsify these necessary sign disjuncts. -/
theorem conflict494 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : 0 < form524 x)
    (h2 : 0 < form522 x)
    (h3 : form401 x < 0)
    (h4 : form62 x < 0)
    (h5 : form60 x < 0)
    (h6 : 0 ≤ form1313 x)
    (h7 : 0 ≤ form1442 x)
    (h8 : form1466 x ≤ 0)
    : False := by
  unfold form1013 form524 form522 form401 form62 form60 form1313 form1442 form1466 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 495 would falsify these necessary sign disjuncts. -/
theorem conflict495 (x : Fin 35 → ℝ)
    (h0 : form944 x < 0)
    (h1 : 0 < form717 x)
    (h2 : 0 < form375 x)
    (h3 : 0 < form238 x)
    (h4 : form112 x < 0)
    (h5 : 0 < form41 x)
    (h6 : form1167 x ≤ 0)
    (h7 : 0 ≤ form1212 x)
    (h8 : 0 ≤ form1764 x)
    : False := by
  unfold form944 form717 form375 form238 form112 form41 form1167 form1212 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 496 would falsify these necessary sign disjuncts. -/
theorem conflict496 (x : Fin 35 → ℝ)
    (h0 : form866 x < 0)
    (h1 : 0 < form620 x)
    (h2 : 0 < form615 x)
    (h3 : 0 < form375 x)
    (h4 : 0 < form41 x)
    (h5 : 0 < form39 x)
    (h6 : form890 x ≤ 0)
    (h7 : form1188 x ≤ 0)
    (h8 : 0 ≤ form1630 x)
    : False := by
  unfold form866 form620 form615 form375 form41 form39 form890 form1188 form1630 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 497 would falsify these necessary sign disjuncts. -/
theorem conflict497 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form129 x)
    (h5 : form93 x < 0)
    (h6 : form79 x < 0)
    (h7 : 0 ≤ form1044 x)
    (h8 : form1108 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form129 form93 form79 form1044 form1108 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 498 would falsify these necessary sign disjuncts. -/
theorem conflict498 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form717 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form519 x)
    (h6 : form1191 x ≤ 0)
    (h7 : form1497 x ≤ 0)
    (h8 : 0 ≤ form1584 x)
    : False := by
  unfold form731 form729 form717 form524 form522 form519 form1191 form1497 form1584 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 499 would falsify these necessary sign disjuncts. -/
theorem conflict499 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 ≤ form943 x)
    (h5 : form1468 x ≤ 0)
    (h6 : form1497 x ≤ 0)
    (h7 : 0 ≤ form1584 x)
    (h8 : form1644 x ≤ 0)
    : False := by
  unfold form731 form729 form524 form522 form943 form1468 form1497 form1584 form1644 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

#print axioms conflict499
end E827Upper.Hard34352390144
