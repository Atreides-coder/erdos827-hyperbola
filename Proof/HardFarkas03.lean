module

public import Proof.HardForms
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace E827Upper.Hard34327199744
set_option maxHeartbeats 0
set_option maxRecDepth 20000

/-- Falsifying clause 300 would falsify these necessary sign disjuncts. -/
theorem conflict300 (x : Fin 35 → ℝ)
    (h0 : 0 < form1578 x)
    (h1 : 0 < form1066 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form524 x)
    (h4 : form62 x < 0)
    (h5 : 0 < form41 x)
    (h6 : form1065 x ≤ 0)
    (h7 : form1649 x ≤ 0)
    : False := by
  unfold form1578 form1066 form719 form524 form62 form41 form1065 form1649 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 3 * h3 + 2 * h4 + 1 * h5 + 2 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 301 would falsify these necessary sign disjuncts. -/
theorem conflict301 (x : Fin 35 → ℝ)
    (h0 : 0 < form1578 x)
    (h1 : form1065 x < 0)
    (h2 : 0 < form719 x)
    (h3 : 0 < form524 x)
    (h4 : form62 x < 0)
    (h5 : 0 < form41 x)
    (h6 : 0 ≤ form1066 x)
    (h7 : form1649 x ≤ 0)
    : False := by
  unfold form1578 form1065 form719 form524 form62 form41 form1066 form1649 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 3 * h3 + 2 * h4 + 1 * h5 + 2 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 302 would falsify these necessary sign disjuncts. -/
theorem conflict302 (x : Fin 35 → ℝ)
    (h0 : 0 < form1577 x)
    (h1 : 0 < form1452 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form524 x)
    (h5 : form62 x < 0)
    (h6 : form1356 x ≤ 0)
    (h7 : form1578 x ≤ 0)
    : False := by
  unfold form1577 form1452 form731 form719 form524 form62 form1356 form1578 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 303 would falsify these necessary sign disjuncts. -/
theorem conflict303 (x : Fin 35 → ℝ)
    (h0 : 0 < form1577 x)
    (h1 : form1401 x < 0)
    (h2 : form956 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form246 x)
    (h6 : 0 ≤ form1480 x)
    (h7 : form1578 x ≤ 0)
    : False := by
  unfold form1577 form1401 form956 form731 form719 form246 form1480 form1578 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 304 would falsify these necessary sign disjuncts. -/
theorem conflict304 (x : Fin 35 → ℝ)
    (h0 : 0 < form1577 x)
    (h1 : 0 < form1356 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form524 x)
    (h4 : form62 x < 0)
    (h5 : form1340 x ≤ 0)
    (h6 : form1578 x ≤ 0)
    (h7 : form1733 x ≤ 0)
    : False := by
  unfold form1577 form1356 form731 form524 form62 form1340 form1578 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 305 would falsify these necessary sign disjuncts. -/
theorem conflict305 (x : Fin 35 → ℝ)
    (h0 : 0 < form1577 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form524 x)
    (h4 : form62 x < 0)
    (h5 : 0 ≤ form867 x)
    (h6 : form1401 x ≤ 0)
    (h7 : form1578 x ≤ 0)
    : False := by
  unfold form1577 form731 form719 form524 form62 form867 form1401 form1578 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 306 would falsify these necessary sign disjuncts. -/
theorem conflict306 (x : Fin 35 → ℝ)
    (h0 : 0 < form1577 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form524 x)
    (h4 : form62 x < 0)
    (h5 : form1356 x ≤ 0)
    (h6 : 0 ≤ form1452 x)
    (h7 : form1578 x ≤ 0)
    : False := by
  unfold form1577 form731 form719 form524 form62 form1356 form1452 form1578 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 307 would falsify these necessary sign disjuncts. -/
theorem conflict307 (x : Fin 35 → ℝ)
    (h0 : form1573 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form689 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form519 x)
    (h5 : 0 < form246 x)
    (h6 : form115 x < 0)
    (h7 : form78 x < 0)
    : False := by
  unfold form1573 form719 form689 form522 form519 form246 form115 form78 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 308 would falsify these necessary sign disjuncts. -/
theorem conflict308 (x : Fin 35 → ℝ)
    (h0 : form1557 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form689 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form246 x)
    (h5 : 0 < form179 x)
    (h6 : 0 < form175 x)
    (h7 : form62 x < 0)
    : False := by
  unfold form1557 form719 form689 form524 form246 form179 form175 form62 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 309 would falsify these necessary sign disjuncts. -/
theorem conflict309 (x : Fin 35 → ℝ)
    (h0 : 0 < form1436 x)
    (h1 : form1201 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form524 x)
    (h4 : form62 x < 0)
    (h5 : form1340 x ≤ 0)
    (h6 : 0 ≤ form1401 x)
    (h7 : form1578 x ≤ 0)
    : False := by
  unfold form1436 form1201 form731 form524 form62 form1340 form1401 form1578 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 310 would falsify these necessary sign disjuncts. -/
theorem conflict310 (x : Fin 35 → ℝ)
    (h0 : form1426 x < 0)
    (h1 : 0 < form734 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form689 x)
    (h5 : 0 < form463 x)
    (h6 : form62 x < 0)
    (h7 : 0 ≤ form1306 x)
    : False := by
  unfold form1426 form734 form731 form719 form689 form463 form62 form1306 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 311 would falsify these necessary sign disjuncts. -/
theorem conflict311 (x : Fin 35 → ℝ)
    (h0 : form1401 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 ≤ form976 x)
    (h6 : form1356 x ≤ 0)
    (h7 : 0 ≤ form1504 x)
    : False := by
  unfold form1401 form731 form729 form524 form522 form976 form1356 form1504 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 312 would falsify these necessary sign disjuncts. -/
theorem conflict312 (x : Fin 35 → ℝ)
    (h0 : form1225 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form524 x)
    (h3 : form62 x < 0)
    (h4 : form1340 x ≤ 0)
    (h5 : 0 ≤ form1425 x)
    (h6 : 0 ≤ form1436 x)
    (h7 : form1578 x ≤ 0)
    : False := by
  unfold form1225 form731 form524 form62 form1340 form1425 form1436 form1578 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 313 would falsify these necessary sign disjuncts. -/
theorem conflict313 (x : Fin 35 → ℝ)
    (h0 : form1201 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form524 x)
    (h3 : form62 x < 0)
    (h4 : form1340 x ≤ 0)
    (h5 : 0 ≤ form1401 x)
    (h6 : 0 ≤ form1436 x)
    (h7 : form1578 x ≤ 0)
    : False := by
  unfold form1201 form731 form524 form62 form1340 form1401 form1436 form1578 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 314 would falsify these necessary sign disjuncts. -/
theorem conflict314 (x : Fin 35 → ℝ)
    (h0 : form1175 x < 0)
    (h1 : 0 < form689 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form519 x)
    (h5 : 0 < form463 x)
    (h6 : form78 x < 0)
    (h7 : form62 x < 0)
    : False := by
  unfold form1175 form689 form524 form522 form519 form463 form78 form62 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 315 would falsify these necessary sign disjuncts. -/
theorem conflict315 (x : Fin 35 → ℝ)
    (h0 : form1084 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form689 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form515 x)
    (h5 : 0 < form246 x)
    (h6 : 0 ≤ form1124 x)
    (h7 : form1733 x ≤ 0)
    : False := by
  unfold form1084 form719 form689 form524 form515 form246 form1124 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 316 would falsify these necessary sign disjuncts. -/
theorem conflict316 (x : Fin 35 → ℝ)
    (h0 : 0 < form1066 x)
    (h1 : 0 < form719 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form246 x)
    (h5 : form1191 x ≤ 0)
    (h6 : form1356 x ≤ 0)
    (h7 : 0 ≤ form1796 x)
    : False := by
  unfold form1066 form719 form524 form522 form246 form1191 form1356 form1796 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 317 would falsify these necessary sign disjuncts. -/
theorem conflict317 (x : Fin 35 → ℝ)
    (h0 : 0 < form1056 x)
    (h1 : 0 < form717 x)
    (h2 : 0 < form429 x)
    (h3 : form404 x < 0)
    (h4 : 0 < form246 x)
    (h5 : 0 < form179 x)
    (h6 : form78 x < 0)
    (h7 : 0 ≤ form1704 x)
    : False := by
  unfold form1056 form717 form429 form404 form246 form179 form78 form1704 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 318 would falsify these necessary sign disjuncts. -/
theorem conflict318 (x : Fin 35 → ℝ)
    (h0 : form1046 x < 0)
    (h1 : 0 < form510 x)
    (h2 : 0 < form429 x)
    (h3 : form78 x < 0)
    (h4 : 0 ≤ form1044 x)
    (h5 : form1215 x ≤ 0)
    (h6 : 0 ≤ form1356 x)
    (h7 : form1733 x ≤ 0)
    : False := by
  unfold form1046 form510 form429 form78 form1044 form1215 form1356 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 319 would falsify these necessary sign disjuncts. -/
theorem conflict319 (x : Fin 35 → ℝ)
    (h0 : 0 < form976 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form523 x)
    (h4 : form78 x < 0)
    (h5 : form1372 x ≤ 0)
    (h6 : form1401 x ≤ 0)
    (h7 : 0 ≤ form1504 x)
    : False := by
  unfold form976 form731 form729 form523 form78 form1372 form1401 form1504 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 320 would falsify these necessary sign disjuncts. -/
theorem conflict320 (x : Fin 35 → ℝ)
    (h0 : 0 < form902 x)
    (h1 : 0 < form522 x)
    (h2 : 0 < form519 x)
    (h3 : 0 < form515 x)
    (h4 : 0 < form510 x)
    (h5 : 0 ≤ form1044 x)
    (h6 : form1108 x ≤ 0)
    (h7 : form1708 x ≤ 0)
    : False := by
  unfold form902 form522 form519 form515 form510 form1044 form1108 form1708 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 321 would falsify these necessary sign disjuncts. -/
theorem conflict321 (x : Fin 35 → ℝ)
    (h0 : form883 x < 0)
    (h1 : form464 x < 0)
    (h2 : 0 < form429 x)
    (h3 : 0 < form246 x)
    (h4 : 0 < form179 x)
    (h5 : 0 ≤ form1065 x)
    (h6 : form1356 x ≤ 0)
    (h7 : 0 ≤ form1504 x)
    : False := by
  unfold form883 form464 form429 form246 form179 form1065 form1356 form1504 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 322 would falsify these necessary sign disjuncts. -/
theorem conflict322 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 ≤ form976 x)
    (h5 : form1356 x ≤ 0)
    (h6 : form1401 x ≤ 0)
    (h7 : 0 ≤ form1504 x)
    : False := by
  unfold form731 form729 form524 form522 form976 form1356 form1401 form1504 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 323 would falsify these necessary sign disjuncts. -/
theorem conflict323 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form722 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : form1356 x ≤ 0)
    (h6 : form1401 x ≤ 0)
    (h7 : 0 ≤ form1551 x)
    : False := by
  unfold form731 form722 form719 form524 form522 form1356 form1401 form1551 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 324 would falsify these necessary sign disjuncts. -/
theorem conflict324 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form719 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form519 x)
    (h4 : 0 < form463 x)
    (h5 : form116 x < 0)
    (h6 : form1425 x ≤ 0)
    (h7 : 0 ≤ form1527 x)
    : False := by
  unfold form731 form719 form522 form519 form463 form116 form1425 form1527 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 325 would falsify these necessary sign disjuncts. -/
theorem conflict325 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form689 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form519 x)
    (h4 : 0 < form246 x)
    (h5 : form115 x < 0)
    (h6 : form62 x < 0)
    (h7 : form1701 x ≤ 0)
    : False := by
  unfold form719 form689 form524 form519 form246 form115 form62 form1701 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 326 would falsify these necessary sign disjuncts. -/
theorem conflict326 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form689 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form519 x)
    (h4 : form115 x < 0)
    (h5 : form62 x < 0)
    (h6 : form1340 x ≤ 0)
    (h7 : 0 ≤ form1452 x)
    : False := by
  unfold form719 form689 form524 form519 form115 form62 form1340 form1452 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 327 would falsify these necessary sign disjuncts. -/
theorem conflict327 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form689 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form429 x)
    (h4 : 0 < form246 x)
    (h5 : form62 x < 0)
    (h6 : 0 < form41 x)
    (h7 : form1526 x ≤ 0)
    : False := by
  unfold form719 form689 form524 form429 form246 form62 form41 form1526 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 328 would falsify these necessary sign disjuncts. -/
theorem conflict328 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form689 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form246 x)
    (h4 : 0 < form179 x)
    (h5 : form62 x < 0)
    (h6 : 0 ≤ form1060 x)
    (h7 : form1356 x ≤ 0)
    : False := by
  unfold form719 form689 form524 form246 form179 form62 form1060 form1356 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 329 would falsify these necessary sign disjuncts. -/
theorem conflict329 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form689 x)
    (h2 : 0 < form519 x)
    (h3 : 0 < form515 x)
    (h4 : 0 < form246 x)
    (h5 : form115 x < 0)
    (h6 : form78 x < 0)
    (h7 : form1572 x ≤ 0)
    : False := by
  unfold form719 form689 form519 form515 form246 form115 form78 form1572 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 330 would falsify these necessary sign disjuncts. -/
theorem conflict330 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form624 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form519 x)
    (h4 : 0 < form463 x)
    (h5 : 0 < form429 x)
    (h6 : form115 x < 0)
    (h7 : form1042 x ≤ 0)
    : False := by
  unfold form719 form624 form522 form519 form463 form429 form115 form1042 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 331 would falsify these necessary sign disjuncts. -/
theorem conflict331 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form624 x)
    (h2 : 0 < form519 x)
    (h3 : 0 < form429 x)
    (h4 : 0 < form246 x)
    (h5 : 0 < form179 x)
    (h6 : form115 x < 0)
    (h7 : form1390 x ≤ 0)
    : False := by
  unfold form719 form624 form519 form429 form246 form179 form115 form1390 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 332 would falsify these necessary sign disjuncts. -/
theorem conflict332 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form524 x)
    (h2 : 0 < form429 x)
    (h3 : 0 < form246 x)
    (h4 : form62 x < 0)
    (h5 : 0 < form41 x)
    (h6 : 0 ≤ form1066 x)
    (h7 : form1620 x ≤ 0)
    : False := by
  unfold form719 form524 form429 form246 form62 form41 form1066 form1620 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 333 would falsify these necessary sign disjuncts. -/
theorem conflict333 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form524 x)
    (h2 : form404 x < 0)
    (h3 : 0 < form246 x)
    (h4 : form115 x < 0)
    (h5 : 0 ≤ form1066 x)
    (h6 : 0 ≤ form1527 x)
    (h7 : form1733 x ≤ 0)
    : False := by
  unfold form719 form524 form404 form246 form115 form1066 form1527 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 334 would falsify these necessary sign disjuncts. -/
theorem conflict334 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form519 x)
    (h2 : 0 < form515 x)
    (h3 : form464 x < 0)
    (h4 : 0 < form246 x)
    (h5 : form132 x < 0)
    (h6 : form115 x < 0)
    (h7 : 0 ≤ form1610 x)
    : False := by
  unfold form719 form519 form515 form464 form246 form132 form115 form1610 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 335 would falsify these necessary sign disjuncts. -/
theorem conflict335 (x : Fin 35 → ℝ)
    (h0 : 0 < form689 x)
    (h1 : 0 < form524 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form519 x)
    (h4 : 0 < form463 x)
    (h5 : form78 x < 0)
    (h6 : form62 x < 0)
    (h7 : form1175 x ≤ 0)
    : False := by
  unfold form689 form524 form522 form519 form463 form78 form62 form1175 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 336 would falsify these necessary sign disjuncts. -/
theorem conflict336 (x : Fin 35 → ℝ)
    (h0 : 0 < form624 x)
    (h1 : 0 < form620 x)
    (h2 : 0 < form615 x)
    (h3 : 0 < form510 x)
    (h4 : 0 < form429 x)
    (h5 : form62 x < 0)
    (h6 : 0 ≤ form1084 x)
    (h7 : form1108 x ≤ 0)
    : False := by
  unfold form624 form620 form615 form510 form429 form62 form1084 form1108 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 337 would falsify these necessary sign disjuncts. -/
theorem conflict337 (x : Fin 35 → ℝ)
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

/-- Falsifying clause 338 would falsify these necessary sign disjuncts. -/
theorem conflict338 (x : Fin 35 → ℝ)
    (h0 : 0 < form524 x)
    (h1 : 0 < form522 x)
    (h2 : 0 < form519 x)
    (h3 : 0 < form515 x)
    (h4 : 0 < form246 x)
    (h5 : 0 < form179 x)
    (h6 : 0 ≤ form1504 x)
    (h7 : form1596 x ≤ 0)
    : False := by
  unfold form524 form522 form519 form515 form246 form179 form1504 form1596 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 339 would falsify these necessary sign disjuncts. -/
theorem conflict339 (x : Fin 35 → ℝ)
    (h0 : 0 < form524 x)
    (h1 : 0 < form515 x)
    (h2 : 0 < form246 x)
    (h3 : form1057 x ≤ 0)
    (h4 : 0 ≤ form1066 x)
    (h5 : 0 ≤ form1504 x)
    (h6 : form1612 x ≤ 0)
    (h7 : form1733 x ≤ 0)
    : False := by
  unfold form524 form515 form246 form1057 form1066 form1504 form1612 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 340 would falsify these necessary sign disjuncts. -/
theorem conflict340 (x : Fin 35 → ℝ)
    (h0 : 0 < form522 x)
    (h1 : 0 < form519 x)
    (h2 : 0 < form515 x)
    (h3 : form464 x < 0)
    (h4 : 0 < form463 x)
    (h5 : 0 < form246 x)
    (h6 : form132 x < 0)
    (h7 : 0 ≤ form1754 x)
    : False := by
  unfold form522 form519 form515 form464 form463 form246 form132 form1754 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 341 would falsify these necessary sign disjuncts. -/
theorem conflict341 (x : Fin 35 → ℝ)
    (h0 : 0 < form522 x)
    (h1 : 0 < form519 x)
    (h2 : 0 < form515 x)
    (h3 : 0 < form463 x)
    (h4 : 0 < form429 x)
    (h5 : 0 < form246 x)
    (h6 : form132 x < 0)
    (h7 : form1146 x ≤ 0)
    : False := by
  unfold form522 form519 form515 form463 form429 form246 form132 form1146 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 342 would falsify these necessary sign disjuncts. -/
theorem conflict342 (x : Fin 35 → ℝ)
    (h0 : 0 < form522 x)
    (h1 : 0 < form519 x)
    (h2 : 0 < form515 x)
    (h3 : 0 < form429 x)
    (h4 : 0 < form246 x)
    (h5 : form132 x < 0)
    (h6 : form1401 x ≤ 0)
    (h7 : 0 ≤ form1704 x)
    : False := by
  unfold form522 form519 form515 form429 form246 form132 form1401 form1704 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 343 would falsify these necessary sign disjuncts. -/
theorem conflict343 (x : Fin 35 → ℝ)
    (h0 : form464 x < 0)
    (h1 : 0 < form429 x)
    (h2 : 0 < form246 x)
    (h3 : 0 < form179 x)
    (h4 : form883 x ≤ 0)
    (h5 : 0 ≤ form1065 x)
    (h6 : form1356 x ≤ 0)
    (h7 : 0 ≤ form1504 x)
    : False := by
  unfold form464 form429 form246 form179 form883 form1065 form1356 form1504 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 344 would falsify these necessary sign disjuncts. -/
theorem conflict344 (x : Fin 35 → ℝ)
    (h0 : 0 < form429 x)
    (h1 : form404 x < 0)
    (h2 : 0 < form246 x)
    (h3 : 0 < form179 x)
    (h4 : form115 x < 0)
    (h5 : form78 x < 0)
    (h6 : 0 ≤ form1060 x)
    (h7 : 0 ≤ form1704 x)
    : False := by
  unfold form429 form404 form246 form179 form115 form78 form1060 form1704 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 345 would falsify these necessary sign disjuncts. -/
theorem conflict345 (x : Fin 35 → ℝ)
    (h0 : 0 < form429 x)
    (h1 : 0 < form246 x)
    (h2 : 0 < form175 x)
    (h3 : 0 < form159 x)
    (h4 : 0 < form61 x)
    (h5 : 0 ≤ form1108 x)
    (h6 : form1348 x ≤ 0)
    (h7 : 0 ≤ form1704 x)
    : False := by
  unfold form429 form246 form175 form159 form61 form1108 form1348 form1704 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 346 would falsify these necessary sign disjuncts. -/
theorem conflict346 (x : Fin 35 → ℝ)
    (h0 : 0 < form429 x)
    (h1 : 0 < form246 x)
    (h2 : 0 < form77 x)
    (h3 : 0 < form39 x)
    (h4 : 0 ≤ form1066 x)
    (h5 : 0 ≤ form1068 x)
    (h6 : form1348 x ≤ 0)
    (h7 : 0 ≤ form1704 x)
    : False := by
  unfold form429 form246 form77 form39 form1066 form1068 form1348 form1704 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 347 would falsify these necessary sign disjuncts. -/
theorem conflict347 (x : Fin 35 → ℝ)
    (h0 : 0 < form1772 x)
    (h1 : 0 < form1577 x)
    (h2 : form1401 x < 0)
    (h3 : form956 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form524 x)
    (h7 : form62 x < 0)
    (h8 : form1578 x ≤ 0)
    : False := by
  unfold form1772 form1577 form1401 form956 form731 form719 form524 form62 form1578 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 348 would falsify these necessary sign disjuncts. -/
theorem conflict348 (x : Fin 35 → ℝ)
    (h0 : 0 < form1772 x)
    (h1 : 0 < form1577 x)
    (h2 : form956 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form524 x)
    (h6 : form62 x < 0)
    (h7 : form1401 x ≤ 0)
    (h8 : form1578 x ≤ 0)
    : False := by
  unfold form1772 form1577 form956 form731 form719 form524 form62 form1401 form1578 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 349 would falsify these necessary sign disjuncts. -/
theorem conflict349 (x : Fin 35 → ℝ)
    (h0 : form1734 x < 0)
    (h1 : form922 x < 0)
    (h2 : 0 < form615 x)
    (h3 : 0 < form510 x)
    (h4 : 0 < form429 x)
    (h5 : 0 < form246 x)
    (h6 : form62 x < 0)
    (h7 : form1370 x ≤ 0)
    (h8 : 0 ≤ form1612 x)
    : False := by
  unfold form1734 form922 form615 form510 form429 form246 form62 form1370 form1612 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 350 would falsify these necessary sign disjuncts. -/
theorem conflict350 (x : Fin 35 → ℝ)
    (h0 : form1734 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form429 x)
    (h4 : 0 < form246 x)
    (h5 : form62 x < 0)
    (h6 : 0 < form41 x)
    (h7 : 0 ≤ form1066 x)
    (h8 : form1215 x ≤ 0)
    : False := by
  unfold form1734 form719 form524 form429 form246 form62 form41 form1066 form1215 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 351 would falsify these necessary sign disjuncts. -/
theorem conflict351 (x : Fin 35 → ℝ)
    (h0 : form1733 x < 0)
    (h1 : 0 < form1732 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form515 x)
    (h5 : 0 < form246 x)
    (h6 : form132 x < 0)
    (h7 : form1401 x ≤ 0)
    (h8 : 0 ≤ form1480 x)
    : False := by
  unfold form1733 form1732 form524 form522 form515 form246 form132 form1401 form1480 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 352 would falsify these necessary sign disjuncts. -/
theorem conflict352 (x : Fin 35 → ℝ)
    (h0 : form1733 x < 0)
    (h1 : form1401 x < 0)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form515 x)
    (h5 : 0 < form246 x)
    (h6 : form132 x < 0)
    (h7 : 0 ≤ form1480 x)
    (h8 : 0 ≤ form1732 x)
    : False := by
  unfold form1733 form1401 form524 form522 form515 form246 form132 form1480 form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 353 would falsify these necessary sign disjuncts. -/
theorem conflict353 (x : Fin 35 → ℝ)
    (h0 : form1733 x < 0)
    (h1 : form1201 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form524 x)
    (h4 : form62 x < 0)
    (h5 : form1340 x ≤ 0)
    (h6 : 0 ≤ form1356 x)
    (h7 : 0 ≤ form1401 x)
    (h8 : form1578 x ≤ 0)
    : False := by
  unfold form1733 form1201 form731 form524 form62 form1340 form1356 form1401 form1578 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 354 would falsify these necessary sign disjuncts. -/
theorem conflict354 (x : Fin 35 → ℝ)
    (h0 : form1733 x < 0)
    (h1 : 0 < form524 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form515 x)
    (h4 : form1044 x ≤ 0)
    (h5 : form1401 x ≤ 0)
    (h6 : 0 ≤ form1596 x)
    (h7 : form1684 x ≤ 0)
    (h8 : 0 ≤ form1732 x)
    : False := by
  unfold form1733 form524 form522 form515 form1044 form1401 form1596 form1684 form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 3 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 2 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 355 would falsify these necessary sign disjuncts. -/
theorem conflict355 (x : Fin 35 → ℝ)
    (h0 : 0 < form1732 x)
    (h1 : form1401 x < 0)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form515 x)
    (h5 : 0 < form246 x)
    (h6 : form132 x < 0)
    (h7 : 0 ≤ form1480 x)
    (h8 : form1733 x ≤ 0)
    : False := by
  unfold form1732 form1401 form524 form522 form515 form246 form132 form1480 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 356 would falsify these necessary sign disjuncts. -/
theorem conflict356 (x : Fin 35 → ℝ)
    (h0 : 0 < form1732 x)
    (h1 : form1330 x < 0)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form515 x)
    (h5 : 0 < form463 x)
    (h6 : form132 x < 0)
    (h7 : form1733 x ≤ 0)
    (h8 : 0 ≤ form1778 x)
    : False := by
  unfold form1732 form1330 form524 form522 form515 form463 form132 form1733 form1778 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 357 would falsify these necessary sign disjuncts. -/
theorem conflict357 (x : Fin 35 → ℝ)
    (h0 : 0 < form1732 x)
    (h1 : form1024 x < 0)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form515 x)
    (h5 : 0 < form463 x)
    (h6 : 0 ≤ form1068 x)
    (h7 : form1108 x ≤ 0)
    (h8 : form1733 x ≤ 0)
    : False := by
  unfold form1732 form1024 form524 form522 form515 form463 form1068 form1108 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 2 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 2 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 358 would falsify these necessary sign disjuncts. -/
theorem conflict358 (x : Fin 35 → ℝ)
    (h0 : 0 < form1732 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 ≤ form978 x)
    (h6 : 0 ≤ form1346 x)
    (h7 : form1356 x ≤ 0)
    (h8 : 0 ≤ form1436 x)
    : False := by
  unfold form1732 form731 form729 form524 form522 form978 form1346 form1356 form1436 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 359 would falsify these necessary sign disjuncts. -/
theorem conflict359 (x : Fin 35 → ℝ)
    (h0 : 0 < form1732 x)
    (h1 : 0 < form524 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form515 x)
    (h4 : 0 < form463 x)
    (h5 : 0 < form41 x)
    (h6 : form1076 x ≤ 0)
    (h7 : 0 ≤ form1100 x)
    (h8 : form1733 x ≤ 0)
    : False := by
  unfold form1732 form524 form522 form515 form463 form41 form1076 form1100 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 3 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 2 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 360 would falsify these necessary sign disjuncts. -/
theorem conflict360 (x : Fin 35 → ℝ)
    (h0 : 0 < form1732 x)
    (h1 : 0 < form524 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form515 x)
    (h4 : 0 < form463 x)
    (h5 : form1024 x ≤ 0)
    (h6 : 0 ≤ form1068 x)
    (h7 : form1108 x ≤ 0)
    (h8 : form1733 x ≤ 0)
    : False := by
  unfold form1732 form524 form522 form515 form463 form1024 form1068 form1108 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 2 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 361 would falsify these necessary sign disjuncts. -/
theorem conflict361 (x : Fin 35 → ℝ)
    (h0 : 0 < form1732 x)
    (h1 : 0 < form524 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form515 x)
    (h4 : 0 < form246 x)
    (h5 : 0 < form179 x)
    (h6 : 0 ≤ form1504 x)
    (h7 : form1596 x ≤ 0)
    (h8 : form1733 x ≤ 0)
    : False := by
  unfold form1732 form524 form522 form515 form246 form179 form1504 form1596 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 362 would falsify these necessary sign disjuncts. -/
theorem conflict362 (x : Fin 35 → ℝ)
    (h0 : 0 < form1732 x)
    (h1 : 0 < form524 x)
    (h2 : 0 < form515 x)
    (h3 : form464 x < 0)
    (h4 : 0 < form246 x)
    (h5 : form132 x < 0)
    (h6 : 0 ≤ form1504 x)
    (h7 : form1649 x ≤ 0)
    (h8 : form1733 x ≤ 0)
    : False := by
  unfold form1732 form524 form515 form464 form246 form132 form1504 form1649 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 363 would falsify these necessary sign disjuncts. -/
theorem conflict363 (x : Fin 35 → ℝ)
    (h0 : 0 < form1577 x)
    (h1 : form955 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form313 x)
    (h5 : 0 < form246 x)
    (h6 : form1425 x ≤ 0)
    (h7 : 0 ≤ form1480 x)
    (h8 : form1578 x ≤ 0)
    : False := by
  unfold form1577 form955 form731 form719 form313 form246 form1425 form1480 form1578 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 364 would falsify these necessary sign disjuncts. -/
theorem conflict364 (x : Fin 35 → ℝ)
    (h0 : 0 < form1577 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form524 x)
    (h4 : form62 x < 0)
    (h5 : 0 < form41 x)
    (h6 : 0 ≤ form1306 x)
    (h7 : form1401 x ≤ 0)
    (h8 : form1578 x ≤ 0)
    : False := by
  unfold form1577 form731 form719 form524 form62 form41 form1306 form1401 form1578 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 2 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 365 would falsify these necessary sign disjuncts. -/
theorem conflict365 (x : Fin 35 → ℝ)
    (h0 : 0 < form1577 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form524 x)
    (h4 : form62 x < 0)
    (h5 : 0 < form41 x)
    (h6 : form1578 x ≤ 0)
    (h7 : form1596 x ≤ 0)
    (h8 : 0 ≤ form1668 x)
    : False := by
  unfold form1577 form731 form719 form524 form62 form41 form1578 form1596 form1668 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 366 would falsify these necessary sign disjuncts. -/
theorem conflict366 (x : Fin 35 → ℝ)
    (h0 : form1565 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form689 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form519 x)
    (h5 : 0 < form246 x)
    (h6 : 0 < form179 x)
    (h7 : form115 x < 0)
    (h8 : form62 x < 0)
    : False := by
  unfold form1565 form719 form689 form524 form519 form246 form179 form115 form62 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 367 would falsify these necessary sign disjuncts. -/
theorem conflict367 (x : Fin 35 → ℝ)
    (h0 : 0 < form1486 x)
    (h1 : form1201 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form522 x)
    (h4 : form62 x < 0)
    (h5 : 0 < form20 x)
    (h6 : form1378 x ≤ 0)
    (h7 : form1684 x ≤ 0)
    (h8 : 0 ≤ form1732 x)
    : False := by
  unfold form1486 form1201 form731 form522 form62 form20 form1378 form1684 form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 368 would falsify these necessary sign disjuncts. -/
theorem conflict368 (x : Fin 35 → ℝ)
    (h0 : 0 < form1452 x)
    (h1 : form1201 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form524 x)
    (h5 : form62 x < 0)
    (h6 : form1356 x ≤ 0)
    (h7 : 0 ≤ form1401 x)
    (h8 : form1578 x ≤ 0)
    : False := by
  unfold form1452 form1201 form731 form719 form524 form62 form1356 form1401 form1578 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 369 would falsify these necessary sign disjuncts. -/
theorem conflict369 (x : Fin 35 → ℝ)
    (h0 : form1436 x < 0)
    (h1 : 0 < form979 x)
    (h2 : 0 < form519 x)
    (h3 : form62 x < 0)
    (h4 : 0 ≤ form1044 x)
    (h5 : 0 ≤ form1068 x)
    (h6 : form1108 x ≤ 0)
    (h7 : 0 ≤ form1356 x)
    (h8 : form1734 x ≤ 0)
    : False := by
  unfold form1436 form979 form519 form62 form1044 form1068 form1108 form1356 form1734 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 370 would falsify these necessary sign disjuncts. -/
theorem conflict370 (x : Fin 35 → ℝ)
    (h0 : form1344 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : form115 x < 0)
    (h7 : form1401 x ≤ 0)
    (h8 : 0 ≤ form1551 x)
    : False := by
  unfold form1344 form731 form729 form719 form524 form522 form115 form1401 form1551 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 371 would falsify these necessary sign disjuncts. -/
theorem conflict371 (x : Fin 35 → ℝ)
    (h0 : form1225 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form524 x)
    (h3 : form62 x < 0)
    (h4 : form1340 x ≤ 0)
    (h5 : 0 ≤ form1356 x)
    (h6 : 0 ≤ form1425 x)
    (h7 : form1578 x ≤ 0)
    (h8 : form1733 x ≤ 0)
    : False := by
  unfold form1225 form731 form524 form62 form1340 form1356 form1425 form1578 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 372 would falsify these necessary sign disjuncts. -/
theorem conflict372 (x : Fin 35 → ℝ)
    (h0 : form1201 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form524 x)
    (h4 : form62 x < 0)
    (h5 : form1356 x ≤ 0)
    (h6 : 0 ≤ form1401 x)
    (h7 : 0 ≤ form1452 x)
    (h8 : form1578 x ≤ 0)
    : False := by
  unfold form1201 form731 form719 form524 form62 form1356 form1401 form1452 form1578 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 373 would falsify these necessary sign disjuncts. -/
theorem conflict373 (x : Fin 35 → ℝ)
    (h0 : form1135 x < 0)
    (h1 : 0 < form624 x)
    (h2 : 0 < form522 x)
    (h3 : form464 x < 0)
    (h4 : 0 < form463 x)
    (h5 : 0 < form429 x)
    (h6 : form78 x < 0)
    (h7 : form62 x < 0)
    (h8 : 0 < form41 x)
    : False := by
  unfold form1135 form624 form522 form464 form463 form429 form78 form62 form41 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 374 would falsify these necessary sign disjuncts. -/
theorem conflict374 (x : Fin 35 → ℝ)
    (h0 : 0 < form1069 x)
    (h1 : form1024 x < 0)
    (h2 : 0 < form719 x)
    (h3 : 0 < form519 x)
    (h4 : 0 < form515 x)
    (h5 : 0 < form510 x)
    (h6 : form115 x < 0)
    (h7 : form1108 x ≤ 0)
    (h8 : 0 ≤ form1378 x)
    : False := by
  unfold form1069 form1024 form719 form519 form515 form510 form115 form1108 form1378 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 375 would falsify these necessary sign disjuncts. -/
theorem conflict375 (x : Fin 35 → ℝ)
    (h0 : 0 < form1069 x)
    (h1 : 0 < form719 x)
    (h2 : 0 < form519 x)
    (h3 : 0 < form515 x)
    (h4 : 0 < form510 x)
    (h5 : form115 x < 0)
    (h6 : form1024 x ≤ 0)
    (h7 : form1108 x ≤ 0)
    (h8 : 0 ≤ form1378 x)
    : False := by
  unfold form1069 form719 form519 form515 form510 form115 form1024 form1108 form1378 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 376 would falsify these necessary sign disjuncts. -/
theorem conflict376 (x : Fin 35 → ℝ)
    (h0 : 0 < form1066 x)
    (h1 : 0 < form734 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form719 x)
    (h4 : 0 ≤ form808 x)
    (h5 : 0 ≤ form909 x)
    (h6 : form1065 x ≤ 0)
    (h7 : form1068 x ≤ 0)
    (h8 : form1486 x ≤ 0)
    : False := by
  unfold form1066 form734 form731 form719 form808 form909 form1065 form1068 form1486 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 377 would falsify these necessary sign disjuncts. -/
theorem conflict377 (x : Fin 35 → ℝ)
    (h0 : form970 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form615 x)
    (h3 : 0 < form510 x)
    (h4 : 0 < form429 x)
    (h5 : 0 < form246 x)
    (h6 : 0 < form179 x)
    (h7 : form115 x < 0)
    (h8 : form1028 x ≤ 0)
    : False := by
  unfold form970 form719 form615 form510 form429 form246 form179 form115 form1028 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 378 would falsify these necessary sign disjuncts. -/
theorem conflict378 (x : Fin 35 → ℝ)
    (h0 : 0 < form959 x)
    (h1 : 0 < form734 x)
    (h2 : 0 < form620 x)
    (h3 : 0 ≤ form843 x)
    (h4 : 0 ≤ form909 x)
    (h5 : 0 ≤ form1066 x)
    (h6 : 0 ≤ form1068 x)
    (h7 : 0 ≤ form1191 x)
    (h8 : form1252 x ≤ 0)
    : False := by
  unfold form959 form734 form620 form843 form909 form1066 form1068 form1191 form1252 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 2 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 379 would falsify these necessary sign disjuncts. -/
theorem conflict379 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : form1356 x ≤ 0)
    (h7 : form1401 x ≤ 0)
    (h8 : 0 ≤ form1551 x)
    : False := by
  unfold form731 form729 form719 form717 form524 form522 form1356 form1401 form1551 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 380 would falsify these necessary sign disjuncts. -/
theorem conflict380 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form717 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form519 x)
    (h6 : form1340 x ≤ 0)
    (h7 : form1401 x ≤ 0)
    (h8 : 0 ≤ form1504 x)
    : False := by
  unfold form731 form729 form717 form524 form522 form519 form1340 form1401 form1504 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 381 would falsify these necessary sign disjuncts. -/
theorem conflict381 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form689 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form463 x)
    (h5 : 0 < form429 x)
    (h6 : form62 x < 0)
    (h7 : 0 < form41 x)
    (h8 : form1224 x ≤ 0)
    : False := by
  unfold form719 form689 form524 form522 form463 form429 form62 form41 form1224 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 382 would falsify these necessary sign disjuncts. -/
theorem conflict382 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form689 x)
    (h2 : 0 < form519 x)
    (h3 : 0 < form515 x)
    (h4 : form464 x < 0)
    (h5 : 0 < form246 x)
    (h6 : form132 x < 0)
    (h7 : form62 x < 0)
    (h8 : 0 ≤ form1665 x)
    : False := by
  unfold form719 form689 form519 form515 form464 form246 form132 form62 form1665 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 383 would falsify these necessary sign disjuncts. -/
theorem conflict383 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form689 x)
    (h2 : 0 < form519 x)
    (h3 : 0 < form515 x)
    (h4 : 0 < form246 x)
    (h5 : form115 x < 0)
    (h6 : form78 x < 0)
    (h7 : form62 x < 0)
    (h8 : form1644 x ≤ 0)
    : False := by
  unfold form719 form689 form519 form515 form246 form115 form78 form62 form1644 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 384 would falsify these necessary sign disjuncts. -/
theorem conflict384 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form615 x)
    (h2 : 0 < form510 x)
    (h3 : 0 < form429 x)
    (h4 : 0 < form246 x)
    (h5 : 0 < form179 x)
    (h6 : form115 x < 0)
    (h7 : form970 x ≤ 0)
    (h8 : form1028 x ≤ 0)
    : False := by
  unfold form719 form615 form510 form429 form246 form179 form115 form970 form1028 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 385 would falsify these necessary sign disjuncts. -/
theorem conflict385 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form524 x)
    (h2 : 0 < form515 x)
    (h3 : 0 < form246 x)
    (h4 : form80 x < 0)
    (h5 : 0 < form61 x)
    (h6 : form1044 x ≤ 0)
    (h7 : 0 ≤ form1124 x)
    (h8 : form1733 x ≤ 0)
    : False := by
  unfold form719 form524 form515 form246 form80 form61 form1044 form1124 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 386 would falsify these necessary sign disjuncts. -/
theorem conflict386 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form524 x)
    (h2 : 0 < form429 x)
    (h3 : 0 < form246 x)
    (h4 : form62 x < 0)
    (h5 : 0 < form41 x)
    (h6 : 0 ≤ form1066 x)
    (h7 : form1215 x ≤ 0)
    (h8 : form1734 x ≤ 0)
    : False := by
  unfold form719 form524 form429 form246 form62 form41 form1066 form1215 form1734 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 387 would falsify these necessary sign disjuncts. -/
theorem conflict387 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form522 x)
    (h2 : 0 < form519 x)
    (h3 : 0 < form515 x)
    (h4 : 0 < form463 x)
    (h5 : 0 < form246 x)
    (h6 : form132 x < 0)
    (h7 : form115 x < 0)
    (h8 : form1090 x ≤ 0)
    : False := by
  unfold form719 form522 form519 form515 form463 form246 form132 form115 form1090 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 388 would falsify these necessary sign disjuncts. -/
theorem conflict388 (x : Fin 35 → ℝ)
    (h0 : 0 < form524 x)
    (h1 : 0 < form522 x)
    (h2 : 0 < form519 x)
    (h3 : 0 < form515 x)
    (h4 : 0 < form246 x)
    (h5 : 0 < form179 x)
    (h6 : 0 < form175 x)
    (h7 : 0 ≤ form1504 x)
    (h8 : form1580 x ≤ 0)
    : False := by
  unfold form524 form522 form519 form515 form246 form179 form175 form1504 form1580 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 389 would falsify these necessary sign disjuncts. -/
theorem conflict389 (x : Fin 35 → ℝ)
    (h0 : 0 < form524 x)
    (h1 : 0 < form522 x)
    (h2 : 0 < form463 x)
    (h3 : 0 < form429 x)
    (h4 : 0 < form179 x)
    (h5 : 0 < form111 x)
    (h6 : form62 x < 0)
    (h7 : form1348 x ≤ 0)
    (h8 : 0 ≤ form1649 x)
    : False := by
  unfold form524 form522 form463 form429 form179 form111 form62 form1348 form1649 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 390 would falsify these necessary sign disjuncts. -/
theorem conflict390 (x : Fin 35 → ℝ)
    (h0 : 0 < form524 x)
    (h1 : 0 < form515 x)
    (h2 : 0 < form429 x)
    (h3 : 0 < form246 x)
    (h4 : 0 < form229 x)
    (h5 : 0 ≤ form1066 x)
    (h6 : form1612 x ≤ 0)
    (h7 : 0 ≤ form1704 x)
    (h8 : form1733 x ≤ 0)
    : False := by
  unfold form524 form515 form429 form246 form229 form1066 form1612 form1704 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 391 would falsify these necessary sign disjuncts. -/
theorem conflict391 (x : Fin 35 → ℝ)
    (h0 : 0 < form524 x)
    (h1 : form464 x < 0)
    (h2 : 0 < form463 x)
    (h3 : 0 < form429 x)
    (h4 : 0 < form179 x)
    (h5 : form62 x < 0)
    (h6 : 0 < form18 x)
    (h7 : form1028 x ≤ 0)
    (h8 : 0 ≤ form1068 x)
    : False := by
  unfold form524 form464 form463 form429 form179 form62 form18 form1028 form1068 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 2 * h7 + 2 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 392 would falsify these necessary sign disjuncts. -/
theorem conflict392 (x : Fin 35 → ℝ)
    (h0 : 0 < form524 x)
    (h1 : 0 < form429 x)
    (h2 : form404 x < 0)
    (h3 : 0 < form246 x)
    (h4 : form115 x < 0)
    (h5 : 0 ≤ form1066 x)
    (h6 : form1340 x ≤ 0)
    (h7 : 0 ≤ form1436 x)
    (h8 : 0 ≤ form1704 x)
    : False := by
  unfold form524 form429 form404 form246 form115 form1066 form1340 form1436 form1704 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 393 would falsify these necessary sign disjuncts. -/
theorem conflict393 (x : Fin 35 → ℝ)
    (h0 : 0 < form515 x)
    (h1 : 0 < form246 x)
    (h2 : 0 < form41 x)
    (h3 : 0 ≤ form1065 x)
    (h4 : form1240 x ≤ 0)
    (h5 : 0 ≤ form1340 x)
    (h6 : 0 ≤ form1518 x)
    (h7 : form1604 x ≤ 0)
    (h8 : form1716 x ≤ 0)
    : False := by
  unfold form515 form246 form41 form1065 form1240 form1340 form1518 form1604 form1716 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 394 would falsify these necessary sign disjuncts. -/
theorem conflict394 (x : Fin 35 → ℝ)
    (h0 : form1734 x < 0)
    (h1 : 0 < form1577 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form429 x)
    (h5 : 0 < form246 x)
    (h6 : form62 x < 0)
    (h7 : 0 < form41 x)
    (h8 : form1470 x ≤ 0)
    (h9 : form1578 x ≤ 0)
    : False := by
  unfold form1734 form1577 form731 form719 form429 form246 form62 form41 form1470 form1578 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 395 would falsify these necessary sign disjuncts. -/
theorem conflict395 (x : Fin 35 → ℝ)
    (h0 : form1734 x < 0)
    (h1 : 0 < form620 x)
    (h2 : 0 < form615 x)
    (h3 : 0 < form510 x)
    (h4 : 0 < form429 x)
    (h5 : form62 x < 0)
    (h6 : 0 < form41 x)
    (h7 : form1076 x ≤ 0)
    (h8 : 0 ≤ form1116 x)
    (h9 : 0 ≤ form1733 x)
    : False := by
  unfold form1734 form620 form615 form510 form429 form62 form41 form1076 form1116 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 396 would falsify these necessary sign disjuncts. -/
theorem conflict396 (x : Fin 35 → ℝ)
    (h0 : form1734 x < 0)
    (h1 : 0 < form620 x)
    (h2 : 0 < form615 x)
    (h3 : 0 < form510 x)
    (h4 : 0 < form429 x)
    (h5 : form62 x < 0)
    (h6 : 0 < form41 x)
    (h7 : 0 ≤ form1084 x)
    (h8 : form1108 x ≤ 0)
    (h9 : 0 ≤ form1733 x)
    : False := by
  unfold form1734 form620 form615 form510 form429 form62 form41 form1084 form1108 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 397 would falsify these necessary sign disjuncts. -/
theorem conflict397 (x : Fin 35 → ℝ)
    (h0 : form1733 x < 0)
    (h1 : 0 < form1732 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : form1340 x ≤ 0)
    (h8 : form1401 x ≤ 0)
    (h9 : 0 ≤ form1504 x)
    : False := by
  unfold form1733 form1732 form731 form729 form717 form524 form522 form1340 form1401 form1504 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 398 would falsify these necessary sign disjuncts. -/
theorem conflict398 (x : Fin 35 → ℝ)
    (h0 : form1733 x < 0)
    (h1 : form1201 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form524 x)
    (h5 : form62 x < 0)
    (h6 : form1340 x ≤ 0)
    (h7 : 0 ≤ form1401 x)
    (h8 : 0 ≤ form1452 x)
    (h9 : form1578 x ≤ 0)
    : False := by
  unfold form1733 form1201 form731 form719 form524 form62 form1340 form1401 form1452 form1578 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 2 * h4 + 2 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 2 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 399 would falsify these necessary sign disjuncts. -/
theorem conflict399 (x : Fin 35 → ℝ)
    (h0 : form1733 x < 0)
    (h1 : form1046 x < 0)
    (h2 : 0 < form719 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form510 x)
    (h5 : 0 < form429 x)
    (h6 : 0 ≤ form1044 x)
    (h7 : form1215 x ≤ 0)
    (h8 : form1480 x ≤ 0)
    (h9 : 0 ≤ form1551 x)
    : False := by
  unfold form1733 form1046 form719 form524 form510 form429 form1044 form1215 form1480 form1551 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

#print axioms conflict399
end E827Upper.Hard34327199744
