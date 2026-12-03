module

public import Proof.HardForms
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace E827Upper.Hard34327199744
set_option maxHeartbeats 0
set_option maxRecDepth 20000

/-- Falsifying clause 200 would falsify these necessary sign disjuncts. -/
theorem conflict200 (x : Fin 35 → ℝ)
    (h0 : 0 < form1452 x)
    (h1 : 0 < form719 x)
    (h2 : 0 < form689 x)
    (h3 : 0 < form524 x)
    (h4 : form62 x < 0)
    (h5 : form1356 x ≤ 0)
    : False := by
  unfold form1452 form719 form689 form524 form62 form1356 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 201 would falsify these necessary sign disjuncts. -/
theorem conflict201 (x : Fin 35 → ℝ)
    (h0 : 0 < form1440 x)
    (h1 : 0 < form719 x)
    (h2 : 0 < form717 x)
    (h3 : 0 < form524 x)
    (h4 : form1356 x ≤ 0)
    (h5 : 0 ≤ form1732 x)
    : False := by
  unfold form1440 form719 form717 form524 form1356 form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 202 would falsify these necessary sign disjuncts. -/
theorem conflict202 (x : Fin 35 → ℝ)
    (h0 : 0 < form1440 x)
    (h1 : 0 < form717 x)
    (h2 : 0 < form429 x)
    (h3 : form404 x < 0)
    (h4 : form78 x < 0)
    (h5 : 0 ≤ form1704 x)
    : False := by
  unfold form1440 form717 form429 form404 form78 form1704 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 203 would falsify these necessary sign disjuncts. -/
theorem conflict203 (x : Fin 35 → ℝ)
    (h0 : form1378 x < 0)
    (h1 : form1201 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form522 x)
    (h4 : 0 ≤ form808 x)
    (h5 : 0 ≤ form1732 x)
    : False := by
  unfold form1378 form1201 form731 form522 form808 form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 204 would falsify these necessary sign disjuncts. -/
theorem conflict204 (x : Fin 35 → ℝ)
    (h0 : form1378 x < 0)
    (h1 : 0 < form522 x)
    (h2 : 0 < form519 x)
    (h3 : 0 < form463 x)
    (h4 : form1504 x ≤ 0)
    (h5 : 0 ≤ form1527 x)
    : False := by
  unfold form1378 form522 form519 form463 form1504 form1527 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 205 would falsify these necessary sign disjuncts. -/
theorem conflict205 (x : Fin 35 → ℝ)
    (h0 : 0 < form1356 x)
    (h1 : 0 < form689 x)
    (h2 : 0 < form524 x)
    (h3 : form62 x < 0)
    (h4 : form1340 x ≤ 0)
    (h5 : form1733 x ≤ 0)
    : False := by
  unfold form1356 form689 form524 form62 form1340 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 206 would falsify these necessary sign disjuncts. -/
theorem conflict206 (x : Fin 35 → ℝ)
    (h0 : 0 < form1356 x)
    (h1 : 0 < form429 x)
    (h2 : form78 x < 0)
    (h3 : form62 x < 0)
    (h4 : 0 < form41 x)
    (h5 : form1620 x ≤ 0)
    : False := by
  unfold form1356 form429 form78 form62 form41 form1620 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 207 would falsify these necessary sign disjuncts. -/
theorem conflict207 (x : Fin 35 → ℝ)
    (h0 : form1356 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form689 x)
    (h3 : 0 < form524 x)
    (h4 : form62 x < 0)
    (h5 : 0 ≤ form1452 x)
    : False := by
  unfold form1356 form719 form689 form524 form62 form1452 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 208 would falsify these necessary sign disjuncts. -/
theorem conflict208 (x : Fin 35 → ℝ)
    (h0 : form1151 x < 0)
    (h1 : 0 < form524 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form519 x)
    (h4 : 0 < form463 x)
    (h5 : form78 x < 0)
    : False := by
  unfold form1151 form524 form522 form519 form463 form78 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 209 would falsify these necessary sign disjuncts. -/
theorem conflict209 (x : Fin 35 → ℝ)
    (h0 : 0 < form1096 x)
    (h1 : 0 < form429 x)
    (h2 : form404 x < 0)
    (h3 : 0 < form246 x)
    (h4 : 0 < form179 x)
    (h5 : 0 ≤ form1704 x)
    : False := by
  unfold form1096 form429 form404 form246 form179 form1704 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 210 would falsify these necessary sign disjuncts. -/
theorem conflict210 (x : Fin 35 → ℝ)
    (h0 : 0 < form1066 x)
    (h1 : 0 < form719 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form246 x)
    (h4 : form1239 x ≤ 0)
    (h5 : form1733 x ≤ 0)
    : False := by
  unfold form1066 form719 form524 form246 form1239 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 211 would falsify these necessary sign disjuncts. -/
theorem conflict211 (x : Fin 35 → ℝ)
    (h0 : 0 < form1066 x)
    (h1 : 0 < form429 x)
    (h2 : form404 x < 0)
    (h3 : 0 < form246 x)
    (h4 : 0 ≤ form1704 x)
    (h5 : form1732 x ≤ 0)
    : False := by
  unfold form1066 form429 form404 form246 form1704 form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 212 would falsify these necessary sign disjuncts. -/
theorem conflict212 (x : Fin 35 → ℝ)
    (h0 : form1065 x < 0)
    (h1 : form959 x < 0)
    (h2 : 0 < form615 x)
    (h3 : 0 < form510 x)
    (h4 : 0 ≤ form808 x)
    (h5 : form1068 x ≤ 0)
    : False := by
  unfold form1065 form959 form615 form510 form808 form1068 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 213 would falsify these necessary sign disjuncts. -/
theorem conflict213 (x : Fin 35 → ℝ)
    (h0 : form1065 x < 0)
    (h1 : 0 < form615 x)
    (h2 : 0 < form510 x)
    (h3 : 0 ≤ form808 x)
    (h4 : form959 x ≤ 0)
    (h5 : form1068 x ≤ 0)
    : False := by
  unfold form1065 form615 form510 form808 form959 form1068 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 214 would falsify these necessary sign disjuncts. -/
theorem conflict214 (x : Fin 35 → ℝ)
    (h0 : 0 < form1056 x)
    (h1 : 0 < form246 x)
    (h2 : 0 < form179 x)
    (h3 : form98 x < 0)
    (h4 : form1378 x ≤ 0)
    (h5 : 0 ≤ form1732 x)
    : False := by
  unfold form1056 form246 form179 form98 form1378 form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 215 would falsify these necessary sign disjuncts. -/
theorem conflict215 (x : Fin 35 → ℝ)
    (h0 : form1049 x < 0)
    (h1 : 0 < form524 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form519 x)
    (h4 : 0 < form463 x)
    (h5 : form115 x < 0)
    : False := by
  unfold form1049 form524 form522 form519 form463 form115 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 216 would falsify these necessary sign disjuncts. -/
theorem conflict216 (x : Fin 35 → ℝ)
    (h0 : form1046 x < 0)
    (h1 : 0 < form510 x)
    (h2 : 0 < form429 x)
    (h3 : 0 ≤ form1044 x)
    (h4 : form1215 x ≤ 0)
    (h5 : 0 ≤ form1239 x)
    : False := by
  unfold form1046 form510 form429 form1044 form1215 form1239 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 217 would falsify these necessary sign disjuncts. -/
theorem conflict217 (x : Fin 35 → ℝ)
    (h0 : form1037 x < 0)
    (h1 : 0 < form1029 x)
    (h2 : 0 < form515 x)
    (h3 : 0 < form510 x)
    (h4 : 0 < form504 x)
    (h5 : 0 < form388 x)
    : False := by
  unfold form1037 form1029 form515 form510 form504 form388 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 2 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 218 would falsify these necessary sign disjuncts. -/
theorem conflict218 (x : Fin 35 → ℝ)
    (h0 : form808 x < 0)
    (h1 : 0 < form524 x)
    (h2 : form62 x < 0)
    (h3 : 0 < form41 x)
    (h4 : 0 ≤ form1425 x)
    (h5 : form1649 x ≤ 0)
    : False := by
  unfold form808 form524 form62 form41 form1425 form1649 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 219 would falsify these necessary sign disjuncts. -/
theorem conflict219 (x : Fin 35 → ℝ)
    (h0 : form808 x < 0)
    (h1 : 0 < form444 x)
    (h2 : form62 x < 0)
    (h3 : 0 < form41 x)
    (h4 : 0 ≤ form1306 x)
    (h5 : form1578 x ≤ 0)
    : False := by
  unfold form808 form444 form62 form41 form1306 form1578 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 220 would falsify these necessary sign disjuncts. -/
theorem conflict220 (x : Fin 35 → ℝ)
    (h0 : 0 < form729 x)
    (h1 : 0 < form717 x)
    (h2 : 0 < form522 x)
    (h3 : 0 ≤ form956 x)
    (h4 : 0 ≤ form1065 x)
    (h5 : form1356 x ≤ 0)
    : False := by
  unfold form729 form717 form522 form956 form1065 form1356 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 221 would falsify these necessary sign disjuncts. -/
theorem conflict221 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form689 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form246 x)
    (h4 : form62 x < 0)
    (h5 : form1725 x ≤ 0)
    : False := by
  unfold form719 form689 form524 form246 form62 form1725 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 222 would falsify these necessary sign disjuncts. -/
theorem conflict222 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form689 x)
    (h2 : 0 < form524 x)
    (h3 : form62 x < 0)
    (h4 : form1356 x ≤ 0)
    (h5 : 0 ≤ form1452 x)
    : False := by
  unfold form719 form689 form524 form62 form1356 form1452 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 223 would falsify these necessary sign disjuncts. -/
theorem conflict223 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form624 x)
    (h2 : 0 < form519 x)
    (h3 : 0 < form429 x)
    (h4 : form115 x < 0)
    (h5 : form1034 x ≤ 0)
    : False := by
  unfold form719 form624 form519 form429 form115 form1034 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 224 would falsify these necessary sign disjuncts. -/
theorem conflict224 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form624 x)
    (h2 : 0 < form519 x)
    (h3 : form115 x < 0)
    (h4 : form1704 x ≤ 0)
    (h5 : 0 ≤ form1727 x)
    : False := by
  unfold form719 form624 form519 form115 form1704 form1727 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 225 would falsify these necessary sign disjuncts. -/
theorem conflict225 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form524 x)
    (h2 : 0 < form246 x)
    (h3 : 0 ≤ form1066 x)
    (h4 : form1239 x ≤ 0)
    (h5 : form1733 x ≤ 0)
    : False := by
  unfold form719 form524 form246 form1066 form1239 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 226 would falsify these necessary sign disjuncts. -/
theorem conflict226 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form522 x)
    (h2 : 0 < form519 x)
    (h3 : 0 < form463 x)
    (h4 : form115 x < 0)
    (h5 : form1050 x ≤ 0)
    : False := by
  unfold form719 form522 form519 form463 form115 form1050 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 227 would falsify these necessary sign disjuncts. -/
theorem conflict227 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form519 x)
    (h2 : 0 < form246 x)
    (h3 : 0 < form179 x)
    (h4 : form115 x < 0)
    (h5 : form1637 x ≤ 0)
    : False := by
  unfold form719 form519 form246 form179 form115 form1637 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 228 would falsify these necessary sign disjuncts. -/
theorem conflict228 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form519 x)
    (h2 : form115 x < 0)
    (h3 : 0 ≤ form1378 x)
    (h4 : form1504 x ≤ 0)
    (h5 : 0 ≤ form1527 x)
    : False := by
  unfold form719 form519 form115 form1378 form1504 form1527 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 229 would falsify these necessary sign disjuncts. -/
theorem conflict229 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : form62 x < 0)
    (h2 : 0 < form41 x)
    (h3 : 0 ≤ form1340 x)
    (h4 : form1604 x ≤ 0)
    (h5 : 0 ≤ form1786 x)
    : False := by
  unfold form719 form62 form41 form1340 form1604 form1786 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 230 would falsify these necessary sign disjuncts. -/
theorem conflict230 (x : Fin 35 → ℝ)
    (h0 : 0 < form624 x)
    (h1 : 0 < form429 x)
    (h2 : 0 < form229 x)
    (h3 : 0 ≤ form1065 x)
    (h4 : form1215 x ≤ 0)
    (h5 : form1733 x ≤ 0)
    : False := by
  unfold form624 form429 form229 form1065 form1215 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 231 would falsify these necessary sign disjuncts. -/
theorem conflict231 (x : Fin 35 → ℝ)
    (h0 : 0 < form524 x)
    (h1 : 0 < form522 x)
    (h2 : 0 < form519 x)
    (h3 : 0 < form463 x)
    (h4 : form115 x < 0)
    (h5 : form1049 x ≤ 0)
    : False := by
  unfold form524 form522 form519 form463 form115 form1049 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 232 would falsify these necessary sign disjuncts. -/
theorem conflict232 (x : Fin 35 → ℝ)
    (h0 : 0 < form524 x)
    (h1 : 0 < form522 x)
    (h2 : 0 < form519 x)
    (h3 : 0 < form463 x)
    (h4 : form78 x < 0)
    (h5 : form1151 x ≤ 0)
    : False := by
  unfold form524 form522 form519 form463 form78 form1151 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 233 would falsify these necessary sign disjuncts. -/
theorem conflict233 (x : Fin 35 → ℝ)
    (h0 : 0 < form524 x)
    (h1 : 0 < form522 x)
    (h2 : 0 < form463 x)
    (h3 : form404 x < 0)
    (h4 : 0 ≤ form1527 x)
    (h5 : form1733 x ≤ 0)
    : False := by
  unfold form524 form522 form463 form404 form1527 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 234 would falsify these necessary sign disjuncts. -/
theorem conflict234 (x : Fin 35 → ℝ)
    (h0 : 0 < form524 x)
    (h1 : 0 < form522 x)
    (h2 : 0 < form179 x)
    (h3 : form62 x < 0)
    (h4 : form1044 x ≤ 0)
    (h5 : 0 ≤ form1084 x)
    : False := by
  unfold form524 form522 form179 form62 form1044 form1084 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 235 would falsify these necessary sign disjuncts. -/
theorem conflict235 (x : Fin 35 → ℝ)
    (h0 : 0 < form524 x)
    (h1 : 0 < form522 x)
    (h2 : 0 < form179 x)
    (h3 : form62 x < 0)
    (h4 : form1596 x ≤ 0)
    (h5 : 0 ≤ form1612 x)
    : False := by
  unfold form524 form522 form179 form62 form1596 form1612 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 236 would falsify these necessary sign disjuncts. -/
theorem conflict236 (x : Fin 35 → ℝ)
    (h0 : 0 < form519 x)
    (h1 : 0 < form515 x)
    (h2 : form464 x < 0)
    (h3 : 0 < form246 x)
    (h4 : form132 x < 0)
    (h5 : 0 ≤ form1594 x)
    : False := by
  unfold form519 form515 form464 form246 form132 form1594 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 237 would falsify these necessary sign disjuncts. -/
theorem conflict237 (x : Fin 35 → ℝ)
    (h0 : 0 < form519 x)
    (h1 : 0 < form515 x)
    (h2 : form317 x < 0)
    (h3 : 0 < form246 x)
    (h4 : 0 ≤ form1504 x)
    (h5 : form1649 x ≤ 0)
    : False := by
  unfold form519 form515 form317 form246 form1504 form1649 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 238 would falsify these necessary sign disjuncts. -/
theorem conflict238 (x : Fin 35 → ℝ)
    (h0 : 0 < form463 x)
    (h1 : 0 < form429 x)
    (h2 : 0 < form111 x)
    (h3 : 0 < form60 x)
    (h4 : form1444 x ≤ 0)
    (h5 : 0 ≤ form1578 x)
    : False := by
  unfold form463 form429 form111 form60 form1444 form1578 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 239 would falsify these necessary sign disjuncts. -/
theorem conflict239 (x : Fin 35 → ℝ)
    (h0 : 0 < form429 x)
    (h1 : form404 x < 0)
    (h2 : form115 x < 0)
    (h3 : form78 x < 0)
    (h4 : 0 ≤ form1452 x)
    (h5 : 0 ≤ form1704 x)
    : False := by
  unfold form429 form404 form115 form78 form1452 form1704 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 240 would falsify these necessary sign disjuncts. -/
theorem conflict240 (x : Fin 35 → ℝ)
    (h0 : 0 < form429 x)
    (h1 : 0 < form313 x)
    (h2 : 0 < form246 x)
    (h3 : form132 x < 0)
    (h4 : form1425 x ≤ 0)
    (h5 : 0 ≤ form1704 x)
    : False := by
  unfold form429 form313 form246 form132 form1425 form1704 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 241 would falsify these necessary sign disjuncts. -/
theorem conflict241 (x : Fin 35 → ℝ)
    (h0 : 0 < form429 x)
    (h1 : 0 < form179 x)
    (h2 : 0 < form19 x)
    (h3 : 0 < form6 x)
    (h4 : form1036 x ≤ 0)
    (h5 : 0 ≤ form1116 x)
    : False := by
  unfold form429 form179 form19 form6 form1036 form1116 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 2 * h3 + 2 * h4 + 2 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 242 would falsify these necessary sign disjuncts. -/
theorem conflict242 (x : Fin 35 → ℝ)
    (h0 : 0 < form353 x)
    (h1 : 0 < form179 x)
    (h2 : 0 < form175 x)
    (h3 : 0 < form129 x)
    (h4 : form1428 x ≤ 0)
    (h5 : 0 ≤ form1578 x)
    : False := by
  unfold form353 form179 form175 form129 form1428 form1578 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 243 would falsify these necessary sign disjuncts. -/
theorem conflict243 (x : Fin 35 → ℝ)
    (h0 : form1733 x < 0)
    (h1 : 0 < form1577 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form246 x)
    (h5 : form1578 x ≤ 0)
    (h6 : form1693 x ≤ 0)
    : False := by
  unfold form1733 form1577 form731 form719 form246 form1578 form1693 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 244 would falsify these necessary sign disjuncts. -/
theorem conflict244 (x : Fin 35 → ℝ)
    (h0 : 0 < form1578 x)
    (h1 : 0 < form719 x)
    (h2 : 0 < form689 x)
    (h3 : 0 < form524 x)
    (h4 : form62 x < 0)
    (h5 : 0 < form41 x)
    (h6 : form1649 x ≤ 0)
    : False := by
  unfold form1578 form719 form689 form524 form62 form41 form1649 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 245 would falsify these necessary sign disjuncts. -/
theorem conflict245 (x : Fin 35 → ℝ)
    (h0 : 0 < form1577 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form246 x)
    (h4 : form1578 x ≤ 0)
    (h5 : form1693 x ≤ 0)
    (h6 : form1733 x ≤ 0)
    : False := by
  unfold form1577 form731 form719 form246 form1578 form1693 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 246 would falsify these necessary sign disjuncts. -/
theorem conflict246 (x : Fin 35 → ℝ)
    (h0 : 0 < form1577 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form719 x)
    (h3 : form62 x < 0)
    (h4 : 0 ≤ form808 x)
    (h5 : form1425 x ≤ 0)
    (h6 : form1578 x ≤ 0)
    : False := by
  unfold form1577 form731 form719 form62 form808 form1425 form1578 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 247 would falsify these necessary sign disjuncts. -/
theorem conflict247 (x : Fin 35 → ℝ)
    (h0 : 0 < form1577 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form522 x)
    (h3 : 0 ≤ form808 x)
    (h4 : form1378 x ≤ 0)
    (h5 : form1401 x ≤ 0)
    (h6 : 0 ≤ form1732 x)
    : False := by
  unfold form1577 form731 form522 form808 form1378 form1401 form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 248 would falsify these necessary sign disjuncts. -/
theorem conflict248 (x : Fin 35 → ℝ)
    (h0 : 0 < form1531 x)
    (h1 : form765 x < 0)
    (h2 : 0 < form757 x)
    (h3 : 0 < form756 x)
    (h4 : form750 x < 0)
    (h5 : form738 x < 0)
    (h6 : form735 x < 0)
    : False := by
  unfold form1531 form765 form757 form756 form750 form738 form735 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 249 would falsify these necessary sign disjuncts. -/
theorem conflict249 (x : Fin 35 → ℝ)
    (h0 : form1401 x < 0)
    (h1 : 0 < form522 x)
    (h2 : 0 < form519 x)
    (h3 : 0 < form515 x)
    (h4 : 0 < form246 x)
    (h5 : form132 x < 0)
    (h6 : 0 ≤ form1480 x)
    : False := by
  unfold form1401 form522 form519 form515 form246 form132 form1480 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 250 would falsify these necessary sign disjuncts. -/
theorem conflict250 (x : Fin 35 → ℝ)
    (h0 : form1378 x < 0)
    (h1 : 0 < form1128 x)
    (h2 : 0 < form246 x)
    (h3 : 0 < form179 x)
    (h4 : 0 < form95 x)
    (h5 : form1044 x ≤ 0)
    (h6 : 0 ≤ form1124 x)
    : False := by
  unfold form1378 form1128 form246 form179 form95 form1044 form1124 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 251 would falsify these necessary sign disjuncts. -/
theorem conflict251 (x : Fin 35 → ℝ)
    (h0 : form1344 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : form1401 x ≤ 0)
    (h6 : 0 ≤ form1504 x)
    : False := by
  unfold form1344 form731 form729 form524 form522 form1401 form1504 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 252 would falsify these necessary sign disjuncts. -/
theorem conflict252 (x : Fin 35 → ℝ)
    (h0 : form1247 x < 0)
    (h1 : 0 < form689 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form519 x)
    (h5 : 0 < form463 x)
    (h6 : form62 x < 0)
    : False := by
  unfold form1247 form689 form524 form522 form519 form463 form62 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 253 would falsify these necessary sign disjuncts. -/
theorem conflict253 (x : Fin 35 → ℝ)
    (h0 : form1201 x < 0)
    (h1 : form956 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form246 x)
    (h5 : 0 ≤ form1480 x)
    (h6 : form1578 x ≤ 0)
    : False := by
  unfold form1201 form956 form731 form719 form246 form1480 form1578 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 254 would falsify these necessary sign disjuncts. -/
theorem conflict254 (x : Fin 35 → ℝ)
    (h0 : form1197 x < 0)
    (h1 : 0 < form624 x)
    (h2 : 0 < form620 x)
    (h3 : 0 < form615 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form429 x)
    (h6 : form62 x < 0)
    : False := by
  unfold form1197 form624 form620 form615 form524 form429 form62 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 255 would falsify these necessary sign disjuncts. -/
theorem conflict255 (x : Fin 35 → ℝ)
    (h0 : form1088 x < 0)
    (h1 : 0 < form524 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form519 x)
    (h4 : 0 < form463 x)
    (h5 : form115 x < 0)
    (h6 : form78 x < 0)
    : False := by
  unfold form1088 form524 form522 form519 form463 form115 form78 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 256 would falsify these necessary sign disjuncts. -/
theorem conflict256 (x : Fin 35 → ℝ)
    (h0 : 0 < form1066 x)
    (h1 : 0 < form429 x)
    (h2 : 0 < form246 x)
    (h3 : 0 < form77 x)
    (h4 : 0 ≤ form1028 x)
    (h5 : form1348 x ≤ 0)
    (h6 : 0 ≤ form1704 x)
    : False := by
  unfold form1066 form429 form246 form77 form1028 form1348 form1704 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 257 would falsify these necessary sign disjuncts. -/
theorem conflict257 (x : Fin 35 → ℝ)
    (h0 : form1057 x < 0)
    (h1 : 0 < form524 x)
    (h2 : 0 < form179 x)
    (h3 : form115 x < 0)
    (h4 : form78 x < 0)
    (h5 : form62 x < 0)
    (h6 : 0 ≤ form1060 x)
    : False := by
  unfold form1057 form524 form179 form115 form78 form62 form1060 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 258 would falsify these necessary sign disjuncts. -/
theorem conflict258 (x : Fin 35 → ℝ)
    (h0 : form1046 x < 0)
    (h1 : 0 < form510 x)
    (h2 : 0 < form429 x)
    (h3 : 0 ≤ form1044 x)
    (h4 : form1215 x ≤ 0)
    (h5 : 0 ≤ form1372 x)
    (h6 : form1733 x ≤ 0)
    : False := by
  unfold form1046 form510 form429 form1044 form1215 form1372 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 259 would falsify these necessary sign disjuncts. -/
theorem conflict259 (x : Fin 35 → ℝ)
    (h0 : form1046 x < 0)
    (h1 : 0 < form429 x)
    (h2 : 0 < form229 x)
    (h3 : 0 < form219 x)
    (h4 : 0 ≤ form1044 x)
    (h5 : form1494 x ≤ 0)
    (h6 : form1733 x ≤ 0)
    : False := by
  unfold form1046 form429 form229 form219 form1044 form1494 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 260 would falsify these necessary sign disjuncts. -/
theorem conflict260 (x : Fin 35 → ℝ)
    (h0 : form1033 x < 0)
    (h1 : 0 < form624 x)
    (h2 : 0 < form519 x)
    (h3 : 0 < form429 x)
    (h4 : form115 x < 0)
    (h5 : form62 x < 0)
    (h6 : 0 < form41 x)
    : False := by
  unfold form1033 form624 form519 form429 form115 form62 form41 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 261 would falsify these necessary sign disjuncts. -/
theorem conflict261 (x : Fin 35 → ℝ)
    (h0 : form1024 x < 0)
    (h1 : 0 < form522 x)
    (h2 : 0 < form519 x)
    (h3 : 0 < form515 x)
    (h4 : 0 < form463 x)
    (h5 : 0 ≤ form1068 x)
    (h6 : form1108 x ≤ 0)
    : False := by
  unfold form1024 form522 form519 form515 form463 form1068 form1108 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 262 would falsify these necessary sign disjuncts. -/
theorem conflict262 (x : Fin 35 → ℝ)
    (h0 : form955 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form522 x)
    (h3 : form1378 x ≤ 0)
    (h4 : form1401 x ≤ 0)
    (h5 : 0 ≤ form1612 x)
    (h6 : 0 ≤ form1732 x)
    : False := by
  unfold form955 form731 form522 form1378 form1401 form1612 form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 263 would falsify these necessary sign disjuncts. -/
theorem conflict263 (x : Fin 35 → ℝ)
    (h0 : form808 x < 0)
    (h1 : 0 < form524 x)
    (h2 : 0 < form463 x)
    (h3 : form62 x < 0)
    (h4 : 0 < form41 x)
    (h5 : 0 ≤ form1306 x)
    (h6 : form1578 x ≤ 0)
    : False := by
  unfold form808 form524 form463 form62 form41 form1306 form1578 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 264 would falsify these necessary sign disjuncts. -/
theorem conflict264 (x : Fin 35 → ℝ)
    (h0 : form793 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form689 x)
    (h3 : form62 x < 0)
    (h4 : 0 < form41 x)
    (h5 : 0 ≤ form1330 x)
    (h6 : form1401 x ≤ 0)
    : False := by
  unfold form793 form719 form689 form62 form41 form1330 form1401 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 2 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 265 would falsify these necessary sign disjuncts. -/
theorem conflict265 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 ≤ form976 x)
    (h5 : 0 ≤ form1346 x)
    (h6 : form1356 x ≤ 0)
    : False := by
  unfold form731 form729 form524 form522 form976 form1346 form1356 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 266 would falsify these necessary sign disjuncts. -/
theorem conflict266 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form522 x)
    (h3 : form98 x < 0)
    (h4 : form1378 x ≤ 0)
    (h5 : form1401 x ≤ 0)
    (h6 : 0 ≤ form1551 x)
    : False := by
  unfold form731 form729 form522 form98 form1378 form1401 form1551 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 267 would falsify these necessary sign disjuncts. -/
theorem conflict267 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form689 x)
    (h2 : 0 < form624 x)
    (h3 : 0 < form429 x)
    (h4 : 0 < form246 x)
    (h5 : form1470 x ≤ 0)
    (h6 : form1733 x ≤ 0)
    : False := by
  unfold form719 form689 form624 form429 form246 form1470 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 268 would falsify these necessary sign disjuncts. -/
theorem conflict268 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form689 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form463 x)
    (h5 : form62 x < 0)
    (h6 : form1248 x ≤ 0)
    : False := by
  unfold form719 form689 form524 form522 form463 form62 form1248 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 269 would falsify these necessary sign disjuncts. -/
theorem conflict269 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form689 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form429 x)
    (h4 : form62 x < 0)
    (h5 : 0 < form41 x)
    (h6 : form1200 x ≤ 0)
    : False := by
  unfold form719 form689 form524 form429 form62 form41 form1200 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 270 would falsify these necessary sign disjuncts. -/
theorem conflict270 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form689 x)
    (h2 : form115 x < 0)
    (h3 : form78 x < 0)
    (h4 : form62 x < 0)
    (h5 : 0 ≤ form1060 x)
    (h6 : form1128 x ≤ 0)
    : False := by
  unfold form719 form689 form115 form78 form62 form1060 form1128 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 271 would falsify these necessary sign disjuncts. -/
theorem conflict271 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form689 x)
    (h2 : form62 x < 0)
    (h3 : 0 < form41 x)
    (h4 : form793 x ≤ 0)
    (h5 : 0 ≤ form1330 x)
    (h6 : form1401 x ≤ 0)
    : False := by
  unfold form719 form689 form62 form41 form793 form1330 form1401 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 272 would falsify these necessary sign disjuncts. -/
theorem conflict272 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form624 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form429 x)
    (h4 : form1215 x ≤ 0)
    (h5 : 0 ≤ form1378 x)
    (h6 : form1733 x ≤ 0)
    : False := by
  unfold form719 form624 form524 form429 form1215 form1378 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 273 would falsify these necessary sign disjuncts. -/
theorem conflict273 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form524 x)
    (h2 : 0 < form522 x)
    (h3 : form1191 x ≤ 0)
    (h4 : form1356 x ≤ 0)
    (h5 : 0 ≤ form1378 x)
    (h6 : 0 ≤ form1796 x)
    : False := by
  unfold form719 form524 form522 form1191 form1356 form1378 form1796 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 274 would falsify these necessary sign disjuncts. -/
theorem conflict274 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form524 x)
    (h2 : 0 < form375 x)
    (h3 : 0 < form246 x)
    (h4 : 0 ≤ form1066 x)
    (h5 : form1215 x ≤ 0)
    (h6 : form1733 x ≤ 0)
    : False := by
  unfold form719 form524 form375 form246 form1066 form1215 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 275 would falsify these necessary sign disjuncts. -/
theorem conflict275 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form429 x)
    (h2 : 0 < form246 x)
    (h3 : form115 x < 0)
    (h4 : 0 ≤ form1066 x)
    (h5 : form1504 x ≤ 0)
    (h6 : 0 ≤ form1704 x)
    : False := by
  unfold form719 form429 form246 form115 form1066 form1504 form1704 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 276 would falsify these necessary sign disjuncts. -/
theorem conflict276 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : form62 x < 0)
    (h2 : 0 < form41 x)
    (h3 : 0 ≤ form1192 x)
    (h4 : 0 ≤ form1340 x)
    (h5 : form1604 x ≤ 0)
    (h6 : 0 ≤ form1733 x)
    : False := by
  unfold form719 form62 form41 form1192 form1340 form1604 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 277 would falsify these necessary sign disjuncts. -/
theorem conflict277 (x : Fin 35 → ℝ)
    (h0 : 0 < form689 x)
    (h1 : 0 < form624 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form429 x)
    (h4 : form62 x < 0)
    (h5 : 0 < form41 x)
    (h6 : form1199 x ≤ 0)
    : False := by
  unfold form689 form624 form524 form429 form62 form41 form1199 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 278 would falsify these necessary sign disjuncts. -/
theorem conflict278 (x : Fin 35 → ℝ)
    (h0 : 0 < form689 x)
    (h1 : 0 < form524 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form519 x)
    (h4 : 0 < form463 x)
    (h5 : form62 x < 0)
    (h6 : form1247 x ≤ 0)
    : False := by
  unfold form689 form524 form522 form519 form463 form62 form1247 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 279 would falsify these necessary sign disjuncts. -/
theorem conflict279 (x : Fin 35 → ℝ)
    (h0 : 0 < form524 x)
    (h1 : 0 < form522 x)
    (h2 : 0 < form519 x)
    (h3 : 0 < form463 x)
    (h4 : form115 x < 0)
    (h5 : form78 x < 0)
    (h6 : form1088 x ≤ 0)
    : False := by
  unfold form524 form522 form519 form463 form115 form78 form1088 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 280 would falsify these necessary sign disjuncts. -/
theorem conflict280 (x : Fin 35 → ℝ)
    (h0 : 0 < form524 x)
    (h1 : 0 < form522 x)
    (h2 : 0 < form463 x)
    (h3 : form404 x < 0)
    (h4 : 0 ≤ form1704 x)
    (h5 : form1733 x ≤ 0)
    (h6 : 0 ≤ form1786 x)
    : False := by
  unfold form524 form522 form463 form404 form1704 form1733 form1786 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 281 would falsify these necessary sign disjuncts. -/
theorem conflict281 (x : Fin 35 → ℝ)
    (h0 : 0 < form524 x)
    (h1 : 0 < form179 x)
    (h2 : form115 x < 0)
    (h3 : form78 x < 0)
    (h4 : form62 x < 0)
    (h5 : form1057 x ≤ 0)
    (h6 : 0 ≤ form1060 x)
    : False := by
  unfold form524 form179 form115 form78 form62 form1057 form1060 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 282 would falsify these necessary sign disjuncts. -/
theorem conflict282 (x : Fin 35 → ℝ)
    (h0 : 0 < form522 x)
    (h1 : 0 < form519 x)
    (h2 : 0 < form515 x)
    (h3 : 0 < form463 x)
    (h4 : 0 < form246 x)
    (h5 : form132 x < 0)
    (h6 : form1154 x ≤ 0)
    : False := by
  unfold form522 form519 form515 form463 form246 form132 form1154 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 283 would falsify these necessary sign disjuncts. -/
theorem conflict283 (x : Fin 35 → ℝ)
    (h0 : 0 < form522 x)
    (h1 : 0 < form519 x)
    (h2 : 0 < form515 x)
    (h3 : 0 < form463 x)
    (h4 : form1024 x ≤ 0)
    (h5 : 0 ≤ form1068 x)
    (h6 : form1108 x ≤ 0)
    : False := by
  unfold form522 form519 form515 form463 form1024 form1068 form1108 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 284 would falsify these necessary sign disjuncts. -/
theorem conflict284 (x : Fin 35 → ℝ)
    (h0 : 0 < form522 x)
    (h1 : 0 < form519 x)
    (h2 : 0 < form515 x)
    (h3 : 0 < form429 x)
    (h4 : 0 < form246 x)
    (h5 : form132 x < 0)
    (h6 : form1138 x ≤ 0)
    : False := by
  unfold form522 form519 form515 form429 form246 form132 form1138 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 285 would falsify these necessary sign disjuncts. -/
theorem conflict285 (x : Fin 35 → ℝ)
    (h0 : 0 < form522 x)
    (h1 : 0 < form519 x)
    (h2 : 0 < form515 x)
    (h3 : 0 < form246 x)
    (h4 : form132 x < 0)
    (h5 : form1401 x ≤ 0)
    (h6 : 0 ≤ form1480 x)
    : False := by
  unfold form522 form519 form515 form246 form132 form1401 form1480 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 286 would falsify these necessary sign disjuncts. -/
theorem conflict286 (x : Fin 35 → ℝ)
    (h0 : 0 < form463 x)
    (h1 : 0 < form429 x)
    (h2 : 0 < form111 x)
    (h3 : form62 x < 0)
    (h4 : 0 < form61 x)
    (h5 : form1028 x ≤ 0)
    (h6 : form1486 x ≤ 0)
    : False := by
  unfold form463 form429 form111 form62 form61 form1028 form1486 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 287 would falsify these necessary sign disjuncts. -/
theorem conflict287 (x : Fin 35 → ℝ)
    (h0 : 0 < form179 x)
    (h1 : 0 < form129 x)
    (h2 : form115 x < 0)
    (h3 : form78 x < 0)
    (h4 : form1028 x ≤ 0)
    (h5 : form1486 x ≤ 0)
    (h6 : 0 ≤ form1604 x)
    : False := by
  unfold form179 form129 form115 form78 form1028 form1486 form1604 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 288 would falsify these necessary sign disjuncts. -/
theorem conflict288 (x : Fin 35 → ℝ)
    (h0 : form1734 x < 0)
    (h1 : 0 < form1732 x)
    (h2 : 0 < form979 x)
    (h3 : 0 < form524 x)
    (h4 : form62 x < 0)
    (h5 : 0 ≤ form1044 x)
    (h6 : 0 ≤ form1068 x)
    (h7 : form1108 x ≤ 0)
    : False := by
  unfold form1734 form1732 form979 form524 form62 form1044 form1068 form1108 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 289 would falsify these necessary sign disjuncts. -/
theorem conflict289 (x : Fin 35 → ℝ)
    (h0 : form1734 x < 0)
    (h1 : 0 < form1732 x)
    (h2 : 0 < form524 x)
    (h3 : form62 x < 0)
    (h4 : 0 ≤ form979 x)
    (h5 : 0 ≤ form1044 x)
    (h6 : 0 ≤ form1068 x)
    (h7 : form1108 x ≤ 0)
    : False := by
  unfold form1734 form1732 form524 form62 form979 form1044 form1068 form1108 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 290 would falsify these necessary sign disjuncts. -/
theorem conflict290 (x : Fin 35 → ℝ)
    (h0 : form1734 x < 0)
    (h1 : form934 x < 0)
    (h2 : 0 < form524 x)
    (h3 : form62 x < 0)
    (h4 : 0 < form60 x)
    (h5 : 0 < form41 x)
    (h6 : 0 ≤ form1551 x)
    (h7 : form1588 x ≤ 0)
    : False := by
  unfold form1734 form934 form524 form62 form60 form41 form1551 form1588 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 291 would falsify these necessary sign disjuncts. -/
theorem conflict291 (x : Fin 35 → ℝ)
    (h0 : form1734 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form429 x)
    (h4 : form62 x < 0)
    (h5 : 0 < form41 x)
    (h6 : form1215 x ≤ 0)
    (h7 : 0 ≤ form1378 x)
    : False := by
  unfold form1734 form719 form524 form429 form62 form41 form1215 form1378 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 292 would falsify these necessary sign disjuncts. -/
theorem conflict292 (x : Fin 35 → ℝ)
    (h0 : form1734 x < 0)
    (h1 : 0 < form524 x)
    (h2 : form62 x < 0)
    (h3 : 0 ≤ form979 x)
    (h4 : 0 ≤ form1044 x)
    (h5 : 0 ≤ form1068 x)
    (h6 : form1108 x ≤ 0)
    (h7 : 0 ≤ form1732 x)
    : False := by
  unfold form1734 form524 form62 form979 form1044 form1068 form1108 form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 293 would falsify these necessary sign disjuncts. -/
theorem conflict293 (x : Fin 35 → ℝ)
    (h0 : 0 < form1733 x)
    (h1 : 0 < form1056 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form519 x)
    (h5 : 0 < form246 x)
    (h6 : 0 < form179 x)
    (h7 : form1356 x ≤ 0)
    : False := by
  unfold form1733 form1056 form719 form717 form519 form246 form179 form1356 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 294 would falsify these necessary sign disjuncts. -/
theorem conflict294 (x : Fin 35 → ℝ)
    (h0 : 0 < form1733 x)
    (h1 : 0 < form519 x)
    (h2 : form62 x < 0)
    (h3 : 0 ≤ form979 x)
    (h4 : 0 ≤ form1044 x)
    (h5 : 0 ≤ form1068 x)
    (h6 : form1108 x ≤ 0)
    (h7 : form1734 x ≤ 0)
    : False := by
  unfold form1733 form519 form62 form979 form1044 form1068 form1108 form1734 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 295 would falsify these necessary sign disjuncts. -/
theorem conflict295 (x : Fin 35 → ℝ)
    (h0 : form1733 x < 0)
    (h1 : 0 < form1577 x)
    (h2 : 0 < form1356 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form524 x)
    (h5 : form62 x < 0)
    (h6 : form1340 x ≤ 0)
    (h7 : form1578 x ≤ 0)
    : False := by
  unfold form1733 form1577 form1356 form731 form524 form62 form1340 form1578 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 296 would falsify these necessary sign disjuncts. -/
theorem conflict296 (x : Fin 35 → ℝ)
    (h0 : form1733 x < 0)
    (h1 : 0 < form1577 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form524 x)
    (h4 : form62 x < 0)
    (h5 : form1340 x ≤ 0)
    (h6 : 0 ≤ form1356 x)
    (h7 : form1578 x ≤ 0)
    : False := by
  unfold form1733 form1577 form731 form524 form62 form1340 form1356 form1578 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 297 would falsify these necessary sign disjuncts. -/
theorem conflict297 (x : Fin 35 → ℝ)
    (h0 : 0 < form1732 x)
    (h1 : 0 < form1056 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form246 x)
    (h6 : 0 < form179 x)
    (h7 : form1356 x ≤ 0)
    : False := by
  unfold form1732 form1056 form719 form717 form524 form246 form179 form1356 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 298 would falsify these necessary sign disjuncts. -/
theorem conflict298 (x : Fin 35 → ℝ)
    (h0 : form1701 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form689 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form519 x)
    (h5 : 0 < form246 x)
    (h6 : form115 x < 0)
    (h7 : form62 x < 0)
    : False := by
  unfold form1701 form719 form689 form524 form519 form246 form115 form62 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 299 would falsify these necessary sign disjuncts. -/
theorem conflict299 (x : Fin 35 → ℝ)
    (h0 : form1650 x < 0)
    (h1 : 0 < form1577 x)
    (h2 : 0 < form734 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form524 x)
    (h6 : form62 x < 0)
    (h7 : 0 < form41 x)
    : False := by
  unfold form1650 form1577 form734 form731 form719 form524 form62 form41 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

#print axioms conflict299
end E827Upper.Hard34327199744
