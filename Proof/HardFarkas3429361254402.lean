module

public import Proof.HardForms34293612544
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace E827Upper.Hard34293612544
set_option maxHeartbeats 0
set_option maxRecDepth 20000

/-- Falsifying clause 200 would falsify these necessary sign disjuncts. -/
theorem conflict200 (x : Fin 35 → ℝ)
    (h0 : 0 < form1467 x)
    (h1 : form766 x < 0)
    (h2 : 0 < form757 x)
    (h3 : form739 x < 0)
    (h4 : form738 x < 0)
    (h5 : form736 x < 0)
    (h6 : form735 x < 0)
    : False := by
  unfold form1467 form766 form757 form739 form738 form736 form735 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 201 would falsify these necessary sign disjuncts. -/
theorem conflict201 (x : Fin 35 → ℝ)
    (h0 : 0 < form1298 x)
    (h1 : 0 < form719 x)
    (h2 : 0 < form629 x)
    (h3 : 0 < form627 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form471 x)
    (h6 : form1556 x ≤ 0)
    : False := by
  unfold form1298 form719 form629 form627 form524 form471 form1556 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 202 would falsify these necessary sign disjuncts. -/
theorem conflict202 (x : Fin 35 → ℝ)
    (h0 : form1183 x < 0)
    (h1 : 0 < form629 x)
    (h2 : 0 < form627 x)
    (h3 : 0 < form624 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form471 x)
    (h6 : form80 x < 0)
    : False := by
  unfold form1183 form629 form627 form624 form524 form471 form80 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 203 would falsify these necessary sign disjuncts. -/
theorem conflict203 (x : Fin 35 → ℝ)
    (h0 : form1175 x < 0)
    (h1 : 0 < form524 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form519 x)
    (h4 : 0 < form465 x)
    (h5 : form80 x < 0)
    (h6 : form78 x < 0)
    : False := by
  unfold form1175 form524 form522 form519 form465 form80 form78 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 204 would falsify these necessary sign disjuncts. -/
theorem conflict204 (x : Fin 35 → ℝ)
    (h0 : form1135 x < 0)
    (h1 : 0 < form629 x)
    (h2 : 0 < form627 x)
    (h3 : 0 < form624 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form471 x)
    (h6 : form78 x < 0)
    : False := by
  unfold form1135 form629 form627 form624 form522 form471 form78 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 205 would falsify these necessary sign disjuncts. -/
theorem conflict205 (x : Fin 35 → ℝ)
    (h0 : form1088 x < 0)
    (h1 : 0 < form524 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form519 x)
    (h4 : 0 < form465 x)
    (h5 : form116 x < 0)
    (h6 : form78 x < 0)
    : False := by
  unfold form1088 form524 form522 form519 form465 form116 form78 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 206 would falsify these necessary sign disjuncts. -/
theorem conflict206 (x : Fin 35 → ℝ)
    (h0 : form1033 x < 0)
    (h1 : 0 < form629 x)
    (h2 : 0 < form627 x)
    (h3 : 0 < form624 x)
    (h4 : 0 < form519 x)
    (h5 : 0 < form471 x)
    (h6 : form116 x < 0)
    : False := by
  unfold form1033 form629 form627 form624 form519 form471 form116 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 207 would falsify these necessary sign disjuncts. -/
theorem conflict207 (x : Fin 35 → ℝ)
    (h0 : form868 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form181 x)
    (h4 : form80 x < 0)
    (h5 : 0 ≤ form1226 x)
    (h6 : form1585 x ≤ 0)
    : False := by
  unfold form868 form719 form524 form181 form80 form1226 form1585 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 208 would falsify these necessary sign disjuncts. -/
theorem conflict208 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form717 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form465 x)
    (h5 : form78 x < 0)
    (h6 : form1154 x ≤ 0)
    : False := by
  unfold form731 form729 form717 form522 form465 form78 form1154 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 209 would falsify these necessary sign disjuncts. -/
theorem conflict209 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form717 x)
    (h3 : 0 < form522 x)
    (h4 : form78 x < 0)
    (h5 : form1321 x ≤ 0)
    (h6 : 0 ≤ form1400 x)
    : False := by
  unfold form731 form729 form717 form522 form78 form1321 form1400 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 210 would falsify these necessary sign disjuncts. -/
theorem conflict210 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form629 x)
    (h2 : 0 < form627 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form471 x)
    (h5 : form80 x < 0)
    (h6 : form1184 x ≤ 0)
    : False := by
  unfold form719 form629 form627 form524 form471 form80 form1184 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 211 would falsify these necessary sign disjuncts. -/
theorem conflict211 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form629 x)
    (h2 : 0 < form627 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form471 x)
    (h5 : 0 ≤ form1298 x)
    (h6 : form1556 x ≤ 0)
    : False := by
  unfold form719 form629 form627 form524 form471 form1298 form1556 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 212 would falsify these necessary sign disjuncts. -/
theorem conflict212 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form627 x)
    (h2 : 0 < form624 x)
    (h3 : 0 < form519 x)
    (h4 : 0 < form471 x)
    (h5 : form116 x < 0)
    (h6 : form1034 x ≤ 0)
    : False := by
  unfold form719 form627 form624 form519 form471 form116 form1034 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 213 would falsify these necessary sign disjuncts. -/
theorem conflict213 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form627 x)
    (h2 : 0 < form471 x)
    (h3 : form116 x < 0)
    (h4 : 0 ≤ form1298 x)
    (h5 : form1424 x ≤ 0)
    (h6 : 0 ≤ form1640 x)
    : False := by
  unfold form719 form627 form471 form116 form1298 form1424 form1640 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 214 would falsify these necessary sign disjuncts. -/
theorem conflict214 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form524 x)
    (h2 : form404 x < 0)
    (h3 : form116 x < 0)
    (h4 : 0 ≤ form1298 x)
    (h5 : 0 ≤ form1463 x)
    (h6 : form1685 x ≤ 0)
    : False := by
  unfold form719 form524 form404 form116 form1298 form1463 form1685 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 215 would falsify these necessary sign disjuncts. -/
theorem conflict215 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form524 x)
    (h2 : 0 < form181 x)
    (h3 : form80 x < 0)
    (h4 : form868 x ≤ 0)
    (h5 : 0 ≤ form1226 x)
    (h6 : form1585 x ≤ 0)
    : False := by
  unfold form719 form524 form181 form80 form868 form1226 form1585 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 2 * h3 + 2 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 216 would falsify these necessary sign disjuncts. -/
theorem conflict216 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form522 x)
    (h2 : form283 x < 0)
    (h3 : form78 x < 0)
    (h4 : 0 ≤ form1260 x)
    (h5 : form1540 x ≤ 0)
    (h6 : 0 ≤ form1764 x)
    : False := by
  unfold form719 form522 form283 form78 form1260 form1540 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 217 would falsify these necessary sign disjuncts. -/
theorem conflict217 (x : Fin 35 → ℝ)
    (h0 : 0 < form629 x)
    (h1 : 0 < form627 x)
    (h2 : 0 < form624 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form471 x)
    (h5 : form80 x < 0)
    (h6 : form1183 x ≤ 0)
    : False := by
  unfold form629 form627 form624 form524 form471 form80 form1183 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 218 would falsify these necessary sign disjuncts. -/
theorem conflict218 (x : Fin 35 → ℝ)
    (h0 : 0 < form629 x)
    (h1 : 0 < form627 x)
    (h2 : 0 < form624 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form471 x)
    (h5 : form78 x < 0)
    (h6 : form1135 x ≤ 0)
    : False := by
  unfold form629 form627 form624 form522 form471 form78 form1135 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 219 would falsify these necessary sign disjuncts. -/
theorem conflict219 (x : Fin 35 → ℝ)
    (h0 : 0 < form629 x)
    (h1 : 0 < form627 x)
    (h2 : 0 < form624 x)
    (h3 : 0 < form519 x)
    (h4 : 0 < form471 x)
    (h5 : form116 x < 0)
    (h6 : form1033 x ≤ 0)
    : False := by
  unfold form629 form627 form624 form519 form471 form116 form1033 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 220 would falsify these necessary sign disjuncts. -/
theorem conflict220 (x : Fin 35 → ℝ)
    (h0 : 0 < form629 x)
    (h1 : 0 < form627 x)
    (h2 : 0 < form471 x)
    (h3 : form311 x < 0)
    (h4 : 0 ≤ form1356 x)
    (h5 : form1524 x ≤ 0)
    (h6 : 0 ≤ form1685 x)
    : False := by
  unfold form629 form627 form471 form311 form1356 form1524 form1685 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 221 would falsify these necessary sign disjuncts. -/
theorem conflict221 (x : Fin 35 → ℝ)
    (h0 : 0 < form629 x)
    (h1 : 0 < form627 x)
    (h2 : 0 < form471 x)
    (h3 : form78 x < 0)
    (h4 : 0 ≤ form1356 x)
    (h5 : form1556 x ≤ 0)
    (h6 : 0 ≤ form1685 x)
    : False := by
  unfold form629 form627 form471 form78 form1356 form1556 form1685 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 222 would falsify these necessary sign disjuncts. -/
theorem conflict222 (x : Fin 35 → ℝ)
    (h0 : 0 < form524 x)
    (h1 : 0 < form522 x)
    (h2 : 0 < form519 x)
    (h3 : 0 < form515 x)
    (h4 : 0 < form465 x)
    (h5 : form1609 x ≤ 0)
    (h6 : 0 ≤ form1761 x)
    : False := by
  unfold form524 form522 form519 form515 form465 form1609 form1761 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 223 would falsify these necessary sign disjuncts. -/
theorem conflict223 (x : Fin 35 → ℝ)
    (h0 : 0 < form524 x)
    (h1 : 0 < form522 x)
    (h2 : 0 < form519 x)
    (h3 : 0 < form515 x)
    (h4 : 0 < form465 x)
    (h5 : form1644 x ≤ 0)
    (h6 : 0 ≤ form1772 x)
    : False := by
  unfold form524 form522 form519 form515 form465 form1644 form1772 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 224 would falsify these necessary sign disjuncts. -/
theorem conflict224 (x : Fin 35 → ℝ)
    (h0 : 0 < form524 x)
    (h1 : 0 < form522 x)
    (h2 : 0 < form519 x)
    (h3 : 0 < form465 x)
    (h4 : form116 x < 0)
    (h5 : form78 x < 0)
    (h6 : form1088 x ≤ 0)
    : False := by
  unfold form524 form522 form519 form465 form116 form78 form1088 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 225 would falsify these necessary sign disjuncts. -/
theorem conflict225 (x : Fin 35 → ℝ)
    (h0 : 0 < form524 x)
    (h1 : 0 < form522 x)
    (h2 : 0 < form519 x)
    (h3 : 0 < form465 x)
    (h4 : form80 x < 0)
    (h5 : form78 x < 0)
    (h6 : form1175 x ≤ 0)
    : False := by
  unfold form524 form522 form519 form465 form80 form78 form1175 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 226 would falsify these necessary sign disjuncts. -/
theorem conflict226 (x : Fin 35 → ℝ)
    (h0 : 0 < form524 x)
    (h1 : 0 < form522 x)
    (h2 : 0 < form519 x)
    (h3 : 0 < form465 x)
    (h4 : form1260 x ≤ 0)
    (h5 : 0 ≤ form1596 x)
    (h6 : form1652 x ≤ 0)
    : False := by
  unfold form524 form522 form519 form465 form1260 form1596 form1652 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 227 would falsify these necessary sign disjuncts. -/
theorem conflict227 (x : Fin 35 → ℝ)
    (h0 : 0 < form524 x)
    (h1 : 0 < form522 x)
    (h2 : 0 < form519 x)
    (h3 : 0 < form465 x)
    (h4 : form1260 x ≤ 0)
    (h5 : form1652 x ≤ 0)
    (h6 : 0 ≤ form1748 x)
    : False := by
  unfold form524 form522 form519 form465 form1260 form1652 form1748 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 3 * h1 + 2 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 228 would falsify these necessary sign disjuncts. -/
theorem conflict228 (x : Fin 35 → ℝ)
    (h0 : 0 < form524 x)
    (h1 : 0 < form522 x)
    (h2 : 0 < form519 x)
    (h3 : 0 < form465 x)
    (h4 : form1540 x ≤ 0)
    (h5 : 0 ≤ form1686 x)
    (h6 : 0 ≤ form1748 x)
    : False := by
  unfold form524 form522 form519 form465 form1540 form1686 form1748 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 229 would falsify these necessary sign disjuncts. -/
theorem conflict229 (x : Fin 35 → ℝ)
    (h0 : 0 < form524 x)
    (h1 : 0 < form522 x)
    (h2 : 0 < form181 x)
    (h3 : 0 < form179 x)
    (h4 : 0 < form57 x)
    (h5 : 0 ≤ form1554 x)
    (h6 : form1588 x ≤ 0)
    : False := by
  unfold form524 form522 form181 form179 form57 form1554 form1588 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 230 would falsify these necessary sign disjuncts. -/
theorem conflict230 (x : Fin 35 → ℝ)
    (h0 : 0 < form524 x)
    (h1 : 0 < form522 x)
    (h2 : 0 < form181 x)
    (h3 : 0 < form179 x)
    (h4 : form1044 x ≤ 0)
    (h5 : 0 ≤ form1538 x)
    (h6 : form1772 x ≤ 0)
    : False := by
  unfold form524 form522 form181 form179 form1044 form1538 form1772 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 231 would falsify these necessary sign disjuncts. -/
theorem conflict231 (x : Fin 35 → ℝ)
    (h0 : 0 < form522 x)
    (h1 : 0 < form519 x)
    (h2 : 0 < form515 x)
    (h3 : 0 < form252 x)
    (h4 : 0 < form127 x)
    (h5 : 0 ≤ form1250 x)
    (h6 : form1290 x ≤ 0)
    : False := by
  unfold form522 form519 form515 form252 form127 form1250 form1290 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 232 would falsify these necessary sign disjuncts. -/
theorem conflict232 (x : Fin 35 → ℝ)
    (h0 : 0 < form471 x)
    (h1 : 0 < form252 x)
    (h2 : 0 < form181 x)
    (h3 : 0 < form179 x)
    (h4 : 0 < form176 x)
    (h5 : 0 ≤ form1514 x)
    (h6 : form1740 x ≤ 0)
    : False := by
  unfold form471 form252 form181 form179 form176 form1514 form1740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 233 would falsify these necessary sign disjuncts. -/
theorem conflict233 (x : Fin 35 → ℝ)
    (h0 : 0 < form471 x)
    (h1 : 0 < form252 x)
    (h2 : 0 < form181 x)
    (h3 : 0 < form179 x)
    (h4 : 0 < form176 x)
    (h5 : 0 ≤ form1585 x)
    (h6 : form1692 x ≤ 0)
    : False := by
  unfold form471 form252 form181 form179 form176 form1585 form1692 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 234 would falsify these necessary sign disjuncts. -/
theorem conflict234 (x : Fin 35 → ℝ)
    (h0 : form1784 x < 0)
    (h1 : 0 < form629 x)
    (h2 : 0 < form627 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form181 x)
    (h5 : form80 x < 0)
    (h6 : 0 ≤ form1226 x)
    (h7 : form1585 x ≤ 0)
    : False := by
  unfold form1784 form629 form627 form524 form181 form80 form1226 form1585 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 235 would falsify these necessary sign disjuncts. -/
theorem conflict235 (x : Fin 35 → ℝ)
    (h0 : 0 < form1685 x)
    (h1 : 0 < form719 x)
    (h2 : 0 < form629 x)
    (h3 : 0 < form627 x)
    (h4 : 0 < form471 x)
    (h5 : 0 ≤ form1260 x)
    (h6 : 0 ≤ form1372 x)
    (h7 : form1540 x ≤ 0)
    : False := by
  unfold form1685 form719 form629 form627 form471 form1260 form1372 form1540 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 2 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 2 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 236 would falsify these necessary sign disjuncts. -/
theorem conflict236 (x : Fin 35 → ℝ)
    (h0 : 0 < form1685 x)
    (h1 : 0 < form719 x)
    (h2 : 0 < form629 x)
    (h3 : 0 < form519 x)
    (h4 : 0 < form181 x)
    (h5 : form116 x < 0)
    (h6 : form1708 x ≤ 0)
    (h7 : 0 ≤ form1756 x)
    : False := by
  unfold form1685 form719 form629 form519 form181 form116 form1708 form1756 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 237 would falsify these necessary sign disjuncts. -/
theorem conflict237 (x : Fin 35 → ℝ)
    (h0 : 0 < form1684 x)
    (h1 : 0 < form719 x)
    (h2 : 0 < form629 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form181 x)
    (h5 : form116 x < 0)
    (h6 : 0 ≤ form1250 x)
    (h7 : form1345 x ≤ 0)
    : False := by
  unfold form1684 form719 form629 form524 form181 form116 form1250 form1345 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 238 would falsify these necessary sign disjuncts. -/
theorem conflict238 (x : Fin 35 → ℝ)
    (h0 : 0 < form1684 x)
    (h1 : 0 < form629 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form465 x)
    (h5 : form1298 x ≤ 0)
    (h6 : form1540 x ≤ 0)
    (h7 : 0 ≤ form1612 x)
    : False := by
  unfold form1684 form629 form524 form522 form465 form1298 form1540 form1612 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 239 would falsify these necessary sign disjuncts. -/
theorem conflict239 (x : Fin 35 → ℝ)
    (h0 : 0 < form1684 x)
    (h1 : 0 < form524 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form515 x)
    (h4 : 0 < form252 x)
    (h5 : 0 ≤ form1250 x)
    (h6 : form1554 x ≤ 0)
    (h7 : form1685 x ≤ 0)
    : False := by
  unfold form1684 form524 form522 form515 form252 form1250 form1554 form1685 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 240 would falsify these necessary sign disjuncts. -/
theorem conflict240 (x : Fin 35 → ℝ)
    (h0 : form1669 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form252 x)
    (h6 : 0 < form181 x)
    (h7 : form78 x < 0)
    : False := by
  unfold form1669 form731 form729 form717 form522 form252 form181 form78 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 241 would falsify these necessary sign disjuncts. -/
theorem conflict241 (x : Fin 35 → ℝ)
    (h0 : 0 < form1639 x)
    (h1 : form879 x < 0)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form519 x)
    (h5 : 0 < form465 x)
    (h6 : form1260 x ≤ 0)
    (h7 : 0 ≤ form1748 x)
    : False := by
  unfold form1639 form879 form524 form522 form519 form465 form1260 form1748 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 242 would falsify these necessary sign disjuncts. -/
theorem conflict242 (x : Fin 35 → ℝ)
    (h0 : 0 < form1639 x)
    (h1 : 0 < form524 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form519 x)
    (h4 : 0 < form465 x)
    (h5 : form879 x ≤ 0)
    (h6 : form1260 x ≤ 0)
    (h7 : 0 ≤ form1748 x)
    : False := by
  unfold form1639 form524 form522 form519 form465 form879 form1260 form1748 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 243 would falsify these necessary sign disjuncts. -/
theorem conflict243 (x : Fin 35 → ℝ)
    (h0 : 0 < form1612 x)
    (h1 : 0 < form1260 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form629 x)
    (h4 : 0 < form627 x)
    (h5 : 0 < form471 x)
    (h6 : form1540 x ≤ 0)
    (h7 : 0 ≤ form1685 x)
    : False := by
  unfold form1612 form1260 form719 form629 form627 form471 form1540 form1685 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 244 would falsify these necessary sign disjuncts. -/
theorem conflict244 (x : Fin 35 → ℝ)
    (h0 : form1585 x < 0)
    (h1 : 0 < form723 x)
    (h2 : 0 < form629 x)
    (h3 : 0 < form627 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 ≤ form1487 x)
    (h7 : form1540 x ≤ 0)
    : False := by
  unfold form1585 form723 form629 form627 form524 form522 form1487 form1540 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 245 would falsify these necessary sign disjuncts. -/
theorem conflict245 (x : Fin 35 → ℝ)
    (h0 : form1554 x < 0)
    (h1 : 0 < form522 x)
    (h2 : 0 < form519 x)
    (h3 : 0 < form515 x)
    (h4 : 0 < form471 x)
    (h5 : 0 < form465 x)
    (h6 : 0 < form252 x)
    (h7 : 0 ≤ form1514 x)
    : False := by
  unfold form1554 form522 form519 form515 form471 form465 form252 form1514 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 246 would falsify these necessary sign disjuncts. -/
theorem conflict246 (x : Fin 35 → ℝ)
    (h0 : 0 < form1372 x)
    (h1 : 0 < form719 x)
    (h2 : 0 < form629 x)
    (h3 : 0 < form627 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form471 x)
    (h6 : form80 x < 0)
    (h7 : form1540 x ≤ 0)
    : False := by
  unfold form1372 form719 form629 form627 form524 form471 form80 form1540 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 247 would falsify these necessary sign disjuncts. -/
theorem conflict247 (x : Fin 35 → ℝ)
    (h0 : 0 < form1297 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form629 x)
    (h4 : 0 < form627 x)
    (h5 : 0 ≤ form1400 x)
    (h6 : form1540 x ≤ 0)
    (h7 : form1585 x ≤ 0)
    : False := by
  unfold form1297 form731 form729 form629 form627 form1400 form1540 form1585 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 248 would falsify these necessary sign disjuncts. -/
theorem conflict248 (x : Fin 35 → ℝ)
    (h0 : 0 < form1260 x)
    (h1 : 0 < form719 x)
    (h2 : 0 < form629 x)
    (h3 : 0 < form627 x)
    (h4 : 0 < form471 x)
    (h5 : 0 ≤ form1372 x)
    (h6 : form1540 x ≤ 0)
    (h7 : 0 ≤ form1685 x)
    : False := by
  unfold form1260 form719 form629 form627 form471 form1372 form1540 form1685 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 2 * h3 + 2 * h4 + 1 * h5 + 2 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 249 would falsify these necessary sign disjuncts. -/
theorem conflict249 (x : Fin 35 → ℝ)
    (h0 : 0 < form1260 x)
    (h1 : 0 < form719 x)
    (h2 : 0 < form629 x)
    (h3 : 0 < form627 x)
    (h4 : 0 < form471 x)
    (h5 : form1540 x ≤ 0)
    (h6 : 0 ≤ form1612 x)
    (h7 : 0 ≤ form1685 x)
    : False := by
  unfold form1260 form719 form629 form627 form471 form1540 form1612 form1685 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 250 would falsify these necessary sign disjuncts. -/
theorem conflict250 (x : Fin 35 → ℝ)
    (h0 : form883 x < 0)
    (h1 : 0 < form629 x)
    (h2 : 0 < form627 x)
    (h3 : 0 < form179 x)
    (h4 : 0 ≤ form1400 x)
    (h5 : form1686 x ≤ 0)
    (h6 : form1700 x ≤ 0)
    (h7 : 0 ≤ form1738 x)
    : False := by
  unfold form883 form629 form627 form179 form1400 form1686 form1700 form1738 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 251 would falsify these necessary sign disjuncts. -/
theorem conflict251 (x : Fin 35 → ℝ)
    (h0 : form883 x < 0)
    (h1 : 0 < form627 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form179 x)
    (h5 : form1260 x ≤ 0)
    (h6 : 0 ≤ form1487 x)
    (h7 : form1685 x ≤ 0)
    : False := by
  unfold form883 form627 form524 form522 form179 form1260 form1487 form1685 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 252 would falsify these necessary sign disjuncts. -/
theorem conflict252 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form717 x)
    (h3 : 0 < form627 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form471 x)
    (h6 : form78 x < 0)
    (h7 : form1138 x ≤ 0)
    : False := by
  unfold form731 form729 form717 form627 form522 form471 form78 form1138 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 253 would falsify these necessary sign disjuncts. -/
theorem conflict253 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form717 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form465 x)
    (h5 : form78 x < 0)
    (h6 : form1345 x ≤ 0)
    (h7 : 0 ≤ form1400 x)
    : False := by
  unfold form731 form729 form717 form522 form465 form78 form1345 form1400 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 254 would falsify these necessary sign disjuncts. -/
theorem conflict254 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form717 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form252 x)
    (h5 : 0 < form181 x)
    (h6 : form78 x < 0)
    (h7 : form1669 x ≤ 0)
    : False := by
  unfold form731 form729 form717 form522 form252 form181 form78 form1669 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 255 would falsify these necessary sign disjuncts. -/
theorem conflict255 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form629 x)
    (h2 : 0 < form627 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form471 x)
    (h5 : form80 x < 0)
    (h6 : 0 ≤ form1372 x)
    (h7 : form1540 x ≤ 0)
    : False := by
  unfold form719 form629 form627 form524 form471 form80 form1372 form1540 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 256 would falsify these necessary sign disjuncts. -/
theorem conflict256 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form629 x)
    (h2 : 0 < form627 x)
    (h3 : 0 < form471 x)
    (h4 : 0 ≤ form1260 x)
    (h5 : 0 ≤ form1372 x)
    (h6 : form1540 x ≤ 0)
    (h7 : 0 ≤ form1685 x)
    : False := by
  unfold form719 form629 form627 form471 form1260 form1372 form1540 form1685 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 257 would falsify these necessary sign disjuncts. -/
theorem conflict257 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form629 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form519 x)
    (h5 : 0 < form465 x)
    (h6 : form1556 x ≤ 0)
    (h7 : 0 ≤ form1738 x)
    : False := by
  unfold form719 form629 form524 form522 form519 form465 form1556 form1738 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 258 would falsify these necessary sign disjuncts. -/
theorem conflict258 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form629 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form471 x)
    (h4 : 0 < form181 x)
    (h5 : form80 x < 0)
    (h6 : form1321 x ≤ 0)
    (h7 : 0 ≤ form1514 x)
    : False := by
  unfold form719 form629 form524 form471 form181 form80 form1321 form1514 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 259 would falsify these necessary sign disjuncts. -/
theorem conflict259 (x : Fin 35 → ℝ)
    (h0 : 0 < form629 x)
    (h1 : 0 < form627 x)
    (h2 : 0 < form179 x)
    (h3 : form883 x ≤ 0)
    (h4 : 0 ≤ form1400 x)
    (h5 : form1686 x ≤ 0)
    (h6 : form1700 x ≤ 0)
    (h7 : 0 ≤ form1738 x)
    : False := by
  unfold form629 form627 form179 form883 form1400 form1686 form1700 form1738 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 260 would falsify these necessary sign disjuncts. -/
theorem conflict260 (x : Fin 35 → ℝ)
    (h0 : 0 < form629 x)
    (h1 : 0 < form524 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form465 x)
    (h4 : form404 x < 0)
    (h5 : 0 ≤ form1400 x)
    (h6 : form1540 x ≤ 0)
    (h7 : 0 ≤ form1612 x)
    : False := by
  unfold form629 form524 form522 form465 form404 form1400 form1540 form1612 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 261 would falsify these necessary sign disjuncts. -/
theorem conflict261 (x : Fin 35 → ℝ)
    (h0 : 0 < form629 x)
    (h1 : 0 < form524 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form465 x)
    (h4 : form1292 x ≤ 0)
    (h5 : 0 ≤ form1684 x)
    (h6 : form1700 x ≤ 0)
    (h7 : 0 ≤ form1748 x)
    : False := by
  unfold form629 form524 form522 form465 form1292 form1684 form1700 form1748 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 262 would falsify these necessary sign disjuncts. -/
theorem conflict262 (x : Fin 35 → ℝ)
    (h0 : 0 < form629 x)
    (h1 : form100 x < 0)
    (h2 : form78 x < 0)
    (h3 : 0 ≤ form1260 x)
    (h4 : form1298 x ≤ 0)
    (h5 : form1540 x ≤ 0)
    (h6 : 0 ≤ form1612 x)
    (h7 : 0 ≤ form1685 x)
    : False := by
  unfold form629 form100 form78 form1260 form1298 form1540 form1612 form1685 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 2 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 263 would falsify these necessary sign disjuncts. -/
theorem conflict263 (x : Fin 35 → ℝ)
    (h0 : 0 < form627 x)
    (h1 : 0 < form624 x)
    (h2 : 0 < form620 x)
    (h3 : 0 < form615 x)
    (h4 : 0 < form510 x)
    (h5 : 0 < form471 x)
    (h6 : form1274 x ≤ 0)
    (h7 : 0 ≤ form1538 x)
    : False := by
  unfold form627 form624 form620 form615 form510 form471 form1274 form1538 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 264 would falsify these necessary sign disjuncts. -/
theorem conflict264 (x : Fin 35 → ℝ)
    (h0 : 0 < form627 x)
    (h1 : 0 < form524 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form179 x)
    (h4 : form883 x ≤ 0)
    (h5 : form1260 x ≤ 0)
    (h6 : 0 ≤ form1487 x)
    (h7 : form1685 x ≤ 0)
    : False := by
  unfold form627 form524 form522 form179 form883 form1260 form1487 form1685 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 265 would falsify these necessary sign disjuncts. -/
theorem conflict265 (x : Fin 35 → ℝ)
    (h0 : 0 < form524 x)
    (h1 : 0 < form522 x)
    (h2 : 0 < form465 x)
    (h3 : form1292 x ≤ 0)
    (h4 : 0 ≤ form1356 x)
    (h5 : form1540 x ≤ 0)
    (h6 : 0 ≤ form1684 x)
    (h7 : 0 ≤ form1732 x)
    : False := by
  unfold form524 form522 form465 form1292 form1356 form1540 form1684 form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 266 would falsify these necessary sign disjuncts. -/
theorem conflict266 (x : Fin 35 → ℝ)
    (h0 : 0 < form522 x)
    (h1 : 0 < form519 x)
    (h2 : 0 < form515 x)
    (h3 : 0 < form471 x)
    (h4 : 0 < form465 x)
    (h5 : 0 < form252 x)
    (h6 : 0 ≤ form1514 x)
    (h7 : form1554 x ≤ 0)
    : False := by
  unfold form522 form519 form515 form471 form465 form252 form1514 form1554 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 267 would falsify these necessary sign disjuncts. -/
theorem conflict267 (x : Fin 35 → ℝ)
    (h0 : 0 < form1764 x)
    (h1 : 0 < form719 x)
    (h2 : 0 < form629 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form519 x)
    (h6 : 0 < form465 x)
    (h7 : form80 x < 0)
    (h8 : form1540 x ≤ 0)
    : False := by
  unfold form1764 form719 form629 form524 form522 form519 form465 form80 form1540 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 268 would falsify these necessary sign disjuncts. -/
theorem conflict268 (x : Fin 35 → ℝ)
    (h0 : 0 < form1752 x)
    (h1 : 0 < form1684 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form629 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form465 x)
    (h8 : form1540 x ≤ 0)
    : False := by
  unfold form1752 form1684 form719 form717 form629 form524 form522 form465 form1540 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 2 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 269 would falsify these necessary sign disjuncts. -/
theorem conflict269 (x : Fin 35 → ℝ)
    (h0 : 0 < form1700 x)
    (h1 : 0 < form719 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form519 x)
    (h5 : 0 < form465 x)
    (h6 : form1540 x ≤ 0)
    (h7 : form1596 x ≤ 0)
    (h8 : 0 ≤ form1764 x)
    : False := by
  unfold form1700 form719 form524 form522 form519 form465 form1540 form1596 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 4 * h3 + 2 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 270 would falsify these necessary sign disjuncts. -/
theorem conflict270 (x : Fin 35 → ℝ)
    (h0 : form1686 x < 0)
    (h1 : 0 < form1684 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form465 x)
    (h5 : form1260 x ≤ 0)
    (h6 : 0 ≤ form1540 x)
    (h7 : form1652 x ≤ 0)
    (h8 : form1685 x ≤ 0)
    : False := by
  unfold form1686 form1684 form524 form522 form465 form1260 form1540 form1652 form1685 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 271 would falsify these necessary sign disjuncts. -/
theorem conflict271 (x : Fin 35 → ℝ)
    (h0 : form1686 x < 0)
    (h1 : 0 < form629 x)
    (h2 : 0 < form627 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form471 x)
    (h6 : 0 < form465 x)
    (h7 : form404 x < 0)
    (h8 : 0 ≤ form1679 x)
    : False := by
  unfold form1686 form629 form627 form524 form522 form471 form465 form404 form1679 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 272 would falsify these necessary sign disjuncts. -/
theorem conflict272 (x : Fin 35 → ℝ)
    (h0 : 0 < form1685 x)
    (h1 : 0 < form719 x)
    (h2 : 0 < form629 x)
    (h3 : 0 < form627 x)
    (h4 : 0 < form519 x)
    (h5 : 0 < form471 x)
    (h6 : form116 x < 0)
    (h7 : 0 ≤ form1372 x)
    (h8 : form1540 x ≤ 0)
    : False := by
  unfold form1685 form719 form629 form627 form519 form471 form116 form1372 form1540 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 273 would falsify these necessary sign disjuncts. -/
theorem conflict273 (x : Fin 35 → ℝ)
    (h0 : form1685 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form624 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form519 x)
    (h6 : 0 < form465 x)
    (h7 : form1652 x ≤ 0)
    (h8 : 0 ≤ form1738 x)
    : False := by
  unfold form1685 form719 form624 form524 form522 form519 form465 form1652 form1738 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 274 would falsify these necessary sign disjuncts. -/
theorem conflict274 (x : Fin 35 → ℝ)
    (h0 : form1685 x < 0)
    (h1 : 0 < form627 x)
    (h2 : 0 < form624 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form471 x)
    (h6 : 0 < form465 x)
    (h7 : form404 x < 0)
    (h8 : 0 ≤ form1679 x)
    : False := by
  unfold form1685 form627 form624 form524 form522 form471 form465 form404 form1679 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 275 would falsify these necessary sign disjuncts. -/
theorem conflict275 (x : Fin 35 → ℝ)
    (h0 : form1685 x < 0)
    (h1 : 0 < form524 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form465 x)
    (h4 : form404 x < 0)
    (h5 : 0 ≤ form1298 x)
    (h6 : 0 ≤ form1400 x)
    (h7 : form1596 x ≤ 0)
    (h8 : 0 ≤ form1748 x)
    : False := by
  unfold form1685 form524 form522 form465 form404 form1298 form1400 form1596 form1748 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 276 would falsify these necessary sign disjuncts. -/
theorem conflict276 (x : Fin 35 → ℝ)
    (h0 : 0 < form1684 x)
    (h1 : 0 < form629 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form181 x)
    (h5 : form80 x < 0)
    (h6 : 0 ≤ form1250 x)
    (h7 : form1298 x ≤ 0)
    (h8 : form1321 x ≤ 0)
    : False := by
  unfold form1684 form629 form524 form522 form181 form80 form1250 form1298 form1321 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 277 would falsify these necessary sign disjuncts. -/
theorem conflict277 (x : Fin 35 → ℝ)
    (h0 : 0 < form1596 x)
    (h1 : 0 < form734 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form515 x)
    (h4 : 0 < form179 x)
    (h5 : 0 ≤ form965 x)
    (h6 : 0 ≤ form1321 x)
    (h7 : form1604 x ≤ 0)
    (h8 : form1700 x ≤ 0)
    : False := by
  unfold form1596 form734 form731 form515 form179 form965 form1321 form1604 form1700 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 278 would falsify these necessary sign disjuncts. -/
theorem conflict278 (x : Fin 35 → ℝ)
    (h0 : form1585 x < 0)
    (h1 : 0 < form723 x)
    (h2 : 0 < form629 x)
    (h3 : 0 < form627 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 ≤ form1298 x)
    (h7 : 0 ≤ form1400 x)
    (h8 : form1540 x ≤ 0)
    : False := by
  unfold form1585 form723 form629 form627 form524 form522 form1298 form1400 form1540 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 279 would falsify these necessary sign disjuncts. -/
theorem conflict279 (x : Fin 35 → ℝ)
    (h0 : 0 < form1548 x)
    (h1 : 0 < form629 x)
    (h2 : 0 < form627 x)
    (h3 : 0 < form624 x)
    (h4 : 0 < form620 x)
    (h5 : 0 < form615 x)
    (h6 : 0 < form510 x)
    (h7 : 0 < form471 x)
    (h8 : form1284 x ≤ 0)
    : False := by
  unfold form1548 form629 form627 form624 form620 form615 form510 form471 form1284 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 280 would falsify these necessary sign disjuncts. -/
theorem conflict280 (x : Fin 35 → ℝ)
    (h0 : 0 < form1225 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form629 x)
    (h4 : 0 < form627 x)
    (h5 : 0 ≤ form1260 x)
    (h6 : form1540 x ≤ 0)
    (h7 : form1585 x ≤ 0)
    (h8 : 0 ≤ form1685 x)
    : False := by
  unfold form1225 form731 form719 form629 form627 form1260 form1540 form1585 form1685 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 281 would falsify these necessary sign disjuncts. -/
theorem conflict281 (x : Fin 35 → ℝ)
    (h0 : form1159 x < 0)
    (h1 : 0 < form629 x)
    (h2 : 0 < form627 x)
    (h3 : 0 < form624 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form471 x)
    (h7 : form80 x < 0)
    (h8 : form78 x < 0)
    : False := by
  unfold form1159 form629 form627 form624 form524 form522 form471 form80 form78 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 282 would falsify these necessary sign disjuncts. -/
theorem conflict282 (x : Fin 35 → ℝ)
    (h0 : form1120 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form519 x)
    (h5 : 0 < form465 x)
    (h6 : form116 x < 0)
    (h7 : form80 x < 0)
    (h8 : form78 x < 0)
    : False := by
  unfold form1120 form719 form524 form522 form519 form465 form116 form80 form78 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 283 would falsify these necessary sign disjuncts. -/
theorem conflict283 (x : Fin 35 → ℝ)
    (h0 : form1072 x < 0)
    (h1 : 0 < form629 x)
    (h2 : 0 < form627 x)
    (h3 : 0 < form624 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form519 x)
    (h6 : 0 < form471 x)
    (h7 : form116 x < 0)
    (h8 : form78 x < 0)
    : False := by
  unfold form1072 form629 form627 form624 form522 form519 form471 form116 form78 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 284 would falsify these necessary sign disjuncts. -/
theorem conflict284 (x : Fin 35 → ℝ)
    (h0 : form824 x < 0)
    (h1 : 0 < form627 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form179 x)
    (h5 : form1260 x ≤ 0)
    (h6 : 0 ≤ form1298 x)
    (h7 : 0 ≤ form1424 x)
    (h8 : form1685 x ≤ 0)
    : False := by
  unfold form824 form627 form524 form522 form179 form1260 form1298 form1424 form1685 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 2 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 285 would falsify these necessary sign disjuncts. -/
theorem conflict285 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form717 x)
    (h3 : 0 < form629 x)
    (h4 : 0 < form627 x)
    (h5 : 0 < form624 x)
    (h6 : 0 ≤ form1400 x)
    (h7 : form1585 x ≤ 0)
    (h8 : form1700 x ≤ 0)
    : False := by
  unfold form731 form729 form717 form629 form627 form624 form1400 form1585 form1700 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 286 would falsify these necessary sign disjuncts. -/
theorem conflict286 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form717 x)
    (h3 : 0 < form627 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form471 x)
    (h6 : 0 < form465 x)
    (h7 : form78 x < 0)
    (h8 : form1146 x ≤ 0)
    : False := by
  unfold form731 form729 form717 form627 form522 form471 form465 form78 form1146 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 287 would falsify these necessary sign disjuncts. -/
theorem conflict287 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form717 x)
    (h3 : 0 < form627 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form471 x)
    (h6 : form78 x < 0)
    (h7 : form1321 x ≤ 0)
    (h8 : 0 ≤ form1640 x)
    : False := by
  unfold form731 form729 form717 form627 form522 form471 form78 form1321 form1640 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 288 would falsify these necessary sign disjuncts. -/
theorem conflict288 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form717 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form519 x)
    (h6 : form1260 x ≤ 0)
    (h7 : form1321 x ≤ 0)
    (h8 : 0 ≤ form1424 x)
    : False := by
  unfold form731 form729 form717 form524 form522 form519 form1260 form1321 form1424 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 289 would falsify these necessary sign disjuncts. -/
theorem conflict289 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form717 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form252 x)
    (h5 : 0 < form181 x)
    (h6 : form78 x < 0)
    (h7 : 0 ≤ form1400 x)
    (h8 : form1724 x ≤ 0)
    : False := by
  unfold form731 form729 form717 form522 form252 form181 form78 form1400 form1724 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 290 would falsify these necessary sign disjuncts. -/
theorem conflict290 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form629 x)
    (h3 : 0 < form627 x)
    (h4 : 0 < form471 x)
    (h5 : 0 < form252 x)
    (h6 : 0 ≤ form945 x)
    (h7 : form1686 x ≤ 0)
    (h8 : form1756 x ≤ 0)
    : False := by
  unfold form731 form729 form629 form627 form471 form252 form945 form1686 form1756 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 291 would falsify these necessary sign disjuncts. -/
theorem conflict291 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form629 x)
    (h2 : 0 < form627 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form471 x)
    (h6 : 0 < form465 x)
    (h7 : form80 x < 0)
    (h8 : form1192 x ≤ 0)
    : False := by
  unfold form719 form629 form627 form524 form522 form471 form465 form80 form1192 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 292 would falsify these necessary sign disjuncts. -/
theorem conflict292 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form629 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form519 x)
    (h5 : 0 < form465 x)
    (h6 : form80 x < 0)
    (h7 : form1540 x ≤ 0)
    (h8 : 0 ≤ form1764 x)
    : False := by
  unfold form719 form629 form524 form522 form519 form465 form80 form1540 form1764 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 293 would falsify these necessary sign disjuncts. -/
theorem conflict293 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form629 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form181 x)
    (h5 : 0 < form179 x)
    (h6 : form80 x < 0)
    (h7 : form1532 x ≤ 0)
    (h8 : 0 ≤ form1554 x)
    : False := by
  unfold form719 form629 form524 form522 form181 form179 form80 form1532 form1554 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 3 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 294 would falsify these necessary sign disjuncts. -/
theorem conflict294 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form629 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form471 x)
    (h4 : 0 < form465 x)
    (h5 : 0 < form181 x)
    (h6 : form80 x < 0)
    (h7 : form1345 x ≤ 0)
    (h8 : 0 ≤ form1514 x)
    : False := by
  unfold form719 form629 form524 form471 form465 form181 form80 form1345 form1514 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 295 would falsify these necessary sign disjuncts. -/
theorem conflict295 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form629 x)
    (h2 : 0 < form524 x)
    (h3 : 0 < form252 x)
    (h4 : 0 < form181 x)
    (h5 : 0 < form179 x)
    (h6 : form80 x < 0)
    (h7 : 0 ≤ form1226 x)
    (h8 : form1708 x ≤ 0)
    : False := by
  unfold form719 form629 form524 form252 form181 form179 form80 form1226 form1708 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 296 would falsify these necessary sign disjuncts. -/
theorem conflict296 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form627 x)
    (h2 : 0 < form624 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form519 x)
    (h5 : 0 < form471 x)
    (h6 : 0 < form465 x)
    (h7 : form116 x < 0)
    (h8 : form1042 x ≤ 0)
    : False := by
  unfold form719 form627 form624 form522 form519 form471 form465 form116 form1042 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 297 would falsify these necessary sign disjuncts. -/
theorem conflict297 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form524 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form519 x)
    (h4 : 0 < form465 x)
    (h5 : form116 x < 0)
    (h6 : form80 x < 0)
    (h7 : form78 x < 0)
    (h8 : form1120 x ≤ 0)
    : False := by
  unfold form719 form524 form522 form519 form465 form116 form80 form78 form1120 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 298 would falsify these necessary sign disjuncts. -/
theorem conflict298 (x : Fin 35 → ℝ)
    (h0 : 0 < form629 x)
    (h1 : 0 < form627 x)
    (h2 : 0 < form624 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form471 x)
    (h6 : form80 x < 0)
    (h7 : form78 x < 0)
    (h8 : form1159 x ≤ 0)
    : False := by
  unfold form629 form627 form624 form524 form522 form471 form80 form78 form1159 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 299 would falsify these necessary sign disjuncts. -/
theorem conflict299 (x : Fin 35 → ℝ)
    (h0 : 0 < form629 x)
    (h1 : 0 < form627 x)
    (h2 : 0 < form624 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form519 x)
    (h5 : 0 < form471 x)
    (h6 : form116 x < 0)
    (h7 : form78 x < 0)
    (h8 : form1072 x ≤ 0)
    : False := by
  unfold form629 form627 form624 form522 form519 form471 form116 form78 form1072 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

#print axioms conflict299
end E827Upper.Hard34293612544
