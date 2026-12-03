module

public import Proof.HardForms34327166976
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace E827Upper.Hard34327166976
set_option maxHeartbeats 0
set_option maxRecDepth 20000

/-- Falsifying clause 200 would falsify these necessary sign disjuncts. -/
theorem conflict200 (x : Fin 35 → ℝ)
    (h0 : form1565 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form519 x)
    (h3 : 0 < form246 x)
    (h4 : form180 x < 0)
    (h5 : 0 < form179 x)
    (h6 : form116 x < 0)
    (h7 : form80 x < 0)
    (h8 : 0 < form62 x)
    : False := by
  unfold form1565 form719 form519 form246 form180 form179 form116 form80 form62 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 201 would falsify these necessary sign disjuncts. -/
theorem conflict201 (x : Fin 35 → ℝ)
    (h0 : form1221 x < 0)
    (h1 : 0 < form1196 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form519 x)
    (h4 : 0 < form515 x)
    (h5 : 0 < form510 x)
    (h6 : 0 < form504 x)
    (h7 : form470 x < 0)
    (h8 : 0 < form465 x)
    : False := by
  unfold form1221 form1196 form522 form519 form515 form510 form504 form470 form465 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 202 would falsify these necessary sign disjuncts. -/
theorem conflict202 (x : Fin 35 → ℝ)
    (h0 : form1214 x < 0)
    (h1 : 0 < form624 x)
    (h2 : 0 < form620 x)
    (h3 : form470 x < 0)
    (h4 : 0 < form465 x)
    (h5 : 0 < form429 x)
    (h6 : form247 x < 0)
    (h7 : 0 < form133 x)
    (h8 : 0 < form62 x)
    : False := by
  unfold form1214 form624 form620 form470 form465 form429 form247 form133 form62 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 203 would falsify these necessary sign disjuncts. -/
theorem conflict203 (x : Fin 35 → ℝ)
    (h0 : form1175 x < 0)
    (h1 : 0 < form522 x)
    (h2 : 0 < form519 x)
    (h3 : form470 x < 0)
    (h4 : 0 < form465 x)
    (h5 : form180 x < 0)
    (h6 : form80 x < 0)
    (h7 : form78 x < 0)
    (h8 : 0 < form62 x)
    : False := by
  unfold form1175 form522 form519 form470 form465 form180 form80 form78 form62 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 204 would falsify these necessary sign disjuncts. -/
theorem conflict204 (x : Fin 35 → ℝ)
    (h0 : form1076 x < 0)
    (h1 : 0 < form629 x)
    (h2 : 0 < form624 x)
    (h3 : 0 < form620 x)
    (h4 : 0 < form615 x)
    (h5 : 0 < form510 x)
    (h6 : 0 < form429 x)
    (h7 : 0 ≤ form1116 x)
    (h8 : form1196 x ≤ 0)
    : False := by
  unfold form1076 form629 form624 form620 form615 form510 form429 form1116 form1196 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 2 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 205 would falsify these necessary sign disjuncts. -/
theorem conflict205 (x : Fin 35 → ℝ)
    (h0 : form1065 x < 0)
    (h1 : 0 < form620 x)
    (h2 : 0 < form615 x)
    (h3 : 0 < form510 x)
    (h4 : form180 x < 0)
    (h5 : 0 ≤ form1066 x)
    (h6 : form1196 x ≤ 0)
    (h7 : form1340 x ≤ 0)
    (h8 : 0 ≤ form1660 x)
    : False := by
  unfold form1065 form620 form615 form510 form180 form1066 form1196 form1340 form1660 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 206 would falsify these necessary sign disjuncts. -/
theorem conflict206 (x : Fin 35 → ℝ)
    (h0 : 0 < form1044 x)
    (h1 : 0 < form1038 x)
    (h2 : 0 < form629 x)
    (h3 : 0 < form620 x)
    (h4 : 0 < form615 x)
    (h5 : 0 < form510 x)
    (h6 : form470 x < 0)
    (h7 : 0 < form429 x)
    (h8 : form1036 x ≤ 0)
    : False := by
  unfold form1044 form1038 form629 form620 form615 form510 form470 form429 form1036 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 2 * h5 + 1 * h6 + 2 * h7 + 2 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 207 would falsify these necessary sign disjuncts. -/
theorem conflict207 (x : Fin 35 → ℝ)
    (h0 : 0 < form1044 x)
    (h1 : 0 < form629 x)
    (h2 : 0 < form624 x)
    (h3 : 0 < form620 x)
    (h4 : 0 < form615 x)
    (h5 : 0 < form510 x)
    (h6 : form470 x < 0)
    (h7 : 0 < form429 x)
    (h8 : form1036 x ≤ 0)
    : False := by
  unfold form1044 form629 form624 form620 form615 form510 form470 form429 form1036 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 208 would falsify these necessary sign disjuncts. -/
theorem conflict208 (x : Fin 35 → ℝ)
    (h0 : 0 < form1029 x)
    (h1 : 0 < form522 x)
    (h2 : 0 < form515 x)
    (h3 : 0 < form510 x)
    (h4 : form470 x < 0)
    (h5 : 0 < form465 x)
    (h6 : form180 x < 0)
    (h7 : form1028 x ≤ 0)
    (h8 : form1244 x ≤ 0)
    : False := by
  unfold form1029 form522 form515 form510 form470 form465 form180 form1028 form1244 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 209 would falsify these necessary sign disjuncts. -/
theorem conflict209 (x : Fin 35 → ℝ)
    (h0 : 0 < form1029 x)
    (h1 : 0 < form522 x)
    (h2 : 0 < form515 x)
    (h3 : 0 < form510 x)
    (h4 : form470 x < 0)
    (h5 : 0 < form465 x)
    (h6 : 0 < form62 x)
    (h7 : form1028 x ≤ 0)
    (h8 : form1236 x ≤ 0)
    : False := by
  unfold form1029 form522 form515 form510 form470 form465 form62 form1028 form1236 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 210 would falsify these necessary sign disjuncts. -/
theorem conflict210 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : 0 < form522 x)
    (h2 : form470 x < 0)
    (h3 : 0 < form465 x)
    (h4 : 0 < form429 x)
    (h5 : 0 < form133 x)
    (h6 : 0 < form62 x)
    (h7 : 0 ≤ form1578 x)
    (h8 : form1668 x ≤ 0)
    : False := by
  unfold form1013 form522 form470 form465 form429 form133 form62 form1578 form1668 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 211 would falsify these necessary sign disjuncts. -/
theorem conflict211 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form133 x)
    (h5 : form116 x < 0)
    (h6 : form78 x < 0)
    (h7 : 0 < form62 x)
    (h8 : form1692 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form133 form116 form78 form62 form1692 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 212 would falsify these necessary sign disjuncts. -/
theorem conflict212 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form717 x)
    (h3 : 0 < form522 x)
    (h4 : form470 x < 0)
    (h5 : 0 < form465 x)
    (h6 : 0 < form429 x)
    (h7 : form78 x < 0)
    (h8 : form1146 x ≤ 0)
    : False := by
  unfold form731 form729 form717 form522 form470 form465 form429 form78 form1146 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 213 would falsify these necessary sign disjuncts. -/
theorem conflict213 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form624 x)
    (h2 : 0 < form620 x)
    (h3 : 0 < form615 x)
    (h4 : 0 < form510 x)
    (h5 : form180 x < 0)
    (h6 : form1196 x ≤ 0)
    (h7 : form1372 x ≤ 0)
    (h8 : 0 ≤ form1626 x)
    : False := by
  unfold form719 form624 form620 form615 form510 form180 form1196 form1372 form1626 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 214 would falsify these necessary sign disjuncts. -/
theorem conflict214 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form624 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form519 x)
    (h4 : form470 x < 0)
    (h5 : 0 < form465 x)
    (h6 : 0 < form429 x)
    (h7 : form116 x < 0)
    (h8 : form1042 x ≤ 0)
    : False := by
  unfold form719 form624 form522 form519 form470 form465 form429 form116 form1042 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 215 would falsify these necessary sign disjuncts. -/
theorem conflict215 (x : Fin 35 → ℝ)
    (h0 : 0 < form629 x)
    (h1 : 0 < form522 x)
    (h2 : form470 x < 0)
    (h3 : 0 < form429 x)
    (h4 : form180 x < 0)
    (h5 : 0 < form179 x)
    (h6 : 0 < form62 x)
    (h7 : form1028 x ≤ 0)
    (h8 : 0 ≤ form1100 x)
    : False := by
  unfold form629 form522 form470 form429 form180 form179 form62 form1028 form1100 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 216 would falsify these necessary sign disjuncts. -/
theorem conflict216 (x : Fin 35 → ℝ)
    (h0 : 0 < form624 x)
    (h1 : 0 < form620 x)
    (h2 : 0 < form615 x)
    (h3 : 0 < form510 x)
    (h4 : 0 < form465 x)
    (h5 : 0 < form429 x)
    (h6 : 0 < form133 x)
    (h7 : form1370 x ≤ 0)
    (h8 : 0 ≤ form1578 x)
    : False := by
  unfold form624 form620 form615 form510 form465 form429 form133 form1370 form1578 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 217 would falsify these necessary sign disjuncts. -/
theorem conflict217 (x : Fin 35 → ℝ)
    (h0 : 0 < form624 x)
    (h1 : 0 < form620 x)
    (h2 : 0 < form615 x)
    (h3 : 0 < form510 x)
    (h4 : 0 < form429 x)
    (h5 : 0 < form133 x)
    (h6 : form1196 x ≤ 0)
    (h7 : 0 ≤ form1425 x)
    (h8 : form1612 x ≤ 0)
    : False := by
  unfold form624 form620 form615 form510 form429 form133 form1196 form1425 form1612 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 218 would falsify these necessary sign disjuncts. -/
theorem conflict218 (x : Fin 35 → ℝ)
    (h0 : 0 < form522 x)
    (h1 : 0 < form519 x)
    (h2 : form470 x < 0)
    (h3 : 0 < form465 x)
    (h4 : form180 x < 0)
    (h5 : form116 x < 0)
    (h6 : form78 x < 0)
    (h7 : 0 < form62 x)
    (h8 : form1088 x ≤ 0)
    : False := by
  unfold form522 form519 form470 form465 form180 form116 form78 form62 form1088 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 219 would falsify these necessary sign disjuncts. -/
theorem conflict219 (x : Fin 35 → ℝ)
    (h0 : 0 < form522 x)
    (h1 : 0 < form519 x)
    (h2 : form470 x < 0)
    (h3 : 0 < form465 x)
    (h4 : form180 x < 0)
    (h5 : form80 x < 0)
    (h6 : form78 x < 0)
    (h7 : 0 < form62 x)
    (h8 : form1175 x ≤ 0)
    : False := by
  unfold form522 form519 form470 form465 form180 form80 form78 form62 form1175 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 220 would falsify these necessary sign disjuncts. -/
theorem conflict220 (x : Fin 35 → ℝ)
    (h0 : 0 < form522 x)
    (h1 : 0 < form519 x)
    (h2 : 0 < form465 x)
    (h3 : form180 x < 0)
    (h4 : 0 < form179 x)
    (h5 : 0 < form175 x)
    (h6 : 0 < form133 x)
    (h7 : 0 < form62 x)
    (h8 : form1486 x ≤ 0)
    : False := by
  unfold form522 form519 form465 form180 form179 form175 form133 form62 form1486 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 221 would falsify these necessary sign disjuncts. -/
theorem conflict221 (x : Fin 35 → ℝ)
    (h0 : 0 < form522 x)
    (h1 : 0 < form465 x)
    (h2 : form180 x < 0)
    (h3 : 0 < form179 x)
    (h4 : 0 < form133 x)
    (h5 : 0 < form62 x)
    (h6 : 0 < form57 x)
    (h7 : 0 ≤ form1578 x)
    (h8 : form1652 x ≤ 0)
    : False := by
  unfold form522 form465 form180 form179 form133 form62 form57 form1578 form1652 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 222 would falsify these necessary sign disjuncts. -/
theorem conflict222 (x : Fin 35 → ℝ)
    (h0 : 0 < form1733 x)
    (h1 : 0 < form1108 x)
    (h2 : 0 < form629 x)
    (h3 : 0 < form620 x)
    (h4 : 0 < form615 x)
    (h5 : 0 < form510 x)
    (h6 : 0 < form429 x)
    (h7 : form1076 x ≤ 0)
    (h8 : form1196 x ≤ 0)
    (h9 : form1734 x ≤ 0)
    : False := by
  unfold form1733 form1108 form629 form620 form615 form510 form429 form1076 form1196 form1734 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 223 would falsify these necessary sign disjuncts. -/
theorem conflict223 (x : Fin 35 → ℝ)
    (h0 : 0 < form1732 x)
    (h1 : 0 < form620 x)
    (h2 : 0 < form615 x)
    (h3 : 0 < form510 x)
    (h4 : form180 x < 0)
    (h5 : form116 x < 0)
    (h6 : form1196 x ≤ 0)
    (h7 : form1340 x ≤ 0)
    (h8 : 0 ≤ form1604 x)
    (h9 : form1734 x ≤ 0)
    : False := by
  unfold form1732 form620 form615 form510 form180 form116 form1196 form1340 form1604 form1734 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 224 would falsify these necessary sign disjuncts. -/
theorem conflict224 (x : Fin 35 → ℝ)
    (h0 : form1645 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form519 x)
    (h4 : 0 < form246 x)
    (h5 : form180 x < 0)
    (h6 : form116 x < 0)
    (h7 : form80 x < 0)
    (h8 : form78 x < 0)
    (h9 : 0 < form62 x)
    : False := by
  unfold form1645 form719 form522 form519 form246 form180 form116 form80 form78 form62 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 225 would falsify these necessary sign disjuncts. -/
theorem conflict225 (x : Fin 35 → ℝ)
    (h0 : form1525 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form624 x)
    (h3 : 0 < form620 x)
    (h4 : 0 < form615 x)
    (h5 : 0 < form429 x)
    (h6 : 0 < form246 x)
    (h7 : form180 x < 0)
    (h8 : form80 x < 0)
    (h9 : 0 < form62 x)
    : False := by
  unfold form1525 form719 form624 form620 form615 form429 form246 form180 form80 form62 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 226 would falsify these necessary sign disjuncts. -/
theorem conflict226 (x : Fin 35 → ℝ)
    (h0 : 0 < form1440 x)
    (h1 : 0 < form719 x)
    (h2 : 0 < form717 x)
    (h3 : 0 < form519 x)
    (h4 : form404 x < 0)
    (h5 : form180 x < 0)
    (h6 : form116 x < 0)
    (h7 : 0 < form62 x)
    (h8 : form1340 x ≤ 0)
    (h9 : 0 ≤ form1551 x)
    : False := by
  unfold form1440 form719 form717 form519 form404 form180 form116 form62 form1340 form1551 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 227 would falsify these necessary sign disjuncts. -/
theorem conflict227 (x : Fin 35 → ℝ)
    (h0 : form1381 x < 0)
    (h1 : 0 < form629 x)
    (h2 : 0 < form624 x)
    (h3 : 0 < form620 x)
    (h4 : 0 < form615 x)
    (h5 : form470 x < 0)
    (h6 : 0 < form429 x)
    (h7 : 0 < form246 x)
    (h8 : 0 < form179 x)
    (h9 : 0 < form175 x)
    : False := by
  unfold form1381 form629 form624 form620 form615 form470 form429 form246 form179 form175 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 228 would falsify these necessary sign disjuncts. -/
theorem conflict228 (x : Fin 35 → ℝ)
    (h0 : form1356 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form624 x)
    (h3 : 0 < form620 x)
    (h4 : 0 < form615 x)
    (h5 : 0 < form510 x)
    (h6 : form180 x < 0)
    (h7 : form80 x < 0)
    (h8 : form1196 x ≤ 0)
    (h9 : 0 ≤ form1676 x)
    : False := by
  unfold form1356 form719 form624 form620 form615 form510 form180 form80 form1196 form1676 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 229 would falsify these necessary sign disjuncts. -/
theorem conflict229 (x : Fin 35 → ℝ)
    (h0 : 0 < form1108 x)
    (h1 : form1046 x < 0)
    (h2 : 0 < form629 x)
    (h3 : 0 < form620 x)
    (h4 : 0 < form615 x)
    (h5 : 0 < form510 x)
    (h6 : 0 < form429 x)
    (h7 : 0 ≤ form1044 x)
    (h8 : form1076 x ≤ 0)
    (h9 : form1196 x ≤ 0)
    : False := by
  unfold form1108 form1046 form629 form620 form615 form510 form429 form1044 form1076 form1196 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 230 would falsify these necessary sign disjuncts. -/
theorem conflict230 (x : Fin 35 → ℝ)
    (h0 : 0 < form1066 x)
    (h1 : form1024 x < 0)
    (h2 : 0 < form719 x)
    (h3 : 0 < form629 x)
    (h4 : 0 < form522 x)
    (h5 : form116 x < 0)
    (h6 : form1044 x ≤ 0)
    (h7 : 0 ≤ form1108 x)
    (h8 : form1128 x ≤ 0)
    (h9 : form1196 x ≤ 0)
    : False := by
  unfold form1066 form1024 form719 form629 form522 form116 form1044 form1108 form1128 form1196 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 231 would falsify these necessary sign disjuncts. -/
theorem conflict231 (x : Fin 35 → ℝ)
    (h0 : form1065 x < 0)
    (h1 : 0 < form620 x)
    (h2 : 0 < form615 x)
    (h3 : 0 < form510 x)
    (h4 : form180 x < 0)
    (h5 : 0 ≤ form1066 x)
    (h6 : form1196 x ≤ 0)
    (h7 : form1340 x ≤ 0)
    (h8 : 0 ≤ form1604 x)
    (h9 : form1734 x ≤ 0)
    : False := by
  unfold form1065 form620 form615 form510 form180 form1066 form1196 form1340 form1604 form1734 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 232 would falsify these necessary sign disjuncts. -/
theorem conflict232 (x : Fin 35 → ℝ)
    (h0 : form1046 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form629 x)
    (h3 : 0 < form510 x)
    (h4 : 0 < form429 x)
    (h5 : 0 ≤ form1044 x)
    (h6 : 0 ≤ form1340 x)
    (h7 : form1480 x ≤ 0)
    (h8 : form1604 x ≤ 0)
    (h9 : 0 ≤ form1727 x)
    : False := by
  unfold form1046 form719 form629 form510 form429 form1044 form1340 form1480 form1604 form1727 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 233 would falsify these necessary sign disjuncts. -/
theorem conflict233 (x : Fin 35 → ℝ)
    (h0 : 0 < form1029 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form510 x)
    (h4 : form116 x < 0)
    (h5 : 0 ≤ form955 x)
    (h6 : 0 ≤ form978 x)
    (h7 : form1028 x ≤ 0)
    (h8 : 0 ≤ form1065 x)
    (h9 : form1340 x ≤ 0)
    : False := by
  unfold form1029 form729 form522 form510 form116 form955 form978 form1028 form1065 form1340 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 234 would falsify these necessary sign disjuncts. -/
theorem conflict234 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form133 x)
    (h5 : form116 x < 0)
    (h6 : form80 x < 0)
    (h7 : form78 x < 0)
    (h8 : 0 ≤ form1092 x)
    (h9 : form1116 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form133 form116 form80 form78 form1092 form1116 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 235 would falsify these necessary sign disjuncts. -/
theorem conflict235 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form717 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form519 x)
    (h5 : form470 x < 0)
    (h6 : form180 x < 0)
    (h7 : 0 < form62 x)
    (h8 : form1340 x ≤ 0)
    (h9 : 0 ≤ form1594 x)
    : False := by
  unfold form731 form729 form717 form522 form519 form470 form180 form62 form1340 form1594 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 236 would falsify these necessary sign disjuncts. -/
theorem conflict236 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form629 x)
    (h2 : 0 < form522 x)
    (h3 : form470 x < 0)
    (h4 : 0 < form465 x)
    (h5 : 0 < form429 x)
    (h6 : form180 x < 0)
    (h7 : form80 x < 0)
    (h8 : 0 < form62 x)
    (h9 : form1224 x ≤ 0)
    : False := by
  unfold form719 form629 form522 form470 form465 form429 form180 form80 form62 form1224 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 237 would falsify these necessary sign disjuncts. -/
theorem conflict237 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form519 x)
    (h2 : 0 < form246 x)
    (h3 : form180 x < 0)
    (h4 : 0 < form179 x)
    (h5 : form116 x < 0)
    (h6 : form80 x < 0)
    (h7 : 0 < form62 x)
    (h8 : 0 ≤ form1060 x)
    (h9 : form1340 x ≤ 0)
    : False := by
  unfold form719 form519 form246 form180 form179 form116 form80 form62 form1060 form1340 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 238 would falsify these necessary sign disjuncts. -/
theorem conflict238 (x : Fin 35 → ℝ)
    (h0 : 0 < form629 x)
    (h1 : 0 < form624 x)
    (h2 : 0 < form620 x)
    (h3 : 0 < form615 x)
    (h4 : 0 < form510 x)
    (h5 : 0 < form465 x)
    (h6 : 0 < form429 x)
    (h7 : 0 < form133 x)
    (h8 : 0 < form62 x)
    (h9 : form1252 x ≤ 0)
    : False := by
  unfold form629 form624 form620 form615 form510 form465 form429 form133 form62 form1252 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 239 would falsify these necessary sign disjuncts. -/
theorem conflict239 (x : Fin 35 → ℝ)
    (h0 : 0 < form624 x)
    (h1 : 0 < form620 x)
    (h2 : 0 < form615 x)
    (h3 : 0 < form510 x)
    (h4 : 0 < form429 x)
    (h5 : form180 x < 0)
    (h6 : form80 x < 0)
    (h7 : form1196 x ≤ 0)
    (h8 : form1340 x ≤ 0)
    (h9 : 0 ≤ form1436 x)
    : False := by
  unfold form624 form620 form615 form510 form429 form180 form80 form1196 form1340 form1436 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 240 would falsify these necessary sign disjuncts. -/
theorem conflict240 (x : Fin 35 → ℝ)
    (h0 : form1734 x < 0)
    (h1 : form1065 x < 0)
    (h2 : form1024 x < 0)
    (h3 : 0 < form629 x)
    (h4 : 0 < form620 x)
    (h5 : 0 < form615 x)
    (h6 : 0 < form510 x)
    (h7 : 0 ≤ form1066 x)
    (h8 : form1196 x ≤ 0)
    (h9 : form1340 x ≤ 0)
    (h10 : 0 ≤ form1604 x)
    : False := by
  unfold form1734 form1065 form1024 form629 form620 form615 form510 form1066 form1196 form1340 form1604 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 4 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 241 would falsify these necessary sign disjuncts. -/
theorem conflict241 (x : Fin 35 → ℝ)
    (h0 : form1542 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form522 x)
    (h5 : form470 x < 0)
    (h6 : 0 < form465 x)
    (h7 : 0 < form429 x)
    (h8 : 0 < form133 x)
    (h9 : form78 x < 0)
    (h10 : 0 < form62 x)
    : False := by
  unfold form1542 form731 form729 form717 form522 form470 form465 form429 form133 form78 form62 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 242 would falsify these necessary sign disjuncts. -/
theorem conflict242 (x : Fin 35 → ℝ)
    (h0 : form1356 x < 0)
    (h1 : 0 < form1066 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form510 x)
    (h8 : form180 x < 0)
    (h9 : 0 ≤ form902 x)
    (h10 : form1196 x ≤ 0)
    : False := by
  unfold form1356 form1066 form731 form729 form719 form717 form522 form510 form180 form902 form1196 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 243 would falsify these necessary sign disjuncts. -/
theorem conflict243 (x : Fin 35 → ℝ)
    (h0 : 0 < form1330 x)
    (h1 : 0 < form624 x)
    (h2 : 0 < form620 x)
    (h3 : 0 < form615 x)
    (h4 : 0 < form510 x)
    (h5 : 0 < form429 x)
    (h6 : 0 < form133 x)
    (h7 : 0 < form60 x)
    (h8 : 0 ≤ form1084 x)
    (h9 : form1108 x ≤ 0)
    (h10 : form1668 x ≤ 0)
    : False := by
  unfold form1330 form624 form620 form615 form510 form429 form133 form60 form1084 form1108 form1668 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 244 would falsify these necessary sign disjuncts. -/
theorem conflict244 (x : Fin 35 → ℝ)
    (h0 : form1223 x < 0)
    (h1 : 0 < form629 x)
    (h2 : 0 < form624 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form519 x)
    (h5 : form470 x < 0)
    (h6 : 0 < form465 x)
    (h7 : 0 < form429 x)
    (h8 : form180 x < 0)
    (h9 : form80 x < 0)
    (h10 : 0 < form62 x)
    : False := by
  unfold form1223 form629 form624 form522 form519 form470 form465 form429 form180 form80 form62 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 245 would falsify these necessary sign disjuncts. -/
theorem conflict245 (x : Fin 35 → ℝ)
    (h0 : form1143 x < 0)
    (h1 : 0 < form629 x)
    (h2 : 0 < form624 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form519 x)
    (h5 : form470 x < 0)
    (h6 : 0 < form465 x)
    (h7 : 0 < form429 x)
    (h8 : form180 x < 0)
    (h9 : form78 x < 0)
    (h10 : 0 < form62 x)
    : False := by
  unfold form1143 form629 form624 form522 form519 form470 form465 form429 form180 form78 form62 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 246 would falsify these necessary sign disjuncts. -/
theorem conflict246 (x : Fin 35 → ℝ)
    (h0 : form1077 x < 0)
    (h1 : 0 < form522 x)
    (h2 : 0 < form519 x)
    (h3 : 0 < form515 x)
    (h4 : 0 < form510 x)
    (h5 : 0 < form504 x)
    (h6 : form470 x < 0)
    (h7 : 0 < form465 x)
    (h8 : form180 x < 0)
    (h9 : 0 < form62 x)
    (h10 : 0 ≤ form1068 x)
    : False := by
  unfold form1077 form522 form519 form515 form510 form504 form470 form465 form180 form62 form1068 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 247 would falsify these necessary sign disjuncts. -/
theorem conflict247 (x : Fin 35 → ℝ)
    (h0 : form1065 x < 0)
    (h1 : form1024 x < 0)
    (h2 : 0 < form629 x)
    (h3 : 0 < form620 x)
    (h4 : 0 < form615 x)
    (h5 : 0 < form510 x)
    (h6 : 0 ≤ form1066 x)
    (h7 : form1196 x ≤ 0)
    (h8 : form1340 x ≤ 0)
    (h9 : 0 ≤ form1604 x)
    (h10 : form1734 x ≤ 0)
    : False := by
  unfold form1065 form1024 form629 form620 form615 form510 form1066 form1196 form1340 form1604 form1734 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 4 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 248 would falsify these necessary sign disjuncts. -/
theorem conflict248 (x : Fin 35 → ℝ)
    (h0 : form1065 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form624 x)
    (h3 : 0 < form620 x)
    (h4 : 0 < form615 x)
    (h5 : 0 < form510 x)
    (h6 : form180 x < 0)
    (h7 : 0 ≤ form1066 x)
    (h8 : form1196 x ≤ 0)
    (h9 : form1356 x ≤ 0)
    (h10 : 0 ≤ form1676 x)
    : False := by
  unfold form1065 form719 form624 form620 form615 form510 form180 form1066 form1196 form1356 form1676 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 249 would falsify these necessary sign disjuncts. -/
theorem conflict249 (x : Fin 35 → ℝ)
    (h0 : form1065 x < 0)
    (h1 : 0 < form624 x)
    (h2 : 0 < form620 x)
    (h3 : 0 < form615 x)
    (h4 : 0 < form510 x)
    (h5 : 0 < form429 x)
    (h6 : form180 x < 0)
    (h7 : 0 ≤ form1066 x)
    (h8 : form1196 x ≤ 0)
    (h9 : form1340 x ≤ 0)
    (h10 : 0 ≤ form1436 x)
    : False := by
  unfold form1065 form624 form620 form615 form510 form429 form180 form1066 form1196 form1340 form1436 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 250 would falsify these necessary sign disjuncts. -/
theorem conflict250 (x : Fin 35 → ℝ)
    (h0 : 0 < form1056 x)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form519 x)
    (h5 : form470 x < 0)
    (h6 : 0 < form429 x)
    (h7 : 0 < form246 x)
    (h8 : form80 x < 0)
    (h9 : 0 < form62 x)
    (h10 : form1340 x ≤ 0)
    : False := by
  unfold form1056 form1013 form719 form717 form519 form470 form429 form246 form80 form62 form1340 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 251 would falsify these necessary sign disjuncts. -/
theorem conflict251 (x : Fin 35 → ℝ)
    (h0 : form1046 x < 0)
    (h1 : 0 < form1028 x)
    (h2 : form911 x < 0)
    (h3 : 0 < form620 x)
    (h4 : 0 < form615 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form519 x)
    (h7 : 0 < form510 x)
    (h8 : 0 < form465 x)
    (h9 : 0 < form133 x)
    (h10 : form1196 x ≤ 0)
    : False := by
  unfold form1046 form1028 form911 form620 form615 form522 form519 form510 form465 form133 form1196 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 252 would falsify these necessary sign disjuncts. -/
theorem conflict252 (x : Fin 35 → ℝ)
    (h0 : form1041 x < 0)
    (h1 : 0 < form629 x)
    (h2 : 0 < form624 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form519 x)
    (h5 : form470 x < 0)
    (h6 : 0 < form465 x)
    (h7 : 0 < form429 x)
    (h8 : form180 x < 0)
    (h9 : form116 x < 0)
    (h10 : 0 < form62 x)
    : False := by
  unfold form1041 form629 form624 form522 form519 form470 form465 form429 form180 form116 form62 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 253 would falsify these necessary sign disjuncts. -/
theorem conflict253 (x : Fin 35 → ℝ)
    (h0 : 0 < form1029 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form510 x)
    (h5 : form116 x < 0)
    (h6 : form78 x < 0)
    (h7 : 0 ≤ form978 x)
    (h8 : form1028 x ≤ 0)
    (h9 : 0 ≤ form1066 x)
    (h10 : form1098 x ≤ 0)
    : False := by
  unfold form1029 form731 form729 form719 form510 form116 form78 form978 form1028 form1066 form1098 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 254 would falsify these necessary sign disjuncts. -/
theorem conflict254 (x : Fin 35 → ℝ)
    (h0 : form852 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form629 x)
    (h3 : form180 x < 0)
    (h4 : 0 < form133 x)
    (h5 : 0 < form62 x)
    (h6 : form1044 x ≤ 0)
    (h7 : 0 ≤ form1066 x)
    (h8 : 0 ≤ form1306 x)
    (h9 : 0 ≤ form1340 x)
    (h10 : form1734 x ≤ 0)
    : False := by
  unfold form852 form719 form629 form180 form133 form62 form1044 form1066 form1306 form1340 form1734 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 255 would falsify these necessary sign disjuncts. -/
theorem conflict255 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form717 x)
    (h3 : 0 < form522 x)
    (h4 : form470 x < 0)
    (h5 : 0 < form465 x)
    (h6 : 0 < form429 x)
    (h7 : 0 < form133 x)
    (h8 : form78 x < 0)
    (h9 : 0 < form62 x)
    (h10 : form1542 x ≤ 0)
    : False := by
  unfold form731 form729 form717 form522 form470 form465 form429 form133 form78 form62 form1542 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 256 would falsify these necessary sign disjuncts. -/
theorem conflict256 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form722 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form520 x)
    (h4 : form470 x < 0)
    (h5 : form180 x < 0)
    (h6 : form116 x < 0)
    (h7 : 0 < form62 x)
    (h8 : form1340 x ≤ 0)
    (h9 : 0 ≤ form1551 x)
    (h10 : form1649 x ≤ 0)
    : False := by
  unfold form731 form722 form719 form520 form470 form180 form116 form62 form1340 form1551 form1649 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 257 would falsify these necessary sign disjuncts. -/
theorem conflict257 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form629 x)
    (h2 : form180 x < 0)
    (h3 : 0 < form133 x)
    (h4 : 0 < form62 x)
    (h5 : form852 x ≤ 0)
    (h6 : form1044 x ≤ 0)
    (h7 : 0 ≤ form1066 x)
    (h8 : 0 ≤ form1306 x)
    (h9 : 0 ≤ form1340 x)
    (h10 : form1734 x ≤ 0)
    : False := by
  unfold form719 form629 form180 form133 form62 form852 form1044 form1066 form1306 form1340 form1734 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 258 would falsify these necessary sign disjuncts. -/
theorem conflict258 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form522 x)
    (h2 : 0 < form519 x)
    (h3 : form470 x < 0)
    (h4 : 0 < form465 x)
    (h5 : form180 x < 0)
    (h6 : form116 x < 0)
    (h7 : form80 x < 0)
    (h8 : form78 x < 0)
    (h9 : 0 < form62 x)
    (h10 : form1120 x ≤ 0)
    : False := by
  unfold form719 form522 form519 form470 form465 form180 form116 form80 form78 form62 form1120 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 259 would falsify these necessary sign disjuncts. -/
theorem conflict259 (x : Fin 35 → ℝ)
    (h0 : 0 < form629 x)
    (h1 : 0 < form624 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form519 x)
    (h4 : form470 x < 0)
    (h5 : 0 < form465 x)
    (h6 : 0 < form429 x)
    (h7 : form180 x < 0)
    (h8 : form116 x < 0)
    (h9 : 0 < form62 x)
    (h10 : form1041 x ≤ 0)
    : False := by
  unfold form629 form624 form522 form519 form470 form465 form429 form180 form116 form62 form1041 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 260 would falsify these necessary sign disjuncts. -/
theorem conflict260 (x : Fin 35 → ℝ)
    (h0 : 0 < form629 x)
    (h1 : 0 < form624 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form519 x)
    (h4 : form470 x < 0)
    (h5 : 0 < form465 x)
    (h6 : 0 < form429 x)
    (h7 : form180 x < 0)
    (h8 : form80 x < 0)
    (h9 : 0 < form62 x)
    (h10 : form1223 x ≤ 0)
    : False := by
  unfold form629 form624 form522 form519 form470 form465 form429 form180 form80 form62 form1223 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 261 would falsify these necessary sign disjuncts. -/
theorem conflict261 (x : Fin 35 → ℝ)
    (h0 : 0 < form629 x)
    (h1 : 0 < form624 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form519 x)
    (h4 : form470 x < 0)
    (h5 : 0 < form465 x)
    (h6 : 0 < form429 x)
    (h7 : form180 x < 0)
    (h8 : form78 x < 0)
    (h9 : 0 < form62 x)
    (h10 : form1143 x ≤ 0)
    : False := by
  unfold form629 form624 form522 form519 form470 form465 form429 form180 form78 form62 form1143 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 262 would falsify these necessary sign disjuncts. -/
theorem conflict262 (x : Fin 35 → ℝ)
    (h0 : 0 < form620 x)
    (h1 : 0 < form615 x)
    (h2 : 0 < form510 x)
    (h3 : form404 x < 0)
    (h4 : form180 x < 0)
    (h5 : form116 x < 0)
    (h6 : 0 ≤ form1084 x)
    (h7 : form1108 x ≤ 0)
    (h8 : form1340 x ≤ 0)
    (h9 : 0 ≤ form1551 x)
    (h10 : 0 ≤ form1660 x)
    : False := by
  unfold form620 form615 form510 form404 form180 form116 form1084 form1108 form1340 form1551 form1660 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 263 would falsify these necessary sign disjuncts. -/
theorem conflict263 (x : Fin 35 → ℝ)
    (h0 : form1735 x < 0)
    (h1 : form879 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : form470 x < 0)
    (h5 : form116 x < 0)
    (h6 : form793 x ≤ 0)
    (h7 : 0 ≤ form978 x)
    (h8 : form1340 x ≤ 0)
    (h9 : 0 ≤ form1551 x)
    (h10 : form1578 x ≤ 0)
    (h11 : form1733 x ≤ 0)
    : False := by
  unfold form1735 form879 form731 form729 form470 form116 form793 form978 form1340 form1551 form1578 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 264 would falsify these necessary sign disjuncts. -/
theorem conflict264 (x : Fin 35 → ℝ)
    (h0 : form1734 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form629 x)
    (h3 : 0 < form620 x)
    (h4 : 0 < form615 x)
    (h5 : 0 < form510 x)
    (h6 : form180 x < 0)
    (h7 : form1196 x ≤ 0)
    (h8 : form1372 x ≤ 0)
    (h9 : 0 ≤ form1551 x)
    (h10 : form1704 x ≤ 0)
    (h11 : 0 ≤ form1733 x)
    : False := by
  unfold form1734 form719 form629 form620 form615 form510 form180 form1196 form1372 form1551 form1704 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 265 would falsify these necessary sign disjuncts. -/
theorem conflict265 (x : Fin 35 → ℝ)
    (h0 : 0 < form1612 x)
    (h1 : 0 < form1013 x)
    (h2 : form867 x < 0)
    (h3 : 0 < form629 x)
    (h4 : 0 < form624 x)
    (h5 : 0 < form620 x)
    (h6 : 0 < form615 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form510 x)
    (h9 : 0 < form429 x)
    (h10 : form1028 x ≤ 0)
    (h11 : form1332 x ≤ 0)
    : False := by
  unfold form1612 form1013 form867 form629 form624 form620 form615 form522 form510 form429 form1028 form1332 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 6 * h2 + 5 * h3 + 3 * h4 + 2 * h5 + 2 * h6 + 1 * h7 + 2 * h8 + 5 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 266 would falsify these necessary sign disjuncts. -/
theorem conflict266 (x : Fin 35 → ℝ)
    (h0 : form1389 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form629 x)
    (h3 : 0 < form624 x)
    (h4 : 0 < form620 x)
    (h5 : 0 < form615 x)
    (h6 : 0 < form519 x)
    (h7 : form470 x < 0)
    (h8 : 0 < form429 x)
    (h9 : 0 < form246 x)
    (h10 : 0 < form179 x)
    (h11 : form116 x < 0)
    : False := by
  unfold form1389 form719 form629 form624 form620 form615 form519 form470 form429 form246 form179 form116 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 267 would falsify these necessary sign disjuncts. -/
theorem conflict267 (x : Fin 35 → ℝ)
    (h0 : form1214 x < 0)
    (h1 : 0 < form1029 x)
    (h2 : 0 < form624 x)
    (h3 : 0 < form620 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form510 x)
    (h7 : form470 x < 0)
    (h8 : 0 < form465 x)
    (h9 : 0 < form429 x)
    (h10 : 0 < form62 x)
    (h11 : form1028 x ≤ 0)
    : False := by
  unfold form1214 form1029 form624 form620 form522 form515 form510 form470 form465 form429 form62 form1028 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 268 would falsify these necessary sign disjuncts. -/
theorem conflict268 (x : Fin 35 → ℝ)
    (h0 : form1167 x < 0)
    (h1 : 0 < form629 x)
    (h2 : 0 < form624 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form519 x)
    (h5 : form470 x < 0)
    (h6 : 0 < form465 x)
    (h7 : 0 < form429 x)
    (h8 : form180 x < 0)
    (h9 : form80 x < 0)
    (h10 : form78 x < 0)
    (h11 : 0 < form62 x)
    : False := by
  unfold form1167 form629 form624 form522 form519 form470 form465 form429 form180 form80 form78 form62 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 269 would falsify these necessary sign disjuncts. -/
theorem conflict269 (x : Fin 35 → ℝ)
    (h0 : 0 < form1108 x)
    (h1 : 0 < form624 x)
    (h2 : 0 < form620 x)
    (h3 : 0 < form615 x)
    (h4 : 0 < form510 x)
    (h5 : form470 x < 0)
    (h6 : 0 < form429 x)
    (h7 : form116 x < 0)
    (h8 : form1028 x ≤ 0)
    (h9 : form1164 x ≤ 0)
    (h10 : form1340 x ≤ 0)
    (h11 : 0 ≤ form1604 x)
    : False := by
  unfold form1108 form624 form620 form615 form510 form470 form429 form116 form1028 form1164 form1340 form1604 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 270 would falsify these necessary sign disjuncts. -/
theorem conflict270 (x : Fin 35 → ℝ)
    (h0 : form1097 x < 0)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form519 x)
    (h5 : form404 x < 0)
    (h6 : 0 < form246 x)
    (h7 : form116 x < 0)
    (h8 : 0 < form62 x)
    (h9 : 0 ≤ form1065 x)
    (h10 : form1340 x ≤ 0)
    (h11 : 0 ≤ form1551 x)
    : False := by
  unfold form1097 form729 form719 form717 form519 form404 form246 form116 form62 form1065 form1340 form1551 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 3 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 271 would falsify these necessary sign disjuncts. -/
theorem conflict271 (x : Fin 35 → ℝ)
    (h0 : form1080 x < 0)
    (h1 : 0 < form629 x)
    (h2 : 0 < form624 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form519 x)
    (h5 : form470 x < 0)
    (h6 : 0 < form465 x)
    (h7 : 0 < form429 x)
    (h8 : form180 x < 0)
    (h9 : form116 x < 0)
    (h10 : form78 x < 0)
    (h11 : 0 < form62 x)
    : False := by
  unfold form1080 form629 form624 form522 form519 form470 form465 form429 form180 form116 form78 form62 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 272 would falsify these necessary sign disjuncts. -/
theorem conflict272 (x : Fin 35 → ℝ)
    (h0 : 0 < form1066 x)
    (h1 : form1024 x < 0)
    (h2 : 0 < form629 x)
    (h3 : 0 < form624 x)
    (h4 : 0 < form620 x)
    (h5 : 0 < form615 x)
    (h6 : 0 < form510 x)
    (h7 : form1065 x ≤ 0)
    (h8 : form1196 x ≤ 0)
    (h9 : form1340 x ≤ 0)
    (h10 : 0 ≤ form1604 x)
    (h11 : form1733 x ≤ 0)
    : False := by
  unfold form1066 form1024 form629 form624 form620 form615 form510 form1065 form1196 form1340 form1604 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 4 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 273 would falsify these necessary sign disjuncts. -/
theorem conflict273 (x : Fin 35 → ℝ)
    (h0 : form1065 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form624 x)
    (h3 : 0 < form620 x)
    (h4 : 0 < form615 x)
    (h5 : 0 < form510 x)
    (h6 : 0 < form429 x)
    (h7 : form180 x < 0)
    (h8 : 0 ≤ form1066 x)
    (h9 : form1196 x ≤ 0)
    (h10 : form1356 x ≤ 0)
    (h11 : 0 ≤ form1452 x)
    : False := by
  unfold form1065 form719 form624 form620 form615 form510 form429 form180 form1066 form1196 form1356 form1452 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 274 would falsify these necessary sign disjuncts. -/
theorem conflict274 (x : Fin 35 → ℝ)
    (h0 : 0 < form1029 x)
    (h1 : form867 x < 0)
    (h2 : 0 < form624 x)
    (h3 : 0 < form620 x)
    (h4 : 0 < form615 x)
    (h5 : 0 < form510 x)
    (h6 : form116 x < 0)
    (h7 : form1028 x ≤ 0)
    (h8 : 0 ≤ form1116 x)
    (h9 : form1172 x ≤ 0)
    (h10 : form1340 x ≤ 0)
    (h11 : 0 ≤ form1604 x)
    : False := by
  unfold form1029 form867 form624 form620 form615 form510 form116 form1028 form1116 form1172 form1340 form1604 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 2 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 2 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 275 would falsify these necessary sign disjuncts. -/
theorem conflict275 (x : Fin 35 → ℝ)
    (h0 : 0 < form1029 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form510 x)
    (h5 : 0 < form302 x)
    (h6 : form180 x < 0)
    (h7 : 0 ≤ form978 x)
    (h8 : form1028 x ≤ 0)
    (h9 : form1108 x ≤ 0)
    (h10 : 0 ≤ form1128 x)
    (h11 : form1604 x ≤ 0)
    : False := by
  unfold form1029 form731 form729 form522 form510 form302 form180 form978 form1028 form1108 form1128 form1604 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 276 would falsify these necessary sign disjuncts. -/
theorem conflict276 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : 0 < form719 x)
    (h2 : 0 < form519 x)
    (h3 : form470 x < 0)
    (h4 : 0 < form429 x)
    (h5 : form404 x < 0)
    (h6 : 0 < form246 x)
    (h7 : form116 x < 0)
    (h8 : 0 < form62 x)
    (h9 : 0 ≤ form1060 x)
    (h10 : form1340 x ≤ 0)
    (h11 : 0 ≤ form1551 x)
    : False := by
  unfold form1013 form719 form519 form470 form429 form404 form246 form116 form62 form1060 form1340 form1551 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 277 would falsify these necessary sign disjuncts. -/
theorem conflict277 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : 0 < form629 x)
    (h2 : 0 < form624 x)
    (h3 : 0 < form620 x)
    (h4 : 0 < form615 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form510 x)
    (h7 : form470 x < 0)
    (h8 : 0 < form429 x)
    (h9 : form1036 x ≤ 0)
    (h10 : 0 ≤ form1116 x)
    (h11 : form1196 x ≤ 0)
    : False := by
  unfold form1013 form629 form624 form620 form615 form522 form510 form470 form429 form1036 form1116 form1196 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 2 * h2 + 2 * h3 + 2 * h4 + 1 * h5 + 2 * h6 + 2 * h7 + 4 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 278 would falsify these necessary sign disjuncts. -/
theorem conflict278 (x : Fin 35 → ℝ)
    (h0 : form934 x < 0)
    (h1 : 0 < form620 x)
    (h2 : 0 < form615 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form510 x)
    (h5 : form180 x < 0)
    (h6 : 0 < form179 x)
    (h7 : 0 ≤ form1084 x)
    (h8 : form1108 x ≤ 0)
    (h9 : form1340 x ≤ 0)
    (h10 : 0 ≤ form1551 x)
    (h11 : form1734 x ≤ 0)
    : False := by
  unfold form934 form620 form615 form522 form510 form180 form179 form1084 form1108 form1340 form1551 form1734 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 279 would falsify these necessary sign disjuncts. -/
theorem conflict279 (x : Fin 35 → ℝ)
    (h0 : form883 x < 0)
    (h1 : 0 < form519 x)
    (h2 : form404 x < 0)
    (h3 : 0 < form133 x)
    (h4 : form116 x < 0)
    (h5 : form78 x < 0)
    (h6 : form793 x ≤ 0)
    (h7 : 0 ≤ form1028 x)
    (h8 : 0 ≤ form1058 x)
    (h9 : form1108 x ≤ 0)
    (h10 : 0 ≤ form1330 x)
    (h11 : 0 ≤ form1551 x)
    : False := by
  unfold form883 form519 form404 form133 form116 form78 form793 form1028 form1058 form1108 form1330 form1551 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 280 would falsify these necessary sign disjuncts. -/
theorem conflict280 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form519 x)
    (h6 : form180 x < 0)
    (h7 : form116 x < 0)
    (h8 : 0 < form62 x)
    (h9 : form1340 x ≤ 0)
    (h10 : form1401 x ≤ 0)
    (h11 : 0 ≤ form1551 x)
    : False := by
  unfold form731 form729 form719 form717 form522 form519 form180 form116 form62 form1340 form1401 form1551 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 281 would falsify these necessary sign disjuncts. -/
theorem conflict281 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form522 x)
    (h5 : form470 x < 0)
    (h6 : 0 < form465 x)
    (h7 : form180 x < 0)
    (h8 : form80 x < 0)
    (h9 : form78 x < 0)
    (h10 : 0 < form62 x)
    (h11 : form1177 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form522 form470 form465 form180 form80 form78 form62 form1177 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 282 would falsify these necessary sign disjuncts. -/
theorem conflict282 (x : Fin 35 → ℝ)
    (h0 : 0 < form629 x)
    (h1 : 0 < form624 x)
    (h2 : 0 < form620 x)
    (h3 : 0 < form615 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form510 x)
    (h6 : form470 x < 0)
    (h7 : 0 < form429 x)
    (h8 : form180 x < 0)
    (h9 : 0 < form179 x)
    (h10 : form1036 x ≤ 0)
    (h11 : 0 ≤ form1084 x)
    : False := by
  unfold form629 form624 form620 form615 form522 form510 form470 form429 form180 form179 form1036 form1084 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 283 would falsify these necessary sign disjuncts. -/
theorem conflict283 (x : Fin 35 → ℝ)
    (h0 : 0 < form629 x)
    (h1 : 0 < form624 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form519 x)
    (h4 : form470 x < 0)
    (h5 : 0 < form465 x)
    (h6 : 0 < form429 x)
    (h7 : form180 x < 0)
    (h8 : form116 x < 0)
    (h9 : form78 x < 0)
    (h10 : 0 < form62 x)
    (h11 : form1080 x ≤ 0)
    : False := by
  unfold form629 form624 form522 form519 form470 form465 form429 form180 form116 form78 form62 form1080 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 284 would falsify these necessary sign disjuncts. -/
theorem conflict284 (x : Fin 35 → ℝ)
    (h0 : 0 < form629 x)
    (h1 : 0 < form624 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form519 x)
    (h4 : form470 x < 0)
    (h5 : 0 < form465 x)
    (h6 : 0 < form429 x)
    (h7 : form180 x < 0)
    (h8 : form80 x < 0)
    (h9 : form78 x < 0)
    (h10 : 0 < form62 x)
    (h11 : form1167 x ≤ 0)
    : False := by
  unfold form629 form624 form522 form519 form470 form465 form429 form180 form80 form78 form62 form1167 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 285 would falsify these necessary sign disjuncts. -/
theorem conflict285 (x : Fin 35 → ℝ)
    (h0 : 0 < form624 x)
    (h1 : 0 < form620 x)
    (h2 : 0 < form615 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form519 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form510 x)
    (h7 : form470 x < 0)
    (h8 : 0 < form465 x)
    (h9 : 0 < form429 x)
    (h10 : form180 x < 0)
    (h11 : form1220 x ≤ 0)
    : False := by
  unfold form624 form620 form615 form522 form519 form515 form510 form470 form465 form429 form180 form1220 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 286 would falsify these necessary sign disjuncts. -/
theorem conflict286 (x : Fin 35 → ℝ)
    (h0 : 0 < form624 x)
    (h1 : 0 < form620 x)
    (h2 : 0 < form615 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form510 x)
    (h5 : 0 < form429 x)
    (h6 : form180 x < 0)
    (h7 : 0 < form179 x)
    (h8 : 0 < form133 x)
    (h9 : form1196 x ≤ 0)
    (h10 : 0 ≤ form1330 x)
    (h11 : form1668 x ≤ 0)
    : False := by
  unfold form624 form620 form615 form522 form510 form429 form180 form179 form133 form1196 form1330 form1668 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 287 would falsify these necessary sign disjuncts. -/
theorem conflict287 (x : Fin 35 → ℝ)
    (h0 : 0 < form624 x)
    (h1 : 0 < form620 x)
    (h2 : 0 < form615 x)
    (h3 : 0 < form510 x)
    (h4 : form470 x < 0)
    (h5 : 0 < form429 x)
    (h6 : form116 x < 0)
    (h7 : form1028 x ≤ 0)
    (h8 : 0 ≤ form1108 x)
    (h9 : form1164 x ≤ 0)
    (h10 : form1340 x ≤ 0)
    (h11 : 0 ≤ form1604 x)
    : False := by
  unfold form624 form620 form615 form510 form470 form429 form116 form1028 form1108 form1164 form1340 form1604 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 288 would falsify these necessary sign disjuncts. -/
theorem conflict288 (x : Fin 35 → ℝ)
    (h0 : 0 < form620 x)
    (h1 : 0 < form615 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form515 x)
    (h4 : 0 < form510 x)
    (h5 : 0 < form465 x)
    (h6 : 0 < form246 x)
    (h7 : 0 < form15 x)
    (h8 : 0 ≤ form1028 x)
    (h9 : form1196 x ≤ 0)
    (h10 : form1364 x ≤ 0)
    (h11 : 0 ≤ form1480 x)
    : False := by
  unfold form620 form615 form522 form515 form510 form465 form246 form15 form1028 form1196 form1364 form1480 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 289 would falsify these necessary sign disjuncts. -/
theorem conflict289 (x : Fin 35 → ℝ)
    (h0 : 0 < form522 x)
    (h1 : 0 < form519 x)
    (h2 : 0 < form515 x)
    (h3 : form470 x < 0)
    (h4 : 0 < form465 x)
    (h5 : form180 x < 0)
    (h6 : 0 < form179 x)
    (h7 : 0 < form133 x)
    (h8 : 0 < form62 x)
    (h9 : form1044 x ≤ 0)
    (h10 : 0 ≤ form1330 x)
    (h11 : form1652 x ≤ 0)
    : False := by
  unfold form522 form519 form515 form470 form465 form180 form179 form133 form62 form1044 form1330 form1652 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 3 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 290 would falsify these necessary sign disjuncts. -/
theorem conflict290 (x : Fin 35 → ℝ)
    (h0 : form1734 x < 0)
    (h1 : 0 < form1732 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form629 x)
    (h4 : 0 < form620 x)
    (h5 : 0 < form615 x)
    (h6 : 0 < form510 x)
    (h7 : 0 < form429 x)
    (h8 : 0 < form246 x)
    (h9 : 0 ≤ form1057 x)
    (h10 : form1196 x ≤ 0)
    (h11 : form1372 x ≤ 0)
    (h12 : 0 ≤ form1733 x)
    : False := by
  unfold form1734 form1732 form719 form629 form620 form615 form510 form429 form246 form1057 form1196 form1372 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 291 would falsify these necessary sign disjuncts. -/
theorem conflict291 (x : Fin 35 → ℝ)
    (h0 : form1734 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : form934 x < 0)
    (h3 : 0 < form620 x)
    (h4 : 0 < form615 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form510 x)
    (h7 : form470 x < 0)
    (h8 : 0 < form429 x)
    (h9 : form180 x < 0)
    (h10 : form1196 x ≤ 0)
    (h11 : form1340 x ≤ 0)
    (h12 : 0 ≤ form1551 x)
    : False := by
  unfold form1734 form1013 form934 form620 form615 form522 form510 form470 form429 form180 form1196 form1340 form1551 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 292 would falsify these necessary sign disjuncts. -/
theorem conflict292 (x : Fin 35 → ℝ)
    (h0 : 0 < form1732 x)
    (h1 : 0 < form620 x)
    (h2 : 0 < form615 x)
    (h3 : 0 < form510 x)
    (h4 : 0 < form465 x)
    (h5 : form180 x < 0)
    (h6 : 0 < form175 x)
    (h7 : 0 < form133 x)
    (h8 : 0 ≤ form1028 x)
    (h9 : form1196 x ≤ 0)
    (h10 : 0 ≤ form1401 x)
    (h11 : form1612 x ≤ 0)
    (h12 : form1734 x ≤ 0)
    : False := by
  unfold form1732 form620 form615 form510 form465 form180 form175 form133 form1028 form1196 form1401 form1612 form1734 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 293 would falsify these necessary sign disjuncts. -/
theorem conflict293 (x : Fin 35 → ℝ)
    (h0 : 0 < form1551 x)
    (h1 : form1378 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form519 x)
    (h7 : form470 x < 0)
    (h8 : 0 < form465 x)
    (h9 : form180 x < 0)
    (h10 : 0 < form62 x)
    (h11 : form1340 x ≤ 0)
    (h12 : form1425 x ≤ 0)
    : False := by
  unfold form1551 form1378 form731 form729 form717 form522 form519 form470 form465 form180 form62 form1340 form1425 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 2 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 294 would falsify these necessary sign disjuncts. -/
theorem conflict294 (x : Fin 35 → ℝ)
    (h0 : 0 < form1066 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form519 x)
    (h7 : 0 < form510 x)
    (h8 : form180 x < 0)
    (h9 : form116 x < 0)
    (h10 : 0 ≤ form902 x)
    (h11 : form1196 x ≤ 0)
    (h12 : form1340 x ≤ 0)
    : False := by
  unfold form1066 form731 form729 form719 form717 form522 form519 form510 form180 form116 form902 form1196 form1340 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 295 would falsify these necessary sign disjuncts. -/
theorem conflict295 (x : Fin 35 → ℝ)
    (h0 : 0 < form1029 x)
    (h1 : 0 < form624 x)
    (h2 : 0 < form620 x)
    (h3 : 0 < form615 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form510 x)
    (h7 : form470 x < 0)
    (h8 : 0 < form465 x)
    (h9 : 0 < form429 x)
    (h10 : form180 x < 0)
    (h11 : form1028 x ≤ 0)
    (h12 : form1220 x ≤ 0)
    : False := by
  unfold form1029 form624 form620 form615 form522 form515 form510 form470 form465 form429 form180 form1028 form1220 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 296 would falsify these necessary sign disjuncts. -/
theorem conflict296 (x : Fin 35 → ℝ)
    (h0 : 0 < form1029 x)
    (h1 : 0 < form624 x)
    (h2 : 0 < form620 x)
    (h3 : 0 < form615 x)
    (h4 : 0 < form510 x)
    (h5 : form470 x < 0)
    (h6 : form116 x < 0)
    (h7 : 0 < form62 x)
    (h8 : form1028 x ≤ 0)
    (h9 : 0 ≤ form1108 x)
    (h10 : form1140 x ≤ 0)
    (h11 : form1340 x ≤ 0)
    (h12 : 0 ≤ form1604 x)
    : False := by
  unfold form1029 form624 form620 form615 form510 form470 form116 form62 form1028 form1108 form1140 form1340 form1604 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 2 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 297 would falsify these necessary sign disjuncts. -/
theorem conflict297 (x : Fin 35 → ℝ)
    (h0 : 0 < form1029 x)
    (h1 : 0 < form624 x)
    (h2 : 0 < form620 x)
    (h3 : 0 < form615 x)
    (h4 : 0 < form510 x)
    (h5 : 0 < form429 x)
    (h6 : form116 x < 0)
    (h7 : form1028 x ≤ 0)
    (h8 : form1140 x ≤ 0)
    (h9 : 0 ≤ form1172 x)
    (h10 : form1196 x ≤ 0)
    (h11 : form1340 x ≤ 0)
    (h12 : 0 ≤ form1604 x)
    : False := by
  unfold form1029 form624 form620 form615 form510 form429 form116 form1028 form1140 form1172 form1196 form1340 form1604 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 2 * h3 + 3 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 298 would falsify these necessary sign disjuncts. -/
theorem conflict298 (x : Fin 35 → ℝ)
    (h0 : form1024 x < 0)
    (h1 : 0 < form629 x)
    (h2 : 0 < form620 x)
    (h3 : 0 < form615 x)
    (h4 : 0 < form510 x)
    (h5 : 0 < form429 x)
    (h6 : form404 x < 0)
    (h7 : 0 < form246 x)
    (h8 : 0 ≤ form1058 x)
    (h9 : 0 ≤ form1084 x)
    (h10 : form1108 x ≤ 0)
    (h11 : 0 ≤ form1527 x)
    (h12 : form1734 x ≤ 0)
    : False := by
  unfold form1024 form629 form620 form615 form510 form429 form404 form246 form1058 form1084 form1108 form1527 form1734 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 299 would falsify these necessary sign disjuncts. -/
theorem conflict299 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : 0 < form719 x)
    (h2 : 0 < form684 x)
    (h3 : form470 x < 0)
    (h4 : 0 < form429 x)
    (h5 : form404 x < 0)
    (h6 : 0 < form246 x)
    (h7 : form116 x < 0)
    (h8 : 0 < form62 x)
    (h9 : 0 ≤ form994 x)
    (h10 : 0 ≤ form1092 x)
    (h11 : form1340 x ≤ 0)
    (h12 : 0 ≤ form1551 x)
    : False := by
  unfold form1013 form719 form684 form470 form429 form404 form246 form116 form62 form994 form1092 form1340 form1551 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

#print axioms conflict299
end E827Upper.Hard34327166976
