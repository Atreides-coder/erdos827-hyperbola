module

public import Proof.HardForms34327166976
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace E827Upper.Hard34327166976
set_option maxHeartbeats 0
set_option maxRecDepth 20000

/-- Falsifying clause 300 would falsify these necessary sign disjuncts. -/
theorem conflict300 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form624 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form519 x)
    (h7 : form470 x < 0)
    (h8 : 0 < form465 x)
    (h9 : 0 < form429 x)
    (h10 : form116 x < 0)
    (h11 : form78 x < 0)
    (h12 : form1082 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form624 form522 form519 form470 form465 form429 form116 form78 form1082 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 301 would falsify these necessary sign disjuncts. -/
theorem conflict301 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form519 x)
    (h6 : 0 < form510 x)
    (h7 : form180 x < 0)
    (h8 : form116 x < 0)
    (h9 : 0 ≤ form902 x)
    (h10 : 0 ≤ form1066 x)
    (h11 : form1196 x ≤ 0)
    (h12 : form1340 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form522 form519 form510 form180 form116 form902 form1066 form1196 form1340 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 302 would falsify these necessary sign disjuncts. -/
theorem conflict302 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form519 x)
    (h6 : form470 x < 0)
    (h7 : form180 x < 0)
    (h8 : form116 x < 0)
    (h9 : 0 < form62 x)
    (h10 : form1340 x ≤ 0)
    (h11 : 0 ≤ form1551 x)
    (h12 : form1649 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form522 form519 form470 form180 form116 form62 form1340 form1551 form1649 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 303 would falsify these necessary sign disjuncts. -/
theorem conflict303 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form519 x)
    (h5 : form404 x < 0)
    (h6 : 0 < form246 x)
    (h7 : form116 x < 0)
    (h8 : 0 < form62 x)
    (h9 : 0 ≤ form1065 x)
    (h10 : form1129 x ≤ 0)
    (h11 : form1340 x ≤ 0)
    (h12 : 0 ≤ form1551 x)
    : False := by
  unfold form731 form729 form719 form717 form519 form404 form246 form116 form62 form1065 form1129 form1340 form1551 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 4 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 2 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 304 would falsify these necessary sign disjuncts. -/
theorem conflict304 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form717 x)
    (h3 : 0 < form629 x)
    (h4 : 0 < form624 x)
    (h5 : 0 < form620 x)
    (h6 : 0 < form615 x)
    (h7 : 0 < form510 x)
    (h8 : 0 < form429 x)
    (h9 : 0 < form133 x)
    (h10 : form78 x < 0)
    (h11 : 0 < form62 x)
    (h12 : form1516 x ≤ 0)
    : False := by
  unfold form731 form729 form717 form629 form624 form620 form615 form510 form429 form133 form78 form62 form1516 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 305 would falsify these necessary sign disjuncts. -/
theorem conflict305 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form717 x)
    (h3 : 0 < form624 x)
    (h4 : 0 < form620 x)
    (h5 : 0 < form615 x)
    (h6 : 0 < form510 x)
    (h7 : 0 < form429 x)
    (h8 : 0 < form133 x)
    (h9 : form78 x < 0)
    (h10 : form1196 x ≤ 0)
    (h11 : 0 ≤ form1504 x)
    (h12 : form1612 x ≤ 0)
    : False := by
  unfold form731 form729 form717 form624 form620 form615 form510 form429 form133 form78 form1196 form1504 form1612 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 306 would falsify these necessary sign disjuncts. -/
theorem conflict306 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form629 x)
    (h2 : 0 < form624 x)
    (h3 : 0 < form620 x)
    (h4 : 0 < form615 x)
    (h5 : 0 < form510 x)
    (h6 : 0 < form429 x)
    (h7 : form180 x < 0)
    (h8 : 0 < form133 x)
    (h9 : form80 x < 0)
    (h10 : 0 < form62 x)
    (h11 : 0 ≤ form1330 x)
    (h12 : form1364 x ≤ 0)
    : False := by
  unfold form719 form629 form624 form620 form615 form510 form429 form180 form133 form80 form62 form1330 form1364 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 3 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 307 would falsify these necessary sign disjuncts. -/
theorem conflict307 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form629 x)
    (h2 : 0 < form624 x)
    (h3 : 0 < form620 x)
    (h4 : 0 < form615 x)
    (h5 : 0 < form510 x)
    (h6 : 0 < form429 x)
    (h7 : form180 x < 0)
    (h8 : 0 < form133 x)
    (h9 : form80 x < 0)
    (h10 : form1196 x ≤ 0)
    (h11 : 0 ≤ form1330 x)
    (h12 : form1612 x ≤ 0)
    : False := by
  unfold form719 form629 form624 form620 form615 form510 form429 form180 form133 form80 form1196 form1330 form1612 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 3 * h2 + 3 * h3 + 3 * h4 + 3 * h5 + 3 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 3 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 308 would falsify these necessary sign disjuncts. -/
theorem conflict308 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form629 x)
    (h2 : 0 < form522 x)
    (h3 : form404 x < 0)
    (h4 : form180 x < 0)
    (h5 : 0 < form179 x)
    (h6 : 0 < form133 x)
    (h7 : form116 x < 0)
    (h8 : form80 x < 0)
    (h9 : 0 < form62 x)
    (h10 : form1044 x ≤ 0)
    (h11 : 0 ≤ form1124 x)
    (h12 : 0 ≤ form1330 x)
    : False := by
  unfold form719 form629 form522 form404 form180 form179 form133 form116 form80 form62 form1044 form1124 form1330 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 3 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 309 would falsify these necessary sign disjuncts. -/
theorem conflict309 (x : Fin 35 → ℝ)
    (h0 : 0 < form629 x)
    (h1 : 0 < form624 x)
    (h2 : 0 < form620 x)
    (h3 : 0 < form615 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form519 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form510 x)
    (h8 : form470 x < 0)
    (h9 : 0 < form465 x)
    (h10 : 0 < form429 x)
    (h11 : 0 < form62 x)
    (h12 : form1212 x ≤ 0)
    : False := by
  unfold form629 form624 form620 form615 form522 form519 form515 form510 form470 form465 form429 form62 form1212 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 310 would falsify these necessary sign disjuncts. -/
theorem conflict310 (x : Fin 35 → ℝ)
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
    (h10 : 0 < form133 x)
    (h11 : 0 < form62 x)
    (h12 : form1508 x ≤ 0)
    : False := by
  unfold form629 form624 form620 form615 form522 form510 form470 form429 form180 form179 form133 form62 form1508 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 311 would falsify these necessary sign disjuncts. -/
theorem conflict311 (x : Fin 35 → ℝ)
    (h0 : form1735 x < 0)
    (h1 : 0 < form1733 x)
    (h2 : 0 < form1732 x)
    (h3 : form1612 x < 0)
    (h4 : 0 < form717 x)
    (h5 : 0 < form714 x)
    (h6 : 0 < form620 x)
    (h7 : 0 < form615 x)
    (h8 : 0 < form510 x)
    (h9 : 0 < form465 x)
    (h10 : 0 < form133 x)
    (h11 : 0 ≤ form1028 x)
    (h12 : form1196 x ≤ 0)
    (h13 : 0 ≤ form1401 x)
    : False := by
  unfold form1735 form1733 form1732 form1612 form717 form714 form620 form615 form510 form465 form133 form1028 form1196 form1401 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 312 would falsify these necessary sign disjuncts. -/
theorem conflict312 (x : Fin 35 → ℝ)
    (h0 : form1735 x < 0)
    (h1 : 0 < form1733 x)
    (h2 : 0 < form1732 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form714 x)
    (h5 : 0 < form620 x)
    (h6 : 0 < form615 x)
    (h7 : 0 < form510 x)
    (h8 : 0 < form465 x)
    (h9 : 0 < form133 x)
    (h10 : 0 ≤ form1028 x)
    (h11 : form1196 x ≤ 0)
    (h12 : 0 ≤ form1401 x)
    (h13 : form1612 x ≤ 0)
    : False := by
  unfold form1735 form1733 form1732 form717 form714 form620 form615 form510 form465 form133 form1028 form1196 form1401 form1612 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 313 would falsify these necessary sign disjuncts. -/
theorem conflict313 (x : Fin 35 → ℝ)
    (h0 : form1734 x < 0)
    (h1 : 0 < form1732 x)
    (h2 : 0 < form629 x)
    (h3 : 0 < form620 x)
    (h4 : 0 < form615 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form510 x)
    (h7 : 0 < form429 x)
    (h8 : 0 < form246 x)
    (h9 : form180 x < 0)
    (h10 : form1196 x ≤ 0)
    (h11 : form1364 x ≤ 0)
    (h12 : 0 ≤ form1504 x)
    (h13 : 0 ≤ form1733 x)
    : False := by
  unfold form1734 form1732 form629 form620 form615 form515 form510 form429 form246 form180 form1196 form1364 form1504 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 3 * h0 + 1 * h1 + 4 * h2 + 3 * h3 + 3 * h4 + 1 * h5 + 3 * h6 + 3 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 2 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 314 would falsify these necessary sign disjuncts. -/
theorem conflict314 (x : Fin 35 → ℝ)
    (h0 : form1734 x < 0)
    (h1 : 0 < form1732 x)
    (h2 : 0 < form629 x)
    (h3 : 0 < form620 x)
    (h4 : 0 < form615 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form510 x)
    (h7 : 0 < form429 x)
    (h8 : 0 < form246 x)
    (h9 : form180 x < 0)
    (h10 : form1196 x ≤ 0)
    (h11 : 0 ≤ form1504 x)
    (h12 : form1612 x ≤ 0)
    (h13 : 0 ≤ form1733 x)
    : False := by
  unfold form1734 form1732 form629 form620 form615 form515 form510 form429 form246 form180 form1196 form1504 form1612 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 2 * h2 + 2 * h3 + 2 * h4 + 1 * h5 + 2 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 315 would falsify these necessary sign disjuncts. -/
theorem conflict315 (x : Fin 35 → ℝ)
    (h0 : 0 < form1733 x)
    (h1 : 0 < form1732 x)
    (h2 : 0 < form629 x)
    (h3 : 0 < form620 x)
    (h4 : 0 < form615 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form510 x)
    (h7 : 0 < form429 x)
    (h8 : 0 < form246 x)
    (h9 : form180 x < 0)
    (h10 : form1196 x ≤ 0)
    (h11 : form1364 x ≤ 0)
    (h12 : 0 ≤ form1504 x)
    (h13 : form1734 x ≤ 0)
    : False := by
  unfold form1733 form1732 form629 form620 form615 form515 form510 form429 form246 form180 form1196 form1364 form1504 form1734 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 4 * h2 + 3 * h3 + 3 * h4 + 1 * h5 + 3 * h6 + 3 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 3 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 316 would falsify these necessary sign disjuncts. -/
theorem conflict316 (x : Fin 35 → ℝ)
    (h0 : 0 < form1732 x)
    (h1 : 0 < form624 x)
    (h2 : 0 < form620 x)
    (h3 : 0 < form615 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form510 x)
    (h6 : form470 x < 0)
    (h7 : 0 < form465 x)
    (h8 : 0 < form429 x)
    (h9 : form180 x < 0)
    (h10 : form1196 x ≤ 0)
    (h11 : form1551 x ≤ 0)
    (h12 : 0 ≤ form1727 x)
    (h13 : form1733 x ≤ 0)
    : False := by
  unfold form1732 form624 form620 form615 form522 form510 form470 form465 form429 form180 form1196 form1551 form1727 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 317 would falsify these necessary sign disjuncts. -/
theorem conflict317 (x : Fin 35 → ℝ)
    (h0 : form1397 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form624 x)
    (h3 : 0 < form620 x)
    (h4 : 0 < form615 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form519 x)
    (h7 : 0 < form429 x)
    (h8 : 0 < form246 x)
    (h9 : form180 x < 0)
    (h10 : form116 x < 0)
    (h11 : form80 x < 0)
    (h12 : form78 x < 0)
    (h13 : 0 < form62 x)
    : False := by
  unfold form1397 form719 form624 form620 form615 form522 form519 form429 form246 form180 form116 form80 form78 form62 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 318 would falsify these necessary sign disjuncts. -/
theorem conflict318 (x : Fin 35 → ℝ)
    (h0 : form1301 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form629 x)
    (h3 : 0 < form624 x)
    (h4 : 0 < form620 x)
    (h5 : 0 < form615 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form519 x)
    (h8 : 0 < form429 x)
    (h9 : 0 < form246 x)
    (h10 : form116 x < 0)
    (h11 : form80 x < 0)
    (h12 : form78 x < 0)
    (h13 : 0 < form62 x)
    : False := by
  unfold form1301 form719 form629 form624 form620 form615 form522 form519 form429 form246 form116 form80 form78 form62 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 319 would falsify these necessary sign disjuncts. -/
theorem conflict319 (x : Fin 35 → ℝ)
    (h0 : form1285 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form629 x)
    (h3 : 0 < form624 x)
    (h4 : 0 < form620 x)
    (h5 : 0 < form615 x)
    (h6 : form470 x < 0)
    (h7 : 0 < form429 x)
    (h8 : 0 < form246 x)
    (h9 : form180 x < 0)
    (h10 : 0 < form179 x)
    (h11 : 0 < form175 x)
    (h12 : form80 x < 0)
    (h13 : 0 < form62 x)
    : False := by
  unfold form1285 form719 form629 form624 form620 form615 form470 form429 form246 form180 form179 form175 form80 form62 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 320 would falsify these necessary sign disjuncts. -/
theorem conflict320 (x : Fin 35 → ℝ)
    (h0 : form1112 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form629 x)
    (h3 : 0 < form624 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form519 x)
    (h6 : form470 x < 0)
    (h7 : 0 < form465 x)
    (h8 : 0 < form429 x)
    (h9 : form180 x < 0)
    (h10 : form116 x < 0)
    (h11 : form80 x < 0)
    (h12 : form78 x < 0)
    (h13 : 0 < form62 x)
    : False := by
  unfold form1112 form719 form629 form624 form522 form519 form470 form465 form429 form180 form116 form80 form78 form62 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 321 would falsify these necessary sign disjuncts. -/
theorem conflict321 (x : Fin 35 → ℝ)
    (h0 : form1097 x < 0)
    (h1 : 0 < form1029 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form510 x)
    (h5 : form404 x < 0)
    (h6 : 0 < form246 x)
    (h7 : form116 x < 0)
    (h8 : 0 < form62 x)
    (h9 : 0 ≤ form978 x)
    (h10 : form1028 x ≤ 0)
    (h11 : 0 ≤ form1065 x)
    (h12 : form1340 x ≤ 0)
    (h13 : 0 ≤ form1551 x)
    : False := by
  unfold form1097 form1029 form729 form719 form510 form404 form246 form116 form62 form978 form1028 form1065 form1340 form1551 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 4 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 2 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 322 would falsify these necessary sign disjuncts. -/
theorem conflict322 (x : Fin 35 → ℝ)
    (h0 : form1065 x < 0)
    (h1 : 0 < form1029 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form624 x)
    (h4 : 0 < form620 x)
    (h5 : 0 < form615 x)
    (h6 : 0 < form510 x)
    (h7 : form180 x < 0)
    (h8 : form116 x < 0)
    (h9 : form1028 x ≤ 0)
    (h10 : 0 ≤ form1066 x)
    (h11 : form1196 x ≤ 0)
    (h12 : form1340 x ≤ 0)
    (h13 : 0 ≤ form1676 x)
    : False := by
  unfold form1065 form1029 form719 form624 form620 form615 form510 form180 form116 form1028 form1066 form1196 form1340 form1676 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 323 would falsify these necessary sign disjuncts. -/
theorem conflict323 (x : Fin 35 → ℝ)
    (h0 : 0 < form1029 x)
    (h1 : form867 x < 0)
    (h2 : 0 < form624 x)
    (h3 : 0 < form620 x)
    (h4 : 0 < form615 x)
    (h5 : 0 < form510 x)
    (h6 : form116 x < 0)
    (h7 : 0 < form62 x)
    (h8 : form1028 x ≤ 0)
    (h9 : 0 ≤ form1116 x)
    (h10 : form1164 x ≤ 0)
    (h11 : 0 ≤ form1196 x)
    (h12 : form1340 x ≤ 0)
    (h13 : 0 ≤ form1604 x)
    : False := by
  unfold form1029 form867 form624 form620 form615 form510 form116 form62 form1028 form1116 form1164 form1196 form1340 form1604 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 2 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 2 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 324 would falsify these necessary sign disjuncts. -/
theorem conflict324 (x : Fin 35 → ℝ)
    (h0 : 0 < form1029 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form510 x)
    (h7 : form180 x < 0)
    (h8 : form116 x < 0)
    (h9 : 0 ≤ form902 x)
    (h10 : form1028 x ≤ 0)
    (h11 : 0 ≤ form1066 x)
    (h12 : form1196 x ≤ 0)
    (h13 : form1340 x ≤ 0)
    : False := by
  unfold form1029 form731 form729 form719 form717 form522 form510 form180 form116 form902 form1028 form1066 form1196 form1340 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 325 would falsify these necessary sign disjuncts. -/
theorem conflict325 (x : Fin 35 → ℝ)
    (h0 : 0 < form1029 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form510 x)
    (h5 : form180 x < 0)
    (h6 : form116 x < 0)
    (h7 : 0 ≤ form902 x)
    (h8 : 0 ≤ form978 x)
    (h9 : form1028 x ≤ 0)
    (h10 : 0 ≤ form1058 x)
    (h11 : 0 ≤ form1084 x)
    (h12 : form1108 x ≤ 0)
    (h13 : form1340 x ≤ 0)
    : False := by
  unfold form1029 form731 form729 form522 form510 form180 form116 form902 form978 form1028 form1058 form1084 form1108 form1340 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 3 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 326 would falsify these necessary sign disjuncts. -/
theorem conflict326 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : 0 < form629 x)
    (h2 : 0 < form624 x)
    (h3 : 0 < form620 x)
    (h4 : 0 < form615 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form510 x)
    (h7 : form470 x < 0)
    (h8 : 0 < form465 x)
    (h9 : 0 < form429 x)
    (h10 : 0 < form133 x)
    (h11 : 0 < form62 x)
    (h12 : form1444 x ≤ 0)
    (h13 : 0 ≤ form1578 x)
    : False := by
  unfold form1013 form629 form624 form620 form615 form522 form510 form470 form465 form429 form133 form62 form1444 form1578 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 3 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 327 would falsify these necessary sign disjuncts. -/
theorem conflict327 (x : Fin 35 → ℝ)
    (h0 : form995 x < 0)
    (h1 : form879 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form629 x)
    (h5 : form180 x < 0)
    (h6 : 0 < form133 x)
    (h7 : form116 x < 0)
    (h8 : 0 < form62 x)
    (h9 : 0 ≤ form978 x)
    (h10 : form1044 x ≤ 0)
    (h11 : 0 ≤ form1066 x)
    (h12 : 0 ≤ form1480 x)
    (h13 : form1734 x ≤ 0)
    : False := by
  unfold form995 form879 form731 form729 form629 form180 form133 form116 form62 form978 form1044 form1066 form1480 form1734 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 328 would falsify these necessary sign disjuncts. -/
theorem conflict328 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form629 x)
    (h5 : 0 < form522 x)
    (h6 : form470 x < 0)
    (h7 : 0 < form465 x)
    (h8 : 0 < form429 x)
    (h9 : form180 x < 0)
    (h10 : form80 x < 0)
    (h11 : form78 x < 0)
    (h12 : 0 < form62 x)
    (h13 : form1169 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form629 form522 form470 form465 form429 form180 form80 form78 form62 form1169 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 329 would falsify these necessary sign disjuncts. -/
theorem conflict329 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form519 x)
    (h6 : 0 < form510 x)
    (h7 : form404 x < 0)
    (h8 : form116 x < 0)
    (h9 : 0 ≤ form902 x)
    (h10 : 0 ≤ form1065 x)
    (h11 : form1196 x ≤ 0)
    (h12 : form1340 x ≤ 0)
    (h13 : 0 ≤ form1551 x)
    : False := by
  unfold form731 form729 form719 form717 form522 form519 form510 form404 form116 form902 form1065 form1196 form1340 form1551 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 330 would falsify these necessary sign disjuncts. -/
theorem conflict330 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form519 x)
    (h6 : form470 x < 0)
    (h7 : 0 < form465 x)
    (h8 : form180 x < 0)
    (h9 : form116 x < 0)
    (h10 : 0 < form62 x)
    (h11 : form1340 x ≤ 0)
    (h12 : form1425 x ≤ 0)
    (h13 : 0 ≤ form1551 x)
    : False := by
  unfold form731 form729 form719 form717 form522 form519 form470 form465 form180 form116 form62 form1340 form1425 form1551 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 331 would falsify these necessary sign disjuncts. -/
theorem conflict331 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form519 x)
    (h6 : form470 x < 0)
    (h7 : form404 x < 0)
    (h8 : form180 x < 0)
    (h9 : form116 x < 0)
    (h10 : 0 < form62 x)
    (h11 : form1340 x ≤ 0)
    (h12 : 0 ≤ form1551 x)
    (h13 : 0 ≤ form1665 x)
    : False := by
  unfold form731 form729 form719 form717 form522 form519 form470 form404 form180 form116 form62 form1340 form1551 form1665 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 332 would falsify these necessary sign disjuncts. -/
theorem conflict332 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form519 x)
    (h5 : form404 x < 0)
    (h6 : 0 < form246 x)
    (h7 : 0 < form133 x)
    (h8 : form116 x < 0)
    (h9 : 0 < form62 x)
    (h10 : 0 ≤ form1065 x)
    (h11 : form1244 x ≤ 0)
    (h12 : form1340 x ≤ 0)
    (h13 : 0 ≤ form1551 x)
    : False := by
  unfold form731 form729 form719 form717 form519 form404 form246 form133 form116 form62 form1065 form1244 form1340 form1551 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 4 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 2 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 333 would falsify these necessary sign disjuncts. -/
theorem conflict333 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form629 x)
    (h2 : 0 < form624 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form519 x)
    (h5 : form470 x < 0)
    (h6 : 0 < form465 x)
    (h7 : 0 < form429 x)
    (h8 : form180 x < 0)
    (h9 : form116 x < 0)
    (h10 : form80 x < 0)
    (h11 : form78 x < 0)
    (h12 : 0 < form62 x)
    (h13 : form1112 x ≤ 0)
    : False := by
  unfold form719 form629 form624 form522 form519 form470 form465 form429 form180 form116 form80 form78 form62 form1112 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 334 would falsify these necessary sign disjuncts. -/
theorem conflict334 (x : Fin 35 → ℝ)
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
    (h10 : 0 < form133 x)
    (h11 : 0 < form62 x)
    (h12 : 0 ≤ form1330 x)
    (h13 : form1444 x ≤ 0)
    : False := by
  unfold form629 form624 form620 form615 form522 form510 form470 form429 form180 form179 form133 form62 form1330 form1444 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 335 would falsify these necessary sign disjuncts. -/
theorem conflict335 (x : Fin 35 → ℝ)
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
    (h10 : 0 < form133 x)
    (h11 : form1196 x ≤ 0)
    (h12 : 0 ≤ form1330 x)
    (h13 : form1444 x ≤ 0)
    : False := by
  unfold form629 form624 form620 form615 form522 form510 form470 form429 form180 form179 form133 form1196 form1330 form1444 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 2 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 3 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 336 would falsify these necessary sign disjuncts. -/
theorem conflict336 (x : Fin 35 → ℝ)
    (h0 : form1550 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form629 x)
    (h6 : 0 < form522 x)
    (h7 : form470 x < 0)
    (h8 : 0 < form465 x)
    (h9 : 0 < form429 x)
    (h10 : form180 x < 0)
    (h11 : 0 < form133 x)
    (h12 : form80 x < 0)
    (h13 : form78 x < 0)
    (h14 : 0 < form62 x)
    : False := by
  unfold form1550 form731 form729 form719 form717 form629 form522 form470 form465 form429 form180 form133 form80 form78 form62 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 337 would falsify these necessary sign disjuncts. -/
theorem conflict337 (x : Fin 35 → ℝ)
    (h0 : form1406 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form519 x)
    (h6 : form470 x < 0)
    (h7 : 0 < form465 x)
    (h8 : 0 < form429 x)
    (h9 : form180 x < 0)
    (h10 : 0 < form179 x)
    (h11 : 0 < form175 x)
    (h12 : 0 < form133 x)
    (h13 : form78 x < 0)
    (h14 : 0 < form62 x)
    : False := by
  unfold form1406 form731 form729 form717 form522 form519 form470 form465 form429 form180 form179 form175 form133 form78 form62 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 338 would falsify these necessary sign disjuncts. -/
theorem conflict338 (x : Fin 35 → ℝ)
    (h0 : form1293 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form629 x)
    (h3 : 0 < form624 x)
    (h4 : 0 < form620 x)
    (h5 : 0 < form615 x)
    (h6 : 0 < form519 x)
    (h7 : form470 x < 0)
    (h8 : 0 < form429 x)
    (h9 : 0 < form246 x)
    (h10 : form180 x < 0)
    (h11 : 0 < form179 x)
    (h12 : form116 x < 0)
    (h13 : form80 x < 0)
    (h14 : 0 < form62 x)
    : False := by
  unfold form1293 form719 form629 form624 form620 form615 form519 form470 form429 form246 form180 form179 form116 form80 form62 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 339 would falsify these necessary sign disjuncts. -/
theorem conflict339 (x : Fin 35 → ℝ)
    (h0 : 0 < form1133 x)
    (h1 : 0 < form1029 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form510 x)
    (h5 : 0 < form429 x)
    (h6 : form180 x < 0)
    (h7 : 0 ≤ form911 x)
    (h8 : 0 ≤ form978 x)
    (h9 : form1028 x ≤ 0)
    (h10 : 0 ≤ form1058 x)
    (h11 : 0 ≤ form1084 x)
    (h12 : form1108 x ≤ 0)
    (h13 : form1132 x ≤ 0)
    (h14 : form1604 x ≤ 0)
    : False := by
  unfold form1133 form1029 form731 form729 form510 form429 form180 form911 form978 form1028 form1058 form1084 form1108 form1132 form1604 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 3 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 340 would falsify these necessary sign disjuncts. -/
theorem conflict340 (x : Fin 35 → ℝ)
    (h0 : form1116 x < 0)
    (h1 : 0 < form1029 x)
    (h2 : form1024 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form629 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form510 x)
    (h8 : 0 < form465 x)
    (h9 : 0 < form133 x)
    (h10 : 0 ≤ form978 x)
    (h11 : form1028 x ≤ 0)
    (h12 : 0 ≤ form1128 x)
    (h13 : form1196 x ≤ 0)
    (h14 : form1604 x ≤ 0)
    : False := by
  unfold form1116 form1029 form1024 form731 form729 form629 form522 form510 form465 form133 form978 form1028 form1128 form1196 form1604 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 341 would falsify these necessary sign disjuncts. -/
theorem conflict341 (x : Fin 35 → ℝ)
    (h0 : form1116 x < 0)
    (h1 : 0 < form1029 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form510 x)
    (h8 : 0 < form465 x)
    (h9 : form180 x < 0)
    (h10 : 0 < form133 x)
    (h11 : 0 ≤ form1066 x)
    (h12 : 0 ≤ form1156 x)
    (h13 : form1196 x ≤ 0)
    (h14 : form1604 x ≤ 0)
    : False := by
  unfold form1116 form1029 form731 form729 form719 form717 form522 form510 form465 form180 form133 form1066 form1156 form1196 form1604 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 2 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 342 would falsify these necessary sign disjuncts. -/
theorem conflict342 (x : Fin 35 → ℝ)
    (h0 : 0 < form1066 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form519 x)
    (h6 : form404 x < 0)
    (h7 : 0 < form246 x)
    (h8 : 0 < form133 x)
    (h9 : form116 x < 0)
    (h10 : 0 < form62 x)
    (h11 : 0 ≤ form1065 x)
    (h12 : form1236 x ≤ 0)
    (h13 : form1340 x ≤ 0)
    (h14 : 0 ≤ form1551 x)
    : False := by
  unfold form1066 form731 form729 form719 form717 form519 form404 form246 form133 form116 form62 form1065 form1236 form1340 form1551 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 3 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 343 would falsify these necessary sign disjuncts. -/
theorem conflict343 (x : Fin 35 → ℝ)
    (h0 : 0 < form1044 x)
    (h1 : 0 < form1029 x)
    (h2 : form883 x < 0)
    (h3 : 0 < form620 x)
    (h4 : 0 < form615 x)
    (h5 : 0 < form510 x)
    (h6 : form470 x < 0)
    (h7 : 0 < form429 x)
    (h8 : form180 x < 0)
    (h9 : form116 x < 0)
    (h10 : form1028 x ≤ 0)
    (h11 : form1108 x ≤ 0)
    (h12 : form1340 x ≤ 0)
    (h13 : 0 ≤ form1551 x)
    (h14 : 0 ≤ form1660 x)
    : False := by
  unfold form1044 form1029 form883 form620 form615 form510 form470 form429 form180 form116 form1028 form1108 form1340 form1551 form1660 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 344 would falsify these necessary sign disjuncts. -/
theorem conflict344 (x : Fin 35 → ℝ)
    (h0 : 0 < form1029 x)
    (h1 : form1024 x < 0)
    (h2 : 0 < form978 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form629 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form510 x)
    (h8 : 0 < form465 x)
    (h9 : 0 < form133 x)
    (h10 : form1028 x ≤ 0)
    (h11 : form1116 x ≤ 0)
    (h12 : 0 ≤ form1128 x)
    (h13 : form1196 x ≤ 0)
    (h14 : form1604 x ≤ 0)
    : False := by
  unfold form1029 form1024 form978 form731 form729 form629 form522 form510 form465 form133 form1028 form1116 form1128 form1196 form1604 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 345 would falsify these necessary sign disjuncts. -/
theorem conflict345 (x : Fin 35 → ℝ)
    (h0 : 0 < form1029 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form510 x)
    (h5 : form404 x < 0)
    (h6 : 0 < form246 x)
    (h7 : form116 x < 0)
    (h8 : 0 < form62 x)
    (h9 : 0 ≤ form978 x)
    (h10 : form1028 x ≤ 0)
    (h11 : 0 ≤ form1065 x)
    (h12 : form1129 x ≤ 0)
    (h13 : form1340 x ≤ 0)
    (h14 : 0 ≤ form1551 x)
    : False := by
  unfold form1029 form731 form729 form719 form510 form404 form246 form116 form62 form978 form1028 form1065 form1129 form1340 form1551 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 1 * h6 + 5 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 2 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 346 would falsify these necessary sign disjuncts. -/
theorem conflict346 (x : Fin 35 → ℝ)
    (h0 : 0 < form1029 x)
    (h1 : 0 < form624 x)
    (h2 : 0 < form620 x)
    (h3 : 0 < form615 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form510 x)
    (h6 : form470 x < 0)
    (h7 : 0 < form465 x)
    (h8 : form180 x < 0)
    (h9 : form80 x < 0)
    (h10 : form1028 x ≤ 0)
    (h11 : form1196 x ≤ 0)
    (h12 : form1340 x ≤ 0)
    (h13 : form1378 x ≤ 0)
    (h14 : 0 ≤ form1676 x)
    : False := by
  unfold form1029 form624 form620 form615 form522 form510 form470 form465 form180 form80 form1028 form1196 form1340 form1378 form1676 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 347 would falsify these necessary sign disjuncts. -/
theorem conflict347 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : 0 < form629 x)
    (h2 : 0 < form624 x)
    (h3 : 0 < form620 x)
    (h4 : 0 < form615 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form510 x)
    (h7 : form470 x < 0)
    (h8 : 0 < form465 x)
    (h9 : 0 < form429 x)
    (h10 : 0 < form133 x)
    (h11 : 0 < form62 x)
    (h12 : form1028 x ≤ 0)
    (h13 : form1428 x ≤ 0)
    (h14 : 0 ≤ form1578 x)
    : False := by
  unfold form1013 form629 form624 form620 form615 form522 form510 form470 form465 form429 form133 form62 form1028 form1428 form1578 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 3 * h2 + 2 * h3 + 2 * h4 + 1 * h5 + 2 * h6 + 3 * h7 + 1 * h8 + 5 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 348 would falsify these necessary sign disjuncts. -/
theorem conflict348 (x : Fin 35 → ℝ)
    (h0 : form820 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form684 x)
    (h3 : 0 < form629 x)
    (h4 : 0 < form624 x)
    (h5 : form470 x < 0)
    (h6 : 0 < form429 x)
    (h7 : 0 < form246 x)
    (h8 : 0 < form179 x)
    (h9 : form116 x < 0)
    (h10 : form793 x ≤ 0)
    (h11 : form1028 x ≤ 0)
    (h12 : 0 ≤ form1092 x)
    (h13 : 0 ≤ form1156 x)
    (h14 : 0 ≤ form1551 x)
    : False := by
  unfold form820 form719 form684 form629 form624 form470 form429 form246 form179 form116 form793 form1028 form1092 form1156 form1551 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 2 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 349 would falsify these necessary sign disjuncts. -/
theorem conflict349 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form629 x)
    (h5 : 0 < form522 x)
    (h6 : form470 x < 0)
    (h7 : 0 < form465 x)
    (h8 : 0 < form429 x)
    (h9 : form180 x < 0)
    (h10 : 0 < form133 x)
    (h11 : form80 x < 0)
    (h12 : form78 x < 0)
    (h13 : 0 < form62 x)
    (h14 : form1550 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form629 form522 form470 form465 form429 form180 form133 form80 form78 form62 form1550 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 350 would falsify these necessary sign disjuncts. -/
theorem conflict350 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form624 x)
    (h5 : 0 < form620 x)
    (h6 : 0 < form615 x)
    (h7 : 0 < form510 x)
    (h8 : 0 < form429 x)
    (h9 : 0 < form133 x)
    (h10 : form116 x < 0)
    (h11 : form78 x < 0)
    (h12 : form1196 x ≤ 0)
    (h13 : 0 ≤ form1551 x)
    (h14 : form1612 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form624 form620 form615 form510 form429 form133 form116 form78 form1196 form1551 form1612 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 351 would falsify these necessary sign disjuncts. -/
theorem conflict351 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form624 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form519 x)
    (h7 : form470 x < 0)
    (h8 : 0 < form465 x)
    (h9 : 0 < form429 x)
    (h10 : 0 < form133 x)
    (h11 : form116 x < 0)
    (h12 : form78 x < 0)
    (h13 : 0 < form62 x)
    (h14 : form1494 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form624 form522 form519 form470 form465 form429 form133 form116 form78 form62 form1494 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 352 would falsify these necessary sign disjuncts. -/
theorem conflict352 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form519 x)
    (h6 : form470 x < 0)
    (h7 : 0 < form465 x)
    (h8 : form180 x < 0)
    (h9 : 0 < form133 x)
    (h10 : form116 x < 0)
    (h11 : 0 < form62 x)
    (h12 : form1340 x ≤ 0)
    (h13 : 0 ≤ form1551 x)
    (h14 : form1612 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form522 form519 form470 form465 form180 form133 form116 form62 form1340 form1551 form1612 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 353 would falsify these necessary sign disjuncts. -/
theorem conflict353 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form717 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form519 x)
    (h5 : form470 x < 0)
    (h6 : 0 < form465 x)
    (h7 : 0 < form429 x)
    (h8 : form180 x < 0)
    (h9 : 0 < form179 x)
    (h10 : 0 < form175 x)
    (h11 : 0 < form133 x)
    (h12 : form78 x < 0)
    (h13 : 0 < form62 x)
    (h14 : form1406 x ≤ 0)
    : False := by
  unfold form731 form729 form717 form522 form519 form470 form465 form429 form180 form179 form175 form133 form78 form62 form1406 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 354 would falsify these necessary sign disjuncts. -/
theorem conflict354 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form629 x)
    (h2 : 0 < form624 x)
    (h3 : 0 < form620 x)
    (h4 : 0 < form615 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form510 x)
    (h7 : 0 < form429 x)
    (h8 : form180 x < 0)
    (h9 : 0 < form179 x)
    (h10 : 0 < form133 x)
    (h11 : form80 x < 0)
    (h12 : form1196 x ≤ 0)
    (h13 : 0 ≤ form1330 x)
    (h14 : form1596 x ≤ 0)
    : False := by
  unfold form719 form629 form624 form620 form615 form522 form510 form429 form180 form179 form133 form80 form1196 form1330 form1596 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 3 * h2 + 3 * h3 + 3 * h4 + 1 * h5 + 3 * h6 + 3 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 3 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 355 would falsify these necessary sign disjuncts. -/
theorem conflict355 (x : Fin 35 → ℝ)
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
    (h10 : 0 < form133 x)
    (h11 : form1028 x ≤ 0)
    (h12 : form1196 x ≤ 0)
    (h13 : 0 ≤ form1330 x)
    (h14 : form1428 x ≤ 0)
    : False := by
  unfold form629 form624 form620 form615 form522 form510 form470 form429 form180 form179 form133 form1028 form1196 form1330 form1428 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 4 * h1 + 3 * h2 + 3 * h3 + 1 * h4 + 3 * h5 + 2 * h6 + 5 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 356 would falsify these necessary sign disjuncts. -/
theorem conflict356 (x : Fin 35 → ℝ)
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
    (h11 : 0 < form179 x)
    (h12 : form1044 x ≤ 0)
    (h13 : 0 ≤ form1100 x)
    (h14 : form1196 x ≤ 0)
    : False := by
  unfold form624 form620 form615 form522 form519 form515 form510 form470 form465 form429 form180 form179 form1044 form1100 form1196 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 3 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 2 * h14
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 357 would falsify these necessary sign disjuncts. -/
theorem conflict357 (x : Fin 35 → ℝ)
    (h0 : form1734 x < 0)
    (h1 : form1401 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form629 x)
    (h5 : 0 < form620 x)
    (h6 : 0 < form615 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form510 x)
    (h9 : 0 < form429 x)
    (h10 : form180 x < 0)
    (h11 : 0 ≤ form976 x)
    (h12 : form1196 x ≤ 0)
    (h13 : 0 ≤ form1504 x)
    (h14 : form1604 x ≤ 0)
    (h15 : 0 ≤ form1733 x)
    : False := by
  unfold form1734 form1401 form731 form729 form629 form620 form615 form522 form510 form429 form180 form976 form1196 form1504 form1604 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 358 would falsify these necessary sign disjuncts. -/
theorem conflict358 (x : Fin 35 → ℝ)
    (h0 : form1734 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form629 x)
    (h4 : 0 < form620 x)
    (h5 : 0 < form615 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form510 x)
    (h8 : form470 x < 0)
    (h9 : 0 < form429 x)
    (h10 : form180 x < 0)
    (h11 : 0 ≤ form981 x)
    (h12 : form1196 x ≤ 0)
    (h13 : form1340 x ≤ 0)
    (h14 : 0 ≤ form1551 x)
    (h15 : form1578 x ≤ 0)
    : False := by
  unfold form1734 form731 form729 form629 form620 form615 form522 form510 form470 form429 form180 form981 form1196 form1340 form1551 form1578 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 359 would falsify these necessary sign disjuncts. -/
theorem conflict359 (x : Fin 35 → ℝ)
    (h0 : 0 < form1733 x)
    (h1 : form1356 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form629 x)
    (h5 : 0 < form620 x)
    (h6 : 0 < form615 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form510 x)
    (h9 : 0 < form429 x)
    (h10 : form180 x < 0)
    (h11 : 0 ≤ form976 x)
    (h12 : form1196 x ≤ 0)
    (h13 : form1401 x ≤ 0)
    (h14 : 0 ≤ form1504 x)
    (h15 : form1734 x ≤ 0)
    : False := by
  unfold form1733 form1356 form731 form729 form629 form620 form615 form522 form510 form429 form180 form976 form1196 form1401 form1504 form1734 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 360 would falsify these necessary sign disjuncts. -/
theorem conflict360 (x : Fin 35 → ℝ)
    (h0 : form1733 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form624 x)
    (h3 : 0 < form620 x)
    (h4 : 0 < form615 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form510 x)
    (h7 : form470 x < 0)
    (h8 : 0 < form465 x)
    (h9 : 0 < form429 x)
    (h10 : form180 x < 0)
    (h11 : form1196 x ≤ 0)
    (h12 : form1372 x ≤ 0)
    (h13 : form1480 x ≤ 0)
    (h14 : 0 ≤ form1727 x)
    (h15 : 0 ≤ form1732 x)
    : False := by
  unfold form1733 form719 form624 form620 form615 form522 form510 form470 form465 form429 form180 form1196 form1372 form1480 form1727 form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 3 * h2 + 2 * h3 + 2 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 3 * h9 + 2 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 361 would falsify these necessary sign disjuncts. -/
theorem conflict361 (x : Fin 35 → ℝ)
    (h0 : 0 < form1612 x)
    (h1 : 0 < form1029 x)
    (h2 : form883 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form510 x)
    (h7 : 0 < form465 x)
    (h8 : 0 < form429 x)
    (h9 : form180 x < 0)
    (h10 : 0 < form133 x)
    (h11 : 0 ≤ form976 x)
    (h12 : 0 ≤ form1065 x)
    (h13 : form1108 x ≤ 0)
    (h14 : 0 ≤ form1128 x)
    (h15 : form1604 x ≤ 0)
    : False := by
  unfold form1612 form1029 form883 form731 form729 form522 form510 form465 form429 form180 form133 form976 form1065 form1108 form1128 form1604 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 2 * h13 + 1 * h14 + 2 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 362 would falsify these necessary sign disjuncts. -/
theorem conflict362 (x : Fin 35 → ℝ)
    (h0 : form1240 x < 0)
    (h1 : 0 < form1029 x)
    (h2 : 0 < form624 x)
    (h3 : 0 < form620 x)
    (h4 : 0 < form615 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form510 x)
    (h7 : form470 x < 0)
    (h8 : 0 < form465 x)
    (h9 : form180 x < 0)
    (h10 : form116 x < 0)
    (h11 : form1028 x ≤ 0)
    (h12 : 0 ≤ form1084 x)
    (h13 : form1108 x ≤ 0)
    (h14 : form1340 x ≤ 0)
    (h15 : 0 ≤ form1676 x)
    : False := by
  unfold form1240 form1029 form624 form620 form615 form522 form510 form470 form465 form180 form116 form1028 form1084 form1108 form1340 form1676 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 363 would falsify these necessary sign disjuncts. -/
theorem conflict363 (x : Fin 35 → ℝ)
    (h0 : 0 < form1157 x)
    (h1 : 0 < form1029 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form520 x)
    (h6 : 0 < form510 x)
    (h7 : 0 < form465 x)
    (h8 : 0 < form133 x)
    (h9 : form116 x < 0)
    (h10 : form80 x < 0)
    (h11 : 0 ≤ form978 x)
    (h12 : 0 ≤ form1065 x)
    (h13 : 0 ≤ form1084 x)
    (h14 : form1108 x ≤ 0)
    (h15 : form1604 x ≤ 0)
    : False := by
  unfold form1157 form1029 form731 form729 form719 form520 form510 form465 form133 form116 form80 form978 form1065 form1084 form1108 form1604 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 2 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 364 would falsify these necessary sign disjuncts. -/
theorem conflict364 (x : Fin 35 → ℝ)
    (h0 : 0 < form1133 x)
    (h1 : 0 < form1029 x)
    (h2 : form1024 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form510 x)
    (h6 : 0 < form465 x)
    (h7 : form180 x < 0)
    (h8 : 0 < form133 x)
    (h9 : 0 ≤ form978 x)
    (h10 : form1028 x ≤ 0)
    (h11 : 0 ≤ form1058 x)
    (h12 : 0 ≤ form1084 x)
    (h13 : form1108 x ≤ 0)
    (h14 : form1132 x ≤ 0)
    (h15 : form1604 x ≤ 0)
    : False := by
  unfold form1133 form1029 form1024 form731 form729 form510 form465 form180 form133 form978 form1028 form1058 form1084 form1108 form1132 form1604 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 4 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 2 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 365 would falsify these necessary sign disjuncts. -/
theorem conflict365 (x : Fin 35 → ℝ)
    (h0 : form1077 x < 0)
    (h1 : 0 < form1029 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form510 x)
    (h6 : 0 < form504 x)
    (h7 : form180 x < 0)
    (h8 : form116 x < 0)
    (h9 : 0 ≤ form902 x)
    (h10 : 0 ≤ form978 x)
    (h11 : form1028 x ≤ 0)
    (h12 : 0 ≤ form1066 x)
    (h13 : 0 ≤ form1076 x)
    (h14 : form1196 x ≤ 0)
    (h15 : form1340 x ≤ 0)
    : False := by
  unfold form1077 form1029 form731 form729 form719 form510 form504 form180 form116 form902 form978 form1028 form1066 form1076 form1196 form1340 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 3 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 366 would falsify these necessary sign disjuncts. -/
theorem conflict366 (x : Fin 35 → ℝ)
    (h0 : 0 < form1066 x)
    (h1 : form1037 x < 0)
    (h2 : form1024 x < 0)
    (h3 : form867 x < 0)
    (h4 : 0 < form719 x)
    (h5 : 0 < form629 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form510 x)
    (h8 : 0 < form504 x)
    (h9 : form116 x < 0)
    (h10 : 0 < form6 x)
    (h11 : 0 ≤ form1108 x)
    (h12 : form1128 x ≤ 0)
    (h13 : form1196 x ≤ 0)
    (h14 : form1340 x ≤ 0)
    (h15 : 0 ≤ form1604 x)
    : False := by
  unfold form1066 form1037 form1024 form867 form719 form629 form522 form510 form504 form116 form6 form1108 form1128 form1196 form1340 form1604 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 367 would falsify these necessary sign disjuncts. -/
theorem conflict367 (x : Fin 35 → ℝ)
    (h0 : 0 < form1044 x)
    (h1 : 0 < form1029 x)
    (h2 : form883 x < 0)
    (h3 : 0 < form620 x)
    (h4 : 0 < form615 x)
    (h5 : 0 < form510 x)
    (h6 : form470 x < 0)
    (h7 : form180 x < 0)
    (h8 : form116 x < 0)
    (h9 : 0 < form62 x)
    (h10 : form1028 x ≤ 0)
    (h11 : form1076 x ≤ 0)
    (h12 : form1340 x ≤ 0)
    (h13 : 0 ≤ form1551 x)
    (h14 : 0 ≤ form1604 x)
    (h15 : 0 ≤ form1660 x)
    : False := by
  unfold form1044 form1029 form883 form620 form615 form510 form470 form180 form116 form62 form1028 form1076 form1340 form1551 form1604 form1660 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 3 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 3 * h12 + 1 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 368 would falsify these necessary sign disjuncts. -/
theorem conflict368 (x : Fin 35 → ℝ)
    (h0 : 0 < form1030 x)
    (h1 : form1024 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form620 x)
    (h6 : 0 < form615 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form519 x)
    (h9 : 0 < form510 x)
    (h10 : 0 < form465 x)
    (h11 : 0 < form133 x)
    (h12 : form1108 x ≤ 0)
    (h13 : 0 ≤ form1128 x)
    (h14 : form1196 x ≤ 0)
    (h15 : form1340 x ≤ 0)
    : False := by
  unfold form1030 form1024 form731 form729 form717 form620 form615 form522 form519 form510 form465 form133 form1108 form1128 form1196 form1340 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 369 would falsify these necessary sign disjuncts. -/
theorem conflict369 (x : Fin 35 → ℝ)
    (h0 : 0 < form1030 x)
    (h1 : 0 < form945 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form629 x)
    (h6 : 0 < form620 x)
    (h7 : 0 < form465 x)
    (h8 : 0 < form133 x)
    (h9 : form116 x < 0)
    (h10 : form793 x ≤ 0)
    (h11 : 0 ≤ form978 x)
    (h12 : form1044 x ≤ 0)
    (h13 : 0 ≤ form1066 x)
    (h14 : 0 ≤ form1340 x)
    (h15 : form1604 x ≤ 0)
    : False := by
  unfold form1030 form945 form731 form729 form719 form629 form620 form465 form133 form116 form793 form978 form1044 form1066 form1340 form1604 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 3 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 4 * h10 + 1 * h11 + 1 * h12 + 3 * h13 + 1 * h14 + 2 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 370 would falsify these necessary sign disjuncts. -/
theorem conflict370 (x : Fin 35 → ℝ)
    (h0 : 0 < form1029 x)
    (h1 : 0 < form1013 x)
    (h2 : form883 x < 0)
    (h3 : 0 < form522 x)
    (h4 : 0 < form510 x)
    (h5 : form470 x < 0)
    (h6 : 0 < form465 x)
    (h7 : 0 < form429 x)
    (h8 : form180 x < 0)
    (h9 : form116 x < 0)
    (h10 : 0 < form62 x)
    (h11 : form1028 x ≤ 0)
    (h12 : form1340 x ≤ 0)
    (h13 : form1378 x ≤ 0)
    (h14 : 0 ≤ form1551 x)
    (h15 : 0 ≤ form1676 x)
    : False := by
  unfold form1029 form1013 form883 form522 form510 form470 form465 form429 form180 form116 form62 form1028 form1340 form1378 form1551 form1676 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 2 * h2 + 2 * h3 + 2 * h4 + 3 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 2 * h12 + 1 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 371 would falsify these necessary sign disjuncts. -/
theorem conflict371 (x : Fin 35 → ℝ)
    (h0 : 0 < form1029 x)
    (h1 : form883 x < 0)
    (h2 : 0 < form522 x)
    (h3 : 0 < form515 x)
    (h4 : 0 < form510 x)
    (h5 : form470 x < 0)
    (h6 : 0 < form465 x)
    (h7 : form180 x < 0)
    (h8 : 0 < form62 x)
    (h9 : form1028 x ≤ 0)
    (h10 : form1108 x ≤ 0)
    (h11 : form1340 x ≤ 0)
    (h12 : form1378 x ≤ 0)
    (h13 : 0 ≤ form1551 x)
    (h14 : form1604 x ≤ 0)
    (h15 : 0 ≤ form1676 x)
    : False := by
  unfold form1029 form883 form522 form515 form510 form470 form465 form180 form62 form1028 form1108 form1340 form1378 form1551 form1604 form1676 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 3 * h0 + 2 * h1 + 3 * h2 + 1 * h3 + 3 * h4 + 2 * h5 + 2 * h6 + 2 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 372 would falsify these necessary sign disjuncts. -/
theorem conflict372 (x : Fin 35 → ℝ)
    (h0 : 0 < form1029 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form510 x)
    (h7 : form470 x < 0)
    (h8 : 0 < form465 x)
    (h9 : form180 x < 0)
    (h10 : form116 x < 0)
    (h11 : 0 < form62 x)
    (h12 : form1028 x ≤ 0)
    (h13 : 0 ≤ form1066 x)
    (h14 : form1098 x ≤ 0)
    (h15 : form1340 x ≤ 0)
    : False := by
  unfold form1029 form731 form729 form719 form717 form522 form510 form470 form465 form180 form116 form62 form1028 form1066 form1098 form1340 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 373 would falsify these necessary sign disjuncts. -/
theorem conflict373 (x : Fin 35 → ℝ)
    (h0 : 0 < form1029 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form510 x)
    (h7 : form470 x < 0)
    (h8 : 0 < form465 x)
    (h9 : form180 x < 0)
    (h10 : form116 x < 0)
    (h11 : 0 < form62 x)
    (h12 : form1028 x ≤ 0)
    (h13 : 0 ≤ form1066 x)
    (h14 : form1129 x ≤ 0)
    (h15 : form1340 x ≤ 0)
    : False := by
  unfold form1029 form731 form729 form719 form717 form522 form510 form470 form465 form180 form116 form62 form1028 form1066 form1129 form1340 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 374 would falsify these necessary sign disjuncts. -/
theorem conflict374 (x : Fin 35 → ℝ)
    (h0 : 0 < form1029 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form510 x)
    (h5 : 0 < form429 x)
    (h6 : 0 < form246 x)
    (h7 : form180 x < 0)
    (h8 : form116 x < 0)
    (h9 : 0 < form20 x)
    (h10 : 0 ≤ form978 x)
    (h11 : form1028 x ≤ 0)
    (h12 : 0 ≤ form1066 x)
    (h13 : form1129 x ≤ 0)
    (h14 : form1340 x ≤ 0)
    (h15 : form1604 x ≤ 0)
    : False := by
  unfold form1029 form731 form729 form719 form510 form429 form246 form180 form116 form20 form978 form1028 form1066 form1129 form1340 form1604 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 3 * h0 + 2 * h1 + 2 * h2 + 4 * h3 + 3 * h4 + 1 * h5 + 2 * h6 + 3 * h7 + 5 * h8 + 2 * h9 + 2 * h10 + 3 * h11 + 4 * h12 + 2 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 375 would falsify these necessary sign disjuncts. -/
theorem conflict375 (x : Fin 35 → ℝ)
    (h0 : 0 < form1029 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form510 x)
    (h5 : form404 x < 0)
    (h6 : 0 < form246 x)
    (h7 : 0 < form133 x)
    (h8 : form116 x < 0)
    (h9 : 0 < form62 x)
    (h10 : 0 ≤ form978 x)
    (h11 : form1028 x ≤ 0)
    (h12 : 0 ≤ form1065 x)
    (h13 : form1244 x ≤ 0)
    (h14 : form1340 x ≤ 0)
    (h15 : 0 ≤ form1551 x)
    : False := by
  unfold form1029 form731 form729 form719 form510 form404 form246 form133 form116 form62 form978 form1028 form1065 form1244 form1340 form1551 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 5 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 2 * h12 + 1 * h13 + 1 * h14 + 2 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 376 would falsify these necessary sign disjuncts. -/
theorem conflict376 (x : Fin 35 → ℝ)
    (h0 : 0 < form1029 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form624 x)
    (h5 : 0 < form620 x)
    (h6 : 0 < form615 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form510 x)
    (h9 : 0 < form429 x)
    (h10 : form180 x < 0)
    (h11 : form1028 x ≤ 0)
    (h12 : form1196 x ≤ 0)
    (h13 : form1340 x ≤ 0)
    (h14 : form1401 x ≤ 0)
    (h15 : 0 ≤ form1504 x)
    : False := by
  unfold form1029 form731 form729 form717 form624 form620 form615 form522 form510 form429 form180 form1028 form1196 form1340 form1401 form1504 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 377 would falsify these necessary sign disjuncts. -/
theorem conflict377 (x : Fin 35 → ℝ)
    (h0 : 0 < form1029 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form510 x)
    (h6 : form470 x < 0)
    (h7 : 0 < form465 x)
    (h8 : form180 x < 0)
    (h9 : 0 < form133 x)
    (h10 : 0 < form62 x)
    (h11 : form1028 x ≤ 0)
    (h12 : form1084 x ≤ 0)
    (h13 : 0 ≤ form1124 x)
    (h14 : form1340 x ≤ 0)
    (h15 : form1378 x ≤ 0)
    : False := by
  unfold form1029 form731 form729 form717 form522 form510 form470 form465 form180 form133 form62 form1028 form1084 form1124 form1340 form1378 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 2 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 378 would falsify these necessary sign disjuncts. -/
theorem conflict378 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form717 x)
    (h3 : 0 < form624 x)
    (h4 : 0 < form620 x)
    (h5 : 0 < form615 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form510 x)
    (h8 : form470 x < 0)
    (h9 : 0 < form465 x)
    (h10 : 0 < form429 x)
    (h11 : 0 < form133 x)
    (h12 : form78 x < 0)
    (h13 : form1196 x ≤ 0)
    (h14 : 0 ≤ form1480 x)
    (h15 : form1612 x ≤ 0)
    : False := by
  unfold form731 form729 form717 form624 form620 form615 form522 form510 form470 form465 form429 form133 form78 form1196 form1480 form1612 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 379 would falsify these necessary sign disjuncts. -/
theorem conflict379 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form629 x)
    (h2 : 0 < form624 x)
    (h3 : 0 < form620 x)
    (h4 : 0 < form615 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form510 x)
    (h7 : form470 x < 0)
    (h8 : 0 < form429 x)
    (h9 : form180 x < 0)
    (h10 : 0 < form179 x)
    (h11 : 0 < form133 x)
    (h12 : form80 x < 0)
    (h13 : 0 < form62 x)
    (h14 : 0 ≤ form1330 x)
    (h15 : form1348 x ≤ 0)
    : False := by
  unfold form719 form629 form624 form620 form615 form522 form510 form470 form429 form180 form179 form133 form80 form62 form1330 form1348 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 3 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 380 would falsify these necessary sign disjuncts. -/
theorem conflict380 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form629 x)
    (h2 : 0 < form624 x)
    (h3 : 0 < form620 x)
    (h4 : 0 < form615 x)
    (h5 : 0 < form510 x)
    (h6 : 0 < form429 x)
    (h7 : form180 x < 0)
    (h8 : 0 < form179 x)
    (h9 : 0 < form133 x)
    (h10 : form80 x < 0)
    (h11 : 0 < form18 x)
    (h12 : 0 < form6 x)
    (h13 : form1196 x ≤ 0)
    (h14 : 0 ≤ form1330 x)
    (h15 : form1348 x ≤ 0)
    : False := by
  unfold form719 form629 form624 form620 form615 form510 form429 form180 form179 form133 form80 form18 form6 form1196 form1330 form1348 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 3 * h1 + 6 * h2 + 6 * h3 + 6 * h4 + 6 * h5 + 7 * h6 + 3 * h7 + 1 * h8 + 2 * h9 + 4 * h10 + 2 * h11 + 2 * h12 + 6 * h13 + 2 * h14 + 2 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 381 would falsify these necessary sign disjuncts. -/
theorem conflict381 (x : Fin 35 → ℝ)
    (h0 : 0 < form629 x)
    (h1 : 0 < form624 x)
    (h2 : 0 < form620 x)
    (h3 : 0 < form615 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form519 x)
    (h6 : 0 < form510 x)
    (h7 : form470 x < 0)
    (h8 : 0 < form429 x)
    (h9 : form180 x < 0)
    (h10 : 0 < form179 x)
    (h11 : 0 < form175 x)
    (h12 : 0 < form133 x)
    (h13 : form1196 x ≤ 0)
    (h14 : 0 ≤ form1330 x)
    (h15 : form1428 x ≤ 0)
    : False := by
  unfold form629 form624 form620 form615 form522 form519 form510 form470 form429 form180 form179 form175 form133 form1196 form1330 form1428 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 3 * h1 + 2 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 3 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 382 would falsify these necessary sign disjuncts. -/
theorem conflict382 (x : Fin 35 → ℝ)
    (h0 : form1735 x < 0)
    (h1 : 0 < form1733 x)
    (h2 : 0 < form1732 x)
    (h3 : form1356 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form719 x)
    (h7 : 0 < form717 x)
    (h8 : 0 < form714 x)
    (h9 : 0 < form620 x)
    (h10 : 0 < form615 x)
    (h11 : 0 < form522 x)
    (h12 : 0 < form510 x)
    (h13 : form180 x < 0)
    (h14 : 0 ≤ form1028 x)
    (h15 : form1196 x ≤ 0)
    (h16 : 0 ≤ form1610 x)
    : False := by
  unfold form1735 form1733 form1732 form1356 form731 form729 form719 form717 form714 form620 form615 form522 form510 form180 form1028 form1196 form1610 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 2 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 383 would falsify these necessary sign disjuncts. -/
theorem conflict383 (x : Fin 35 → ℝ)
    (h0 : form1735 x < 0)
    (h1 : 0 < form1733 x)
    (h2 : 0 < form1732 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form714 x)
    (h5 : 0 < form629 x)
    (h6 : 0 < form620 x)
    (h7 : 0 < form615 x)
    (h8 : 0 < form510 x)
    (h9 : 0 < form465 x)
    (h10 : 0 < form429 x)
    (h11 : 0 < form133 x)
    (h12 : 0 ≤ form1028 x)
    (h13 : form1196 x ≤ 0)
    (h14 : form1364 x ≤ 0)
    (h15 : 0 ≤ form1401 x)
    (h16 : form1734 x ≤ 0)
    : False := by
  unfold form1735 form1733 form1732 form717 form714 form629 form620 form615 form510 form465 form429 form133 form1028 form1196 form1364 form1401 form1734 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 2 * h6 + 2 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 2 * h13 + 1 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 384 would falsify these necessary sign disjuncts. -/
theorem conflict384 (x : Fin 35 → ℝ)
    (h0 : form1734 x < 0)
    (h1 : 0 < form1732 x)
    (h2 : form1401 x < 0)
    (h3 : form955 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form629 x)
    (h7 : 0 < form620 x)
    (h8 : 0 < form615 x)
    (h9 : 0 < form510 x)
    (h10 : 0 < form429 x)
    (h11 : 0 < form246 x)
    (h12 : form180 x < 0)
    (h13 : form1196 x ≤ 0)
    (h14 : form1372 x ≤ 0)
    (h15 : 0 ≤ form1504 x)
    (h16 : 0 ≤ form1733 x)
    : False := by
  unfold form1734 form1732 form1401 form955 form731 form719 form629 form620 form615 form510 form429 form246 form180 form1196 form1372 form1504 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 2 * h7 + 2 * h8 + 2 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 2 * h13 + 1 * h14 + 1 * h15 + 2 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 385 would falsify these necessary sign disjuncts. -/
theorem conflict385 (x : Fin 35 → ℝ)
    (h0 : form1734 x < 0)
    (h1 : 0 < form1732 x)
    (h2 : form1401 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form629 x)
    (h7 : 0 < form620 x)
    (h8 : 0 < form615 x)
    (h9 : 0 < form522 x)
    (h10 : 0 < form510 x)
    (h11 : 0 < form429 x)
    (h12 : form180 x < 0)
    (h13 : form1196 x ≤ 0)
    (h14 : form1340 x ≤ 0)
    (h15 : 0 ≤ form1504 x)
    (h16 : 0 ≤ form1733 x)
    : False := by
  unfold form1734 form1732 form1401 form731 form729 form717 form629 form620 form615 form522 form510 form429 form180 form1196 form1340 form1504 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 2 * h7 + 2 * h8 + 1 * h9 + 2 * h10 + 2 * h11 + 2 * h12 + 2 * h13 + 1 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 386 would falsify these necessary sign disjuncts. -/
theorem conflict386 (x : Fin 35 → ℝ)
    (h0 : form1734 x < 0)
    (h1 : 0 < form1732 x)
    (h2 : form1401 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form629 x)
    (h6 : 0 < form620 x)
    (h7 : 0 < form615 x)
    (h8 : 0 < form510 x)
    (h9 : 0 < form429 x)
    (h10 : 0 < form246 x)
    (h11 : form180 x < 0)
    (h12 : form955 x ≤ 0)
    (h13 : form1196 x ≤ 0)
    (h14 : form1372 x ≤ 0)
    (h15 : 0 ≤ form1504 x)
    (h16 : 0 ≤ form1733 x)
    : False := by
  unfold form1734 form1732 form1401 form731 form719 form629 form620 form615 form510 form429 form246 form180 form955 form1196 form1372 form1504 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 2 * h6 + 2 * h7 + 2 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 2 * h13 + 1 * h14 + 1 * h15 + 2 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 387 would falsify these necessary sign disjuncts. -/
theorem conflict387 (x : Fin 35 → ℝ)
    (h0 : form1414 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form624 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form519 x)
    (h8 : form470 x < 0)
    (h9 : 0 < form465 x)
    (h10 : 0 < form429 x)
    (h11 : form180 x < 0)
    (h12 : 0 < form179 x)
    (h13 : 0 < form133 x)
    (h14 : form116 x < 0)
    (h15 : form78 x < 0)
    (h16 : 0 < form62 x)
    : False := by
  unfold form1414 form731 form729 form719 form717 form624 form522 form519 form470 form465 form429 form180 form179 form133 form116 form78 form62 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 388 would falsify these necessary sign disjuncts. -/
theorem conflict388 (x : Fin 35 → ℝ)
    (h0 : 0 < form1330 x)
    (h1 : 0 < form1029 x)
    (h2 : 0 < form624 x)
    (h3 : 0 < form620 x)
    (h4 : 0 < form615 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form510 x)
    (h8 : form470 x < 0)
    (h9 : 0 < form465 x)
    (h10 : 0 < form429 x)
    (h11 : form180 x < 0)
    (h12 : 0 < form133 x)
    (h13 : form1028 x ≤ 0)
    (h14 : 0 ≤ form1084 x)
    (h15 : form1108 x ≤ 0)
    (h16 : form1444 x ≤ 0)
    : False := by
  unfold form1330 form1029 form624 form620 form615 form522 form515 form510 form470 form465 form429 form180 form133 form1028 form1084 form1108 form1444 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 1 * h6 + 4 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 2 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 389 would falsify these necessary sign disjuncts. -/
theorem conflict389 (x : Fin 35 → ℝ)
    (h0 : 0 < form1239 x)
    (h1 : form1077 x < 0)
    (h2 : 0 < form1029 x)
    (h3 : form883 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form719 x)
    (h7 : 0 < form717 x)
    (h8 : 0 < form510 x)
    (h9 : 0 < form504 x)
    (h10 : form180 x < 0)
    (h11 : 0 < form133 x)
    (h12 : form116 x < 0)
    (h13 : 0 < form62 x)
    (h14 : 0 ≤ form1066 x)
    (h15 : form1340 x ≤ 0)
    (h16 : 0 ≤ form1551 x)
    : False := by
  unfold form1239 form1077 form1029 form883 form731 form729 form719 form717 form510 form504 form180 form133 form116 form62 form1066 form1340 form1551 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 2 * h12 + 2 * h13 + 1 * h14 + 2 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 390 would falsify these necessary sign disjuncts. -/
theorem conflict390 (x : Fin 35 → ℝ)
    (h0 : form1215 x < 0)
    (h1 : 0 < form1030 x)
    (h2 : 0 < form943 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form629 x)
    (h5 : 0 < form465 x)
    (h6 : 0 < form133 x)
    (h7 : form116 x < 0)
    (h8 : 0 < form62 x)
    (h9 : form793 x ≤ 0)
    (h10 : 0 ≤ form1066 x)
    (h11 : form1076 x ≤ 0)
    (h12 : 0 ≤ form1156 x)
    (h13 : 0 ≤ form1330 x)
    (h14 : 0 ≤ form1340 x)
    (h15 : form1480 x ≤ 0)
    (h16 : form1604 x ≤ 0)
    : False := by
  unfold form1215 form1030 form943 form719 form629 form465 form133 form116 form62 form793 form1066 form1076 form1156 form1330 form1340 form1480 form1604 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 4 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 391 would falsify these necessary sign disjuncts. -/
theorem conflict391 (x : Fin 35 → ℝ)
    (h0 : form1077 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form624 x)
    (h3 : 0 < form620 x)
    (h4 : 0 < form615 x)
    (h5 : 0 < form510 x)
    (h6 : 0 < form504 x)
    (h7 : form470 x < 0)
    (h8 : 0 < form429 x)
    (h9 : 0 < form133 x)
    (h10 : form116 x < 0)
    (h11 : 0 < form62 x)
    (h12 : 0 ≤ form1076 x)
    (h13 : 0 ≤ form1330 x)
    (h14 : form1340 x ≤ 0)
    (h15 : form1444 x ≤ 0)
    (h16 : 0 ≤ form1604 x)
    : False := by
  unfold form1077 form1013 form624 form620 form615 form510 form504 form470 form429 form133 form116 form62 form1076 form1330 form1340 form1444 form1604 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 2 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 392 would falsify these necessary sign disjuncts. -/
theorem conflict392 (x : Fin 35 → ℝ)
    (h0 : 0 < form1066 x)
    (h1 : 0 < form1029 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form510 x)
    (h6 : form404 x < 0)
    (h7 : 0 < form246 x)
    (h8 : 0 < form133 x)
    (h9 : form116 x < 0)
    (h10 : 0 < form62 x)
    (h11 : 0 ≤ form978 x)
    (h12 : form1028 x ≤ 0)
    (h13 : 0 ≤ form1065 x)
    (h14 : form1236 x ≤ 0)
    (h15 : form1340 x ≤ 0)
    (h16 : 0 ≤ form1551 x)
    : False := by
  unfold form1066 form1029 form731 form729 form719 form510 form404 form246 form133 form116 form62 form978 form1028 form1065 form1236 form1340 form1551 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 4 * h9 + 2 * h10 + 1 * h11 + 2 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 393 would falsify these necessary sign disjuncts. -/
theorem conflict393 (x : Fin 35 → ℝ)
    (h0 : 0 < form1029 x)
    (h1 : form1020 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form629 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form510 x)
    (h8 : 0 < form465 x)
    (h9 : 0 < form133 x)
    (h10 : 0 < form62 x)
    (h11 : form793 x ≤ 0)
    (h12 : 0 ≤ form978 x)
    (h13 : 0 ≤ form1066 x)
    (h14 : form1076 x ≤ 0)
    (h15 : 0 ≤ form1340 x)
    (h16 : form1604 x ≤ 0)
    : False := by
  unfold form1029 form1020 form731 form729 form719 form629 form522 form510 form465 form133 form62 form793 form978 form1066 form1076 form1340 form1604 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 2 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 394 would falsify these necessary sign disjuncts. -/
theorem conflict394 (x : Fin 35 → ℝ)
    (h0 : 0 < form1029 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form629 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form510 x)
    (h7 : 0 < form465 x)
    (h8 : 0 < form133 x)
    (h9 : 0 < form62 x)
    (h10 : form793 x ≤ 0)
    (h11 : 0 ≤ form978 x)
    (h12 : form1020 x ≤ 0)
    (h13 : 0 ≤ form1066 x)
    (h14 : form1076 x ≤ 0)
    (h15 : 0 ≤ form1340 x)
    (h16 : form1604 x ≤ 0)
    : False := by
  unfold form1029 form731 form729 form719 form629 form522 form510 form465 form133 form62 form793 form978 form1020 form1066 form1076 form1340 form1604 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 2 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 2 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 395 would falsify these necessary sign disjuncts. -/
theorem conflict395 (x : Fin 35 → ℝ)
    (h0 : form1024 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form624 x)
    (h5 : 0 < form620 x)
    (h6 : 0 < form615 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form519 x)
    (h9 : 0 < form510 x)
    (h10 : 0 < form465 x)
    (h11 : 0 < form133 x)
    (h12 : 0 ≤ form1028 x)
    (h13 : form1108 x ≤ 0)
    (h14 : 0 ≤ form1128 x)
    (h15 : form1196 x ≤ 0)
    (h16 : form1340 x ≤ 0)
    : False := by
  unfold form1024 form731 form729 form717 form624 form620 form615 form522 form519 form510 form465 form133 form1028 form1108 form1128 form1196 form1340 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 396 would falsify these necessary sign disjuncts. -/
theorem conflict396 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form519 x)
    (h7 : form470 x < 0)
    (h8 : 0 < form465 x)
    (h9 : 0 < form429 x)
    (h10 : form180 x < 0)
    (h11 : 0 < form133 x)
    (h12 : form116 x < 0)
    (h13 : 0 < form62 x)
    (h14 : form1340 x ≤ 0)
    (h15 : 0 ≤ form1551 x)
    (h16 : form1596 x ≤ 0)
    : False := by
  unfold form1013 form731 form729 form719 form717 form522 form519 form470 form465 form429 form180 form133 form116 form62 form1340 form1551 form1596 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 2 * h13 + 1 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 397 would falsify these necessary sign disjuncts. -/
theorem conflict397 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form624 x)
    (h5 : 0 < form620 x)
    (h6 : 0 < form615 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form510 x)
    (h9 : form470 x < 0)
    (h10 : 0 < form465 x)
    (h11 : 0 < form429 x)
    (h12 : 0 < form133 x)
    (h13 : form78 x < 0)
    (h14 : form1196 x ≤ 0)
    (h15 : 0 ≤ form1480 x)
    (h16 : form1596 x ≤ 0)
    : False := by
  unfold form1013 form731 form729 form717 form624 form620 form615 form522 form510 form470 form465 form429 form133 form78 form1196 form1480 form1596 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 398 would falsify these necessary sign disjuncts. -/
theorem conflict398 (x : Fin 35 → ℝ)
    (h0 : form883 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form629 x)
    (h6 : 0 < form522 x)
    (h7 : form470 x < 0)
    (h8 : 0 < form429 x)
    (h9 : 0 < form246 x)
    (h10 : 0 < form179 x)
    (h11 : form116 x < 0)
    (h12 : form793 x ≤ 0)
    (h13 : 0 ≤ form1065 x)
    (h14 : form1098 x ≤ 0)
    (h15 : 0 ≤ form1551 x)
    (h16 : form1604 x ≤ 0)
    : False := by
  unfold form883 form731 form729 form719 form717 form629 form522 form470 form429 form246 form179 form116 form793 form1065 form1098 form1551 form1604 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 6 * h0 + 1 * h1 + 1 * h2 + 3 * h3 + 1 * h4 + 4 * h5 + 2 * h6 + 3 * h7 + 7 * h8 + 2 * h9 + 3 * h10 + 2 * h11 + 2 * h12 + 3 * h13 + 1 * h14 + 3 * h15 + 4 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 399 would falsify these necessary sign disjuncts. -/
theorem conflict399 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form629 x)
    (h5 : 0 < form624 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form519 x)
    (h8 : form470 x < 0)
    (h9 : 0 < form465 x)
    (h10 : 0 < form429 x)
    (h11 : form180 x < 0)
    (h12 : form116 x < 0)
    (h13 : form80 x < 0)
    (h14 : form78 x < 0)
    (h15 : 0 < form62 x)
    (h16 : form1113 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form629 form624 form522 form519 form470 form465 form429 form180 form116 form80 form78 form62 form1113 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

#print axioms conflict399
end E827Upper.Hard34327166976
