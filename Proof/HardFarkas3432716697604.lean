module

public import Proof.HardForms34327166976
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace E827Upper.Hard34327166976
set_option maxHeartbeats 0
set_option maxRecDepth 20000

/-- Falsifying clause 400 would falsify these necessary sign disjuncts. -/
theorem conflict400 (x : Fin 35 → ℝ)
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
    (h10 : form180 x < 0)
    (h11 : 0 < form179 x)
    (h12 : 0 < form133 x)
    (h13 : form116 x < 0)
    (h14 : form78 x < 0)
    (h15 : 0 < form62 x)
    (h16 : form1414 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form624 form522 form519 form470 form465 form429 form180 form179 form133 form116 form78 form62 form1414 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 401 would falsify these necessary sign disjuncts. -/
theorem conflict401 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form629 x)
    (h2 : 0 < form624 x)
    (h3 : 0 < form620 x)
    (h4 : 0 < form615 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form519 x)
    (h7 : 0 < form510 x)
    (h8 : 0 < form429 x)
    (h9 : form180 x < 0)
    (h10 : 0 < form179 x)
    (h11 : 0 < form175 x)
    (h12 : 0 < form133 x)
    (h13 : form80 x < 0)
    (h14 : form1196 x ≤ 0)
    (h15 : 0 ≤ form1330 x)
    (h16 : form1580 x ≤ 0)
    : False := by
  unfold form719 form629 form624 form620 form615 form522 form519 form510 form429 form180 form179 form175 form133 form80 form1196 form1330 form1580 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 3 * h2 + 3 * h3 + 3 * h4 + 1 * h5 + 1 * h6 + 3 * h7 + 3 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 2 * h13 + 3 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 402 would falsify these necessary sign disjuncts. -/
theorem conflict402 (x : Fin 35 → ℝ)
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
    (h13 : form1028 x ≤ 0)
    (h14 : form1196 x ≤ 0)
    (h15 : 0 ≤ form1330 x)
    (h16 : form1332 x ≤ 0)
    : False := by
  unfold form719 form629 form624 form620 form615 form522 form510 form470 form429 form180 form179 form133 form80 form1028 form1196 form1330 form1332 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 3 * h1 + 6 * h2 + 5 * h3 + 5 * h4 + 1 * h5 + 5 * h6 + 2 * h7 + 7 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 1 * h13 + 3 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 403 would falsify these necessary sign disjuncts. -/
theorem conflict403 (x : Fin 35 → ℝ)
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
    (h11 : form180 x < 0)
    (h12 : 0 < form133 x)
    (h13 : form1084 x ≤ 0)
    (h14 : form1196 x ≤ 0)
    (h15 : 0 ≤ form1330 x)
    (h16 : form1428 x ≤ 0)
    : False := by
  unfold form629 form624 form620 form615 form522 form519 form515 form510 form470 form465 form429 form180 form133 form1084 form1196 form1330 form1428 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 4 * h1 + 3 * h2 + 3 * h3 + 2 * h4 + 2 * h5 + 1 * h6 + 3 * h7 + 2 * h8 + 1 * h9 + 4 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 2 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 404 would falsify these necessary sign disjuncts. -/
theorem conflict404 (x : Fin 35 → ℝ)
    (h0 : 0 < form629 x)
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
    (h11 : 0 < form133 x)
    (h12 : form1028 x ≤ 0)
    (h13 : 0 ≤ form1084 x)
    (h14 : form1172 x ≤ 0)
    (h15 : 0 ≤ form1330 x)
    (h16 : form1428 x ≤ 0)
    : False := by
  unfold form629 form624 form620 form615 form522 form515 form510 form470 form465 form429 form180 form133 form1028 form1084 form1172 form1330 form1428 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 3 * h0 + 4 * h1 + 3 * h2 + 3 * h3 + 2 * h4 + 1 * h5 + 3 * h6 + 4 * h7 + 1 * h8 + 6 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 1 * h13 + 2 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 405 would falsify these necessary sign disjuncts. -/
theorem conflict405 (x : Fin 35 → ℝ)
    (h0 : 0 < form629 x)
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
    (h11 : 0 < form133 x)
    (h12 : form1028 x ≤ 0)
    (h13 : 0 ≤ form1084 x)
    (h14 : form1172 x ≤ 0)
    (h15 : 0 ≤ form1330 x)
    (h16 : form1444 x ≤ 0)
    : False := by
  unfold form629 form624 form620 form615 form522 form515 form510 form470 form465 form429 form180 form133 form1028 form1084 form1172 form1330 form1444 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 2 * h2 + 2 * h3 + 2 * h4 + 1 * h5 + 2 * h6 + 3 * h7 + 1 * h8 + 4 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 2 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 406 would falsify these necessary sign disjuncts. -/
theorem conflict406 (x : Fin 35 → ℝ)
    (h0 : form1422 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form629 x)
    (h6 : 0 < form624 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form519 x)
    (h9 : form470 x < 0)
    (h10 : 0 < form465 x)
    (h11 : 0 < form429 x)
    (h12 : form180 x < 0)
    (h13 : 0 < form133 x)
    (h14 : form116 x < 0)
    (h15 : form80 x < 0)
    (h16 : form78 x < 0)
    (h17 : 0 < form62 x)
    : False := by
  unfold form1422 form731 form729 form719 form717 form629 form624 form522 form519 form470 form465 form429 form180 form133 form116 form80 form78 form62 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 2 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 407 would falsify these necessary sign disjuncts. -/
theorem conflict407 (x : Fin 35 → ℝ)
    (h0 : 0 < form1330 x)
    (h1 : 0 < form1029 x)
    (h2 : 0 < form629 x)
    (h3 : 0 < form624 x)
    (h4 : 0 < form620 x)
    (h5 : 0 < form615 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form510 x)
    (h9 : form470 x < 0)
    (h10 : 0 < form465 x)
    (h11 : 0 < form429 x)
    (h12 : form180 x < 0)
    (h13 : 0 < form133 x)
    (h14 : form1028 x ≤ 0)
    (h15 : 0 ≤ form1084 x)
    (h16 : form1108 x ≤ 0)
    (h17 : form1428 x ≤ 0)
    : False := by
  unfold form1330 form1029 form629 form624 form620 form615 form522 form515 form510 form470 form465 form429 form180 form133 form1028 form1084 form1108 form1428 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 4 * h3 + 3 * h4 + 3 * h5 + 2 * h6 + 1 * h7 + 5 * h8 + 2 * h9 + 1 * h10 + 4 * h11 + 1 * h12 + 1 * h13 + 2 * h14 + 1 * h15 + 2 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 408 would falsify these necessary sign disjuncts. -/
theorem conflict408 (x : Fin 35 → ℝ)
    (h0 : form1330 x < 0)
    (h1 : 0 < form793 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form629 x)
    (h5 : 0 < form624 x)
    (h6 : 0 < form620 x)
    (h7 : 0 < form615 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form510 x)
    (h10 : 0 < form429 x)
    (h11 : form180 x < 0)
    (h12 : 0 ≤ form981 x)
    (h13 : 0 ≤ form1084 x)
    (h14 : form1108 x ≤ 0)
    (h15 : form1340 x ≤ 0)
    (h16 : 0 ≤ form1551 x)
    (h17 : form1734 x ≤ 0)
    : False := by
  unfold form1330 form793 form731 form729 form629 form624 form620 form615 form522 form510 form429 form180 form981 form1084 form1108 form1340 form1551 form1734 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 2 * h7 + 1 * h8 + 2 * h9 + 2 * h10 + 3 * h11 + 1 * h12 + 2 * h13 + 2 * h14 + 1 * h15 + 1 * h16 + 2 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 409 would falsify these necessary sign disjuncts. -/
theorem conflict409 (x : Fin 35 → ℝ)
    (h0 : form1326 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form629 x)
    (h6 : 0 < form624 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form519 x)
    (h9 : form470 x < 0)
    (h10 : 0 < form465 x)
    (h11 : 0 < form429 x)
    (h12 : form180 x < 0)
    (h13 : 0 < form133 x)
    (h14 : form116 x < 0)
    (h15 : form80 x < 0)
    (h16 : form78 x < 0)
    (h17 : 0 < form62 x)
    : False := by
  unfold form1326 form731 form729 form719 form717 form629 form624 form522 form519 form470 form465 form429 form180 form133 form116 form80 form78 form62 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 2 * h16 + 2 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 410 would falsify these necessary sign disjuncts. -/
theorem conflict410 (x : Fin 35 → ℝ)
    (h0 : form1310 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form629 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form519 x)
    (h8 : form470 x < 0)
    (h9 : 0 < form465 x)
    (h10 : 0 < form429 x)
    (h11 : form180 x < 0)
    (h12 : 0 < form179 x)
    (h13 : 0 < form175 x)
    (h14 : 0 < form133 x)
    (h15 : form80 x < 0)
    (h16 : form78 x < 0)
    (h17 : 0 < form62 x)
    : False := by
  unfold form1310 form731 form729 form719 form717 form629 form522 form519 form470 form465 form429 form180 form179 form175 form133 form80 form78 form62 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 2 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 411 would falsify these necessary sign disjuncts. -/
theorem conflict411 (x : Fin 35 → ℝ)
    (h0 : form1149 x < 0)
    (h1 : form1024 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form629 x)
    (h6 : 0 < form624 x)
    (h7 : 0 < form620 x)
    (h8 : 0 < form615 x)
    (h9 : 0 < form519 x)
    (h10 : 0 < form510 x)
    (h11 : 0 < form504 x)
    (h12 : 0 < form465 x)
    (h13 : 0 < form429 x)
    (h14 : 0 < form133 x)
    (h15 : 0 ≤ form1128 x)
    (h16 : form1196 x ≤ 0)
    (h17 : form1340 x ≤ 0)
    : False := by
  unfold form1149 form1024 form731 form729 form717 form629 form624 form620 form615 form519 form510 form504 form465 form429 form133 form1128 form1196 form1340 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 2 * h7 + 2 * h8 + 1 * h9 + 3 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 2 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 412 would falsify these necessary sign disjuncts. -/
theorem conflict412 (x : Fin 35 → ℝ)
    (h0 : 0 < form1078 x)
    (h1 : 0 < form981 x)
    (h2 : 0 < form945 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form629 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form465 x)
    (h9 : form180 x < 0)
    (h10 : 0 < form133 x)
    (h11 : form116 x < 0)
    (h12 : form793 x ≤ 0)
    (h13 : form1044 x ≤ 0)
    (h14 : 0 ≤ form1066 x)
    (h15 : form1172 x ≤ 0)
    (h16 : 0 ≤ form1340 x)
    (h17 : form1604 x ≤ 0)
    : False := by
  unfold form1078 form981 form945 form731 form729 form719 form629 form522 form465 form180 form133 form116 form793 form1044 form1066 form1172 form1340 form1604 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 1 * h13 + 2 * h14 + 1 * h15 + 1 * h16 + 2 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 413 would falsify these necessary sign disjuncts. -/
theorem conflict413 (x : Fin 35 → ℝ)
    (h0 : 0 < form1066 x)
    (h1 : form1046 x < 0)
    (h2 : form995 x < 0)
    (h3 : form879 x < 0)
    (h4 : 0 < form719 x)
    (h5 : 0 < form629 x)
    (h6 : 0 < form510 x)
    (h7 : 0 < form429 x)
    (h8 : form404 x < 0)
    (h9 : 0 < form133 x)
    (h10 : form116 x < 0)
    (h11 : 0 < form62 x)
    (h12 : 0 ≤ form1065 x)
    (h13 : 0 ≤ form1330 x)
    (h14 : 0 ≤ form1340 x)
    (h15 : 0 ≤ form1527 x)
    (h16 : form1604 x ≤ 0)
    (h17 : 0 ≤ form1676 x)
    : False := by
  unfold form1066 form1046 form995 form879 form719 form629 form510 form429 form404 form133 form116 form62 form1065 form1330 form1340 form1527 form1604 form1676 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 2 * h3 + 3 * h4 + 5 * h5 + 2 * h6 + 2 * h7 + 4 * h8 + 2 * h9 + 4 * h10 + 3 * h11 + 1 * h12 + 2 * h13 + 4 * h14 + 4 * h15 + 3 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 414 would falsify these necessary sign disjuncts. -/
theorem conflict414 (x : Fin 35 → ℝ)
    (h0 : 0 < form1066 x)
    (h1 : form1024 x < 0)
    (h2 : form867 x < 0)
    (h3 : 0 < form719 x)
    (h4 : 0 < form629 x)
    (h5 : 0 < form624 x)
    (h6 : 0 < form620 x)
    (h7 : 0 < form615 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form519 x)
    (h10 : 0 < form510 x)
    (h11 : form116 x < 0)
    (h12 : form1036 x ≤ 0)
    (h13 : 0 ≤ form1108 x)
    (h14 : form1128 x ≤ 0)
    (h15 : form1196 x ≤ 0)
    (h16 : form1340 x ≤ 0)
    (h17 : 0 ≤ form1604 x)
    : False := by
  unfold form1066 form1024 form867 form719 form629 form624 form620 form615 form522 form519 form510 form116 form1036 form1108 form1128 form1196 form1340 form1604 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 3 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 2 * h16 + 2 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 415 would falsify these necessary sign disjuncts. -/
theorem conflict415 (x : Fin 35 → ℝ)
    (h0 : 0 < form1029 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form510 x)
    (h6 : 0 < form465 x)
    (h7 : form404 x < 0)
    (h8 : form180 x < 0)
    (h9 : 0 < form133 x)
    (h10 : form116 x < 0)
    (h11 : 0 < form62 x)
    (h12 : 0 ≤ form978 x)
    (h13 : form1028 x ≤ 0)
    (h14 : 0 ≤ form1096 x)
    (h15 : form1108 x ≤ 0)
    (h16 : 0 ≤ form1551 x)
    (h17 : form1604 x ≤ 0)
    : False := by
  unfold form1029 form731 form729 form719 form522 form510 form465 form404 form180 form133 form116 form62 form978 form1028 form1096 form1108 form1551 form1604 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 416 would falsify these necessary sign disjuncts. -/
theorem conflict416 (x : Fin 35 → ℝ)
    (h0 : 0 < form1029 x)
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
    (h12 : form180 x < 0)
    (h13 : form1028 x ≤ 0)
    (h14 : form1196 x ≤ 0)
    (h15 : form1340 x ≤ 0)
    (h16 : form1401 x ≤ 0)
    (h17 : 0 ≤ form1704 x)
    : False := by
  unfold form1029 form731 form729 form717 form624 form620 form615 form522 form510 form470 form465 form429 form180 form1028 form1196 form1340 form1401 form1704 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 417 would falsify these necessary sign disjuncts. -/
theorem conflict417 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : form883 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form629 x)
    (h7 : 0 < form522 x)
    (h8 : form470 x < 0)
    (h9 : 0 < form429 x)
    (h10 : 0 < form246 x)
    (h11 : 0 < form179 x)
    (h12 : form116 x < 0)
    (h13 : form793 x ≤ 0)
    (h14 : 0 ≤ form1065 x)
    (h15 : form1129 x ≤ 0)
    (h16 : 0 ≤ form1551 x)
    (h17 : form1604 x ≤ 0)
    : False := by
  unfold form1013 form883 form731 form729 form719 form717 form629 form522 form470 form429 form246 form179 form116 form793 form1065 form1129 form1551 form1604 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 6 * h1 + 1 * h2 + 1 * h3 + 3 * h4 + 1 * h5 + 4 * h6 + 2 * h7 + 4 * h8 + 8 * h9 + 2 * h10 + 2 * h11 + 2 * h12 + 2 * h13 + 3 * h14 + 1 * h15 + 3 * h16 + 4 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 418 would falsify these necessary sign disjuncts. -/
theorem conflict418 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : form833 x < 0)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form624 x)
    (h5 : 0 < form620 x)
    (h6 : 0 < form615 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form519 x)
    (h9 : 0 < form510 x)
    (h10 : form470 x < 0)
    (h11 : 0 < form429 x)
    (h12 : 0 < form246 x)
    (h13 : form116 x < 0)
    (h14 : 0 ≤ form1065 x)
    (h15 : form1196 x ≤ 0)
    (h16 : form1340 x ≤ 0)
    (h17 : 0 ≤ form1551 x)
    : False := by
  unfold form1013 form833 form719 form717 form624 form620 form615 form522 form519 form510 form470 form429 form246 form116 form1065 form1196 form1340 form1551 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 3 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 419 would falsify these necessary sign disjuncts. -/
theorem conflict419 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : 0 < form719 x)
    (h2 : 0 < form717 x)
    (h3 : 0 < form624 x)
    (h4 : 0 < form620 x)
    (h5 : 0 < form615 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form519 x)
    (h8 : 0 < form510 x)
    (h9 : form470 x < 0)
    (h10 : 0 < form429 x)
    (h11 : 0 < form246 x)
    (h12 : form116 x < 0)
    (h13 : form833 x ≤ 0)
    (h14 : 0 ≤ form1065 x)
    (h15 : form1196 x ≤ 0)
    (h16 : form1340 x ≤ 0)
    (h17 : 0 ≤ form1551 x)
    : False := by
  unfold form1013 form719 form717 form624 form620 form615 form522 form519 form510 form470 form429 form246 form116 form833 form1065 form1196 form1340 form1551 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 3 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 420 would falsify these necessary sign disjuncts. -/
theorem conflict420 (x : Fin 35 → ℝ)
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
    (h12 : 0 < form133 x)
    (h13 : form116 x < 0)
    (h14 : form80 x < 0)
    (h15 : form78 x < 0)
    (h16 : 0 < form62 x)
    (h17 : form1326 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form629 form624 form522 form519 form470 form465 form429 form180 form133 form116 form80 form78 form62 form1326 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 2 * h15 + 2 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 421 would falsify these necessary sign disjuncts. -/
theorem conflict421 (x : Fin 35 → ℝ)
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
    (h12 : 0 < form133 x)
    (h13 : form116 x < 0)
    (h14 : form80 x < 0)
    (h15 : form78 x < 0)
    (h16 : 0 < form62 x)
    (h17 : form1422 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form629 form624 form522 form519 form470 form465 form429 form180 form133 form116 form80 form78 form62 form1422 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 2 * h15 + 1 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 422 would falsify these necessary sign disjuncts. -/
theorem conflict422 (x : Fin 35 → ℝ)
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
    (h12 : 0 < form133 x)
    (h13 : form116 x < 0)
    (h14 : form80 x < 0)
    (h15 : form78 x < 0)
    (h16 : 0 < form62 x)
    (h17 : form1502 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form629 form624 form522 form519 form470 form465 form429 form180 form133 form116 form80 form78 form62 form1502 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 423 would falsify these necessary sign disjuncts. -/
theorem conflict423 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form629 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form519 x)
    (h7 : form470 x < 0)
    (h8 : 0 < form465 x)
    (h9 : 0 < form429 x)
    (h10 : form180 x < 0)
    (h11 : 0 < form179 x)
    (h12 : 0 < form175 x)
    (h13 : 0 < form133 x)
    (h14 : form80 x < 0)
    (h15 : form78 x < 0)
    (h16 : 0 < form62 x)
    (h17 : form1310 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form629 form522 form519 form470 form465 form429 form180 form179 form175 form133 form80 form78 form62 form1310 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 2 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 424 would falsify these necessary sign disjuncts. -/
theorem conflict424 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form629 x)
    (h2 : 0 < form624 x)
    (h3 : 0 < form620 x)
    (h4 : 0 < form615 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form519 x)
    (h7 : 0 < form510 x)
    (h8 : form470 x < 0)
    (h9 : 0 < form429 x)
    (h10 : form180 x < 0)
    (h11 : 0 < form179 x)
    (h12 : 0 < form175 x)
    (h13 : 0 < form133 x)
    (h14 : form80 x < 0)
    (h15 : form1196 x ≤ 0)
    (h16 : 0 ≤ form1330 x)
    (h17 : form1332 x ≤ 0)
    : False := by
  unfold form719 form629 form624 form620 form615 form522 form519 form510 form470 form429 form180 form179 form175 form133 form80 form1196 form1330 form1332 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 5 * h2 + 4 * h3 + 4 * h4 + 1 * h5 + 1 * h6 + 4 * h7 + 1 * h8 + 5 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 2 * h14 + 3 * h15 + 1 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 425 would falsify these necessary sign disjuncts. -/
theorem conflict425 (x : Fin 35 → ℝ)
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
    (h11 : form180 x < 0)
    (h12 : 0 < form179 x)
    (h13 : 0 < form133 x)
    (h14 : 0 < form62 x)
    (h15 : form1044 x ≤ 0)
    (h16 : 0 ≤ form1330 x)
    (h17 : form1428 x ≤ 0)
    : False := by
  unfold form629 form624 form620 form615 form522 form519 form515 form510 form470 form465 form429 form180 form179 form133 form62 form1044 form1330 form1428 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 3 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 2 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 2 * h14 + 1 * h15 + 1 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 426 would falsify these necessary sign disjuncts. -/
theorem conflict426 (x : Fin 35 → ℝ)
    (h0 : 0 < form1733 x)
    (h1 : 0 < form1732 x)
    (h2 : 0 < form1676 x)
    (h3 : form1356 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form719 x)
    (h7 : 0 < form717 x)
    (h8 : 0 < form629 x)
    (h9 : 0 < form620 x)
    (h10 : 0 < form615 x)
    (h11 : 0 < form522 x)
    (h12 : 0 < form510 x)
    (h13 : 0 < form429 x)
    (h14 : form180 x < 0)
    (h15 : form1196 x ≤ 0)
    (h16 : form1401 x ≤ 0)
    (h17 : 0 ≤ form1504 x)
    (h18 : form1734 x ≤ 0)
    : False := by
  unfold form1733 form1732 form1676 form1356 form731 form729 form719 form717 form629 form620 form615 form522 form510 form429 form180 form1196 form1401 form1504 form1734 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 2 * h9 + 2 * h10 + 1 * h11 + 2 * h12 + 1 * h13 + 2 * h14 + 2 * h15 + 1 * h16 + 1 * h17 + 2 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 427 would falsify these necessary sign disjuncts. -/
theorem conflict427 (x : Fin 35 → ℝ)
    (h0 : 0 < form1732 x)
    (h1 : form824 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form620 x)
    (h4 : 0 < form615 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form510 x)
    (h7 : 0 < form429 x)
    (h8 : form230 x < 0)
    (h9 : form180 x < 0)
    (h10 : form117 x < 0)
    (h11 : form78 x < 0)
    (h12 : 0 ≤ form1028 x)
    (h13 : form1084 x ≤ 0)
    (h14 : form1196 x ≤ 0)
    (h15 : 0 ≤ form1207 x)
    (h16 : form1401 x ≤ 0)
    (h17 : 0 ≤ form1504 x)
    (h18 : form1734 x ≤ 0)
    : False := by
  unfold form1732 form824 form731 form620 form615 form522 form510 form429 form230 form180 form117 form78 form1028 form1084 form1196 form1207 form1401 form1504 form1734 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 3 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 2 * h11 + 2 * h12 + 1 * h13 + 3 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 428 would falsify these necessary sign disjuncts. -/
theorem conflict428 (x : Fin 35 → ℝ)
    (h0 : form1318 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form629 x)
    (h6 : 0 < form624 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form519 x)
    (h9 : form470 x < 0)
    (h10 : 0 < form465 x)
    (h11 : 0 < form429 x)
    (h12 : form180 x < 0)
    (h13 : 0 < form179 x)
    (h14 : 0 < form133 x)
    (h15 : form116 x < 0)
    (h16 : form80 x < 0)
    (h17 : form78 x < 0)
    (h18 : 0 < form62 x)
    : False := by
  unfold form1318 form731 form729 form719 form717 form629 form624 form522 form519 form470 form465 form429 form180 form179 form133 form116 form80 form78 form62 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 2 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 429 would falsify these necessary sign disjuncts. -/
theorem conflict429 (x : Fin 35 → ℝ)
    (h0 : form1141 x < 0)
    (h1 : form1024 x < 0)
    (h2 : form867 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form629 x)
    (h7 : 0 < form624 x)
    (h8 : 0 < form620 x)
    (h9 : 0 < form615 x)
    (h10 : 0 < form519 x)
    (h11 : 0 < form510 x)
    (h12 : 0 < form504 x)
    (h13 : 0 < form465 x)
    (h14 : 0 < form429 x)
    (h15 : 0 < form133 x)
    (h16 : 0 ≤ form1128 x)
    (h17 : form1196 x ≤ 0)
    (h18 : form1340 x ≤ 0)
    : False := by
  unfold form1141 form1024 form867 form731 form729 form717 form629 form624 form620 form615 form519 form510 form504 form465 form429 form133 form1128 form1196 form1340 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 3 * h6 + 3 * h7 + 3 * h8 + 3 * h9 + 1 * h10 + 4 * h11 + 1 * h12 + 1 * h13 + 3 * h14 + 1 * h15 + 1 * h16 + 2 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 430 would falsify these necessary sign disjuncts. -/
theorem conflict430 (x : Fin 35 → ℝ)
    (h0 : 0 < form1133 x)
    (h1 : 0 < form1029 x)
    (h2 : form1024 x < 0)
    (h3 : 0 < form1013 x)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form510 x)
    (h8 : 0 < form465 x)
    (h9 : 0 < form246 x)
    (h10 : 0 < form133 x)
    (h11 : 0 ≤ form976 x)
    (h12 : form1028 x ≤ 0)
    (h13 : form1116 x ≤ 0)
    (h14 : 0 ≤ form1128 x)
    (h15 : form1132 x ≤ 0)
    (h16 : form1196 x ≤ 0)
    (h17 : form1340 x ≤ 0)
    (h18 : form1604 x ≤ 0)
    : False := by
  unfold form1133 form1029 form1024 form1013 form731 form729 form717 form510 form465 form246 form133 form976 form1028 form1116 form1128 form1132 form1196 form1340 form1604 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 3 * h1 + 2 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 1 * h6 + 4 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 2 * h13 + 3 * h14 + 1 * h15 + 2 * h16 + 1 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 431 would falsify these necessary sign disjuncts. -/
theorem conflict431 (x : Fin 35 → ℝ)
    (h0 : 0 < form1066 x)
    (h1 : form1046 x < 0)
    (h2 : form995 x < 0)
    (h3 : form879 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form629 x)
    (h7 : 0 < form510 x)
    (h8 : 0 < form429 x)
    (h9 : 0 < form133 x)
    (h10 : form116 x < 0)
    (h11 : 0 < form62 x)
    (h12 : 0 ≤ form978 x)
    (h13 : form1044 x ≤ 0)
    (h14 : 0 ≤ form1065 x)
    (h15 : 0 ≤ form1340 x)
    (h16 : 0 ≤ form1480 x)
    (h17 : form1604 x ≤ 0)
    (h18 : form1734 x ≤ 0)
    : False := by
  unfold form1066 form1046 form995 form879 form731 form729 form629 form510 form429 form133 form116 form62 form978 form1044 form1065 form1340 form1480 form1604 form1734 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 2 * h10 + 1 * h11 + 2 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 2 * h16 + 1 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 432 would falsify these necessary sign disjuncts. -/
theorem conflict432 (x : Fin 35 → ℝ)
    (h0 : 0 < form1066 x)
    (h1 : form1046 x < 0)
    (h2 : form995 x < 0)
    (h3 : form879 x < 0)
    (h4 : 0 < form719 x)
    (h5 : 0 < form629 x)
    (h6 : 0 < form510 x)
    (h7 : 0 < form429 x)
    (h8 : form404 x < 0)
    (h9 : 0 < form133 x)
    (h10 : form116 x < 0)
    (h11 : 0 < form62 x)
    (h12 : form1044 x ≤ 0)
    (h13 : 0 ≤ form1065 x)
    (h14 : 0 ≤ form1330 x)
    (h15 : 0 ≤ form1340 x)
    (h16 : 0 ≤ form1527 x)
    (h17 : form1604 x ≤ 0)
    (h18 : 0 ≤ form1660 x)
    : False := by
  unfold form1066 form1046 form995 form879 form719 form629 form510 form429 form404 form133 form116 form62 form1044 form1065 form1330 form1340 form1527 form1604 form1660 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 2 * h3 + 2 * h4 + 4 * h5 + 1 * h6 + 1 * h7 + 4 * h8 + 2 * h9 + 4 * h10 + 3 * h11 + 1 * h12 + 1 * h13 + 2 * h14 + 3 * h15 + 4 * h16 + 2 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 433 would falsify these necessary sign disjuncts. -/
theorem conflict433 (x : Fin 35 → ℝ)
    (h0 : 0 < form1066 x)
    (h1 : 0 < form1029 x)
    (h2 : form1024 x < 0)
    (h3 : 0 < form976 x)
    (h4 : form883 x < 0)
    (h5 : 0 < form731 x)
    (h6 : 0 < form729 x)
    (h7 : 0 < form719 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form510 x)
    (h10 : 0 < form246 x)
    (h11 : 0 < form133 x)
    (h12 : form116 x < 0)
    (h13 : form1028 x ≤ 0)
    (h14 : 0 ≤ form1065 x)
    (h15 : form1116 x ≤ 0)
    (h16 : form1196 x ≤ 0)
    (h17 : form1340 x ≤ 0)
    (h18 : 0 ≤ form1551 x)
    : False := by
  unfold form1066 form1029 form1024 form976 form883 form731 form729 form719 form522 form510 form246 form133 form116 form1028 form1065 form1116 form1196 form1340 form1551 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 3 * h1 + 2 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 3 * h9 + 1 * h10 + 1 * h11 + 4 * h12 + 2 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 2 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 434 would falsify these necessary sign disjuncts. -/
theorem conflict434 (x : Fin 35 → ℝ)
    (h0 : 0 < form1066 x)
    (h1 : 0 < form1029 x)
    (h2 : form1024 x < 0)
    (h3 : 0 < form976 x)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form719 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form510 x)
    (h9 : 0 < form246 x)
    (h10 : 0 < form133 x)
    (h11 : form116 x < 0)
    (h12 : form883 x ≤ 0)
    (h13 : form1028 x ≤ 0)
    (h14 : 0 ≤ form1065 x)
    (h15 : form1116 x ≤ 0)
    (h16 : form1196 x ≤ 0)
    (h17 : form1340 x ≤ 0)
    (h18 : 0 ≤ form1551 x)
    : False := by
  unfold form1066 form1029 form1024 form976 form731 form729 form719 form522 form510 form246 form133 form116 form883 form1028 form1065 form1116 form1196 form1340 form1551 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 3 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 3 * h8 + 1 * h9 + 1 * h10 + 4 * h11 + 2 * h12 + 2 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 2 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 435 would falsify these necessary sign disjuncts. -/
theorem conflict435 (x : Fin 35 → ℝ)
    (h0 : form1046 x < 0)
    (h1 : form995 x < 0)
    (h2 : form879 x < 0)
    (h3 : 0 < form719 x)
    (h4 : 0 < form629 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form510 x)
    (h7 : 0 < form429 x)
    (h8 : form404 x < 0)
    (h9 : 0 < form179 x)
    (h10 : 0 < form133 x)
    (h11 : form116 x < 0)
    (h12 : 0 < form62 x)
    (h13 : 0 ≤ form1065 x)
    (h14 : 0 ≤ form1330 x)
    (h15 : 0 ≤ form1340 x)
    (h16 : 0 ≤ form1527 x)
    (h17 : form1604 x ≤ 0)
    (h18 : form1668 x ≤ 0)
    : False := by
  unfold form1046 form995 form879 form719 form629 form522 form510 form429 form404 form179 form133 form116 form62 form1065 form1330 form1340 form1527 form1604 form1668 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 2 * h10 + 2 * h11 + 2 * h12 + 1 * h13 + 2 * h14 + 2 * h15 + 2 * h16 + 1 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 436 would falsify these necessary sign disjuncts. -/
theorem conflict436 (x : Fin 35 → ℝ)
    (h0 : form1045 x < 0)
    (h1 : 0 < form1028 x)
    (h2 : form1024 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form629 x)
    (h8 : 0 < form620 x)
    (h9 : 0 < form615 x)
    (h10 : 0 < form522 x)
    (h11 : 0 < form519 x)
    (h12 : 0 < form510 x)
    (h13 : 0 < form504 x)
    (h14 : 0 < form318 x)
    (h15 : form116 x < 0)
    (h16 : 0 ≤ form1066 x)
    (h17 : form1196 x ≤ 0)
    (h18 : form1340 x ≤ 0)
    : False := by
  unfold form1045 form1028 form1024 form731 form729 form719 form717 form629 form620 form615 form522 form519 form510 form504 form318 form116 form1066 form1196 form1340 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 4 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 2 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 2 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 437 would falsify these necessary sign disjuncts. -/
theorem conflict437 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : form883 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form629 x)
    (h7 : 0 < form522 x)
    (h8 : form470 x < 0)
    (h9 : 0 < form429 x)
    (h10 : 0 < form246 x)
    (h11 : 0 < form179 x)
    (h12 : 0 < form133 x)
    (h13 : form116 x < 0)
    (h14 : form793 x ≤ 0)
    (h15 : 0 ≤ form1065 x)
    (h16 : form1244 x ≤ 0)
    (h17 : 0 ≤ form1551 x)
    (h18 : form1604 x ≤ 0)
    : False := by
  unfold form1013 form883 form731 form729 form719 form717 form629 form522 form470 form429 form246 form179 form133 form116 form793 form1065 form1244 form1551 form1604 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 6 * h1 + 1 * h2 + 1 * h3 + 3 * h4 + 1 * h5 + 4 * h6 + 2 * h7 + 4 * h8 + 8 * h9 + 2 * h10 + 2 * h11 + 1 * h12 + 2 * h13 + 2 * h14 + 3 * h15 + 1 * h16 + 3 * h17 + 4 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 438 would falsify these necessary sign disjuncts. -/
theorem conflict438 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form629 x)
    (h5 : 0 < form624 x)
    (h6 : 0 < form620 x)
    (h7 : 0 < form615 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form510 x)
    (h10 : form470 x < 0)
    (h11 : 0 < form465 x)
    (h12 : 0 < form429 x)
    (h13 : 0 < form133 x)
    (h14 : form78 x < 0)
    (h15 : form1028 x ≤ 0)
    (h16 : form1196 x ≤ 0)
    (h17 : 0 ≤ form1480 x)
    (h18 : form1580 x ≤ 0)
    : False := by
  unfold form1013 form731 form729 form717 form629 form624 form620 form615 form522 form510 form470 form465 form429 form133 form78 form1028 form1196 form1480 form1580 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 2 * h6 + 2 * h7 + 2 * h8 + 2 * h9 + 3 * h10 + 1 * h11 + 4 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 439 would falsify these necessary sign disjuncts. -/
theorem conflict439 (x : Fin 35 → ℝ)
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
    (h12 : 0 < form179 x)
    (h13 : 0 < form133 x)
    (h14 : form116 x < 0)
    (h15 : form80 x < 0)
    (h16 : form78 x < 0)
    (h17 : 0 < form62 x)
    (h18 : form1318 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form629 form624 form522 form519 form470 form465 form429 form180 form179 form133 form116 form80 form78 form62 form1318 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 2 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 440 would falsify these necessary sign disjuncts. -/
theorem conflict440 (x : Fin 35 → ℝ)
    (h0 : form1736 x < 0)
    (h1 : form1735 x < 0)
    (h2 : form1734 x < 0)
    (h3 : form928 x < 0)
    (h4 : 0 < form717 x)
    (h5 : 0 < form624 x)
    (h6 : 0 < form620 x)
    (h7 : 0 < form615 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form515 x)
    (h10 : 0 < form510 x)
    (h11 : 0 < form465 x)
    (h12 : 0 < form429 x)
    (h13 : form180 x < 0)
    (h14 : 0 ≤ form1028 x)
    (h15 : form1084 x ≤ 0)
    (h16 : form1196 x ≤ 0)
    (h17 : form1340 x ≤ 0)
    (h18 : 0 ≤ form1480 x)
    (h19 : 0 ≤ form1732 x)
    : False := by
  unfold form1736 form1735 form1734 form928 form717 form624 form620 form615 form522 form515 form510 form465 form429 form180 form1028 form1084 form1196 form1340 form1480 form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 4 * h6 + 4 * h7 + 3 * h8 + 1 * h9 + 4 * h10 + 2 * h11 + 1 * h12 + 4 * h13 + 2 * h14 + 1 * h15 + 6 * h16 + 1 * h17 + 1 * h18 + 4 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 441 would falsify these necessary sign disjuncts. -/
theorem conflict441 (x : Fin 35 → ℝ)
    (h0 : form1736 x < 0)
    (h1 : form1735 x < 0)
    (h2 : form1734 x < 0)
    (h3 : 0 < form717 x)
    (h4 : 0 < form624 x)
    (h5 : 0 < form620 x)
    (h6 : 0 < form615 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form510 x)
    (h10 : 0 < form465 x)
    (h11 : 0 < form429 x)
    (h12 : form180 x < 0)
    (h13 : form928 x ≤ 0)
    (h14 : 0 ≤ form1028 x)
    (h15 : form1084 x ≤ 0)
    (h16 : form1196 x ≤ 0)
    (h17 : form1340 x ≤ 0)
    (h18 : 0 ≤ form1480 x)
    (h19 : 0 ≤ form1732 x)
    : False := by
  unfold form1736 form1735 form1734 form717 form624 form620 form615 form522 form515 form510 form465 form429 form180 form928 form1028 form1084 form1196 form1340 form1480 form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 4 * h5 + 4 * h6 + 3 * h7 + 1 * h8 + 4 * h9 + 2 * h10 + 1 * h11 + 4 * h12 + 1 * h13 + 2 * h14 + 1 * h15 + 6 * h16 + 1 * h17 + 1 * h18 + 4 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 442 would falsify these necessary sign disjuncts. -/
theorem conflict442 (x : Fin 35 → ℝ)
    (h0 : form1736 x < 0)
    (h1 : 0 < form1732 x)
    (h2 : 0 < form867 x)
    (h3 : form824 x < 0)
    (h4 : 0 < form717 x)
    (h5 : 0 < form620 x)
    (h6 : 0 < form615 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form510 x)
    (h10 : 0 < form429 x)
    (h11 : form180 x < 0)
    (h12 : 0 ≤ form1028 x)
    (h13 : form1084 x ≤ 0)
    (h14 : form1148 x ≤ 0)
    (h15 : form1196 x ≤ 0)
    (h16 : 0 ≤ form1372 x)
    (h17 : 0 ≤ form1504 x)
    (h18 : form1604 x ≤ 0)
    (h19 : form1733 x ≤ 0)
    : False := by
  unfold form1736 form1732 form867 form824 form717 form620 form615 form522 form515 form510 form429 form180 form1028 form1084 form1148 form1196 form1372 form1504 form1604 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 3 * h1 + 2 * h2 + 4 * h3 + 2 * h4 + 2 * h5 + 2 * h6 + 4 * h7 + 2 * h8 + 2 * h9 + 3 * h10 + 3 * h11 + 3 * h12 + 1 * h13 + 1 * h14 + 5 * h15 + 4 * h16 + 2 * h17 + 2 * h18 + 1 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 443 would falsify these necessary sign disjuncts. -/
theorem conflict443 (x : Fin 35 → ℝ)
    (h0 : 0 < form1612 x)
    (h1 : 0 < form1029 x)
    (h2 : form883 x < 0)
    (h3 : form824 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form719 x)
    (h7 : 0 < form717 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form510 x)
    (h10 : 0 < form465 x)
    (h11 : 0 < form429 x)
    (h12 : 0 < form246 x)
    (h13 : form180 x < 0)
    (h14 : 0 < form133 x)
    (h15 : 0 ≤ form1065 x)
    (h16 : 0 ≤ form1066 x)
    (h17 : form1108 x ≤ 0)
    (h18 : 0 ≤ form1128 x)
    (h19 : form1604 x ≤ 0)
    : False := by
  unfold form1612 form1029 form883 form824 form731 form729 form719 form717 form522 form510 form465 form429 form246 form180 form133 form1065 form1066 form1108 form1128 form1604 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 3 * h1 + 2 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 4 * h8 + 3 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 2 * h13 + 1 * h14 + 2 * h15 + 1 * h16 + 3 * h17 + 1 * h18 + 3 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 444 would falsify these necessary sign disjuncts. -/
theorem conflict444 (x : Fin 35 → ℝ)
    (h0 : form1221 x < 0)
    (h1 : 0 < form1066 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form624 x)
    (h7 : 0 < form620 x)
    (h8 : 0 < form615 x)
    (h9 : 0 < form519 x)
    (h10 : 0 < form510 x)
    (h11 : 0 < form504 x)
    (h12 : 0 < form429 x)
    (h13 : form404 x < 0)
    (h14 : 0 < form246 x)
    (h15 : 0 < form133 x)
    (h16 : form116 x < 0)
    (h17 : 0 ≤ form1065 x)
    (h18 : form1340 x ≤ 0)
    (h19 : 0 ≤ form1551 x)
    : False := by
  unfold form1221 form1066 form731 form729 form719 form717 form624 form620 form615 form519 form510 form504 form429 form404 form246 form133 form116 form1065 form1340 form1551 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 3 * h16 + 1 * h17 + 1 * h18 + 1 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 445 would falsify these necessary sign disjuncts. -/
theorem conflict445 (x : Fin 35 → ℝ)
    (h0 : form1214 x < 0)
    (h1 : 0 < form1066 x)
    (h2 : 0 < form1029 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form624 x)
    (h7 : 0 < form620 x)
    (h8 : 0 < form510 x)
    (h9 : 0 < form429 x)
    (h10 : form404 x < 0)
    (h11 : 0 < form246 x)
    (h12 : 0 < form133 x)
    (h13 : form116 x < 0)
    (h14 : 0 < form62 x)
    (h15 : 0 ≤ form978 x)
    (h16 : form1028 x ≤ 0)
    (h17 : 0 ≤ form1065 x)
    (h18 : form1340 x ≤ 0)
    (h19 : 0 ≤ form1551 x)
    : False := by
  unfold form1214 form1066 form1029 form731 form729 form719 form624 form620 form510 form429 form404 form246 form133 form116 form62 form978 form1028 form1065 form1340 form1551 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 4 * h13 + 2 * h14 + 1 * h15 + 2 * h16 + 1 * h17 + 1 * h18 + 1 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 446 would falsify these necessary sign disjuncts. -/
theorem conflict446 (x : Fin 35 → ℝ)
    (h0 : 0 < form1133 x)
    (h1 : form1077 x < 0)
    (h2 : 0 < form1029 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form624 x)
    (h7 : 0 < form620 x)
    (h8 : 0 < form615 x)
    (h9 : 0 < form510 x)
    (h10 : 0 < form504 x)
    (h11 : 0 < form465 x)
    (h12 : 0 < form429 x)
    (h13 : form180 x < 0)
    (h14 : 0 < form133 x)
    (h15 : form116 x < 0)
    (h16 : 0 ≤ form978 x)
    (h17 : 0 ≤ form1066 x)
    (h18 : form1196 x ≤ 0)
    (h19 : form1604 x ≤ 0)
    : False := by
  unfold form1133 form1077 form1029 form731 form729 form719 form624 form620 form615 form510 form504 form465 form429 form180 form133 form116 form978 form1066 form1196 form1604 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 4 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 2 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 2 * h18 + 1 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 447 would falsify these necessary sign disjuncts. -/
theorem conflict447 (x : Fin 35 → ℝ)
    (h0 : 0 < form1128 x)
    (h1 : 0 < form1044 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form629 x)
    (h6 : 0 < form624 x)
    (h7 : 0 < form620 x)
    (h8 : 0 < form615 x)
    (h9 : 0 < form519 x)
    (h10 : 0 < form510 x)
    (h11 : form470 x < 0)
    (h12 : 0 < form465 x)
    (h13 : 0 < form429 x)
    (h14 : 0 < form133 x)
    (h15 : 0 < form62 x)
    (h16 : form1066 x ≤ 0)
    (h17 : form1076 x ≤ 0)
    (h18 : 0 ≤ form1124 x)
    (h19 : form1340 x ≤ 0)
    : False := by
  unfold form1128 form1044 form731 form729 form717 form629 form624 form620 form615 form519 form510 form470 form465 form429 form133 form62 form1066 form1076 form1124 form1340 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 2 * h6 + 2 * h7 + 2 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 2 * h13 + 1 * h14 + 2 * h15 + 1 * h16 + 2 * h17 + 1 * h18 + 1 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 448 would falsify these necessary sign disjuncts. -/
theorem conflict448 (x : Fin 35 → ℝ)
    (h0 : form1116 x < 0)
    (h1 : 0 < form1029 x)
    (h2 : form1024 x < 0)
    (h3 : form883 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form719 x)
    (h7 : 0 < form717 x)
    (h8 : 0 < form629 x)
    (h9 : 0 < form522 x)
    (h10 : 0 < form510 x)
    (h11 : 0 < form133 x)
    (h12 : form116 x < 0)
    (h13 : form1028 x ≤ 0)
    (h14 : 0 ≤ form1066 x)
    (h15 : form1196 x ≤ 0)
    (h16 : 0 ≤ form1216 x)
    (h17 : form1340 x ≤ 0)
    (h18 : 0 ≤ form1551 x)
    (h19 : form1604 x ≤ 0)
    : False := by
  unfold form1116 form1029 form1024 form883 form731 form729 form719 form717 form629 form522 form510 form133 form116 form1028 form1066 form1196 form1216 form1340 form1551 form1604 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 4 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 1 * h18 + 1 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 449 would falsify these necessary sign disjuncts. -/
theorem conflict449 (x : Fin 35 → ℝ)
    (h0 : form1116 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form624 x)
    (h3 : 0 < form620 x)
    (h4 : 0 < form615 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form510 x)
    (h8 : 0 < form465 x)
    (h9 : 0 < form429 x)
    (h10 : form180 x < 0)
    (h11 : 0 < form179 x)
    (h12 : 0 < form133 x)
    (h13 : form80 x < 0)
    (h14 : 0 < form20 x)
    (h15 : 0 < form15 x)
    (h16 : 0 < form6 x)
    (h17 : form1196 x ≤ 0)
    (h18 : 0 ≤ form1330 x)
    (h19 : form1580 x ≤ 0)
    : False := by
  unfold form1116 form719 form624 form620 form615 form522 form515 form510 form465 form429 form180 form179 form133 form80 form20 form15 form6 form1196 form1330 form1580 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 3 * h1 + 1 * h2 + 3 * h3 + 3 * h4 + 4 * h5 + 1 * h6 + 3 * h7 + 1 * h8 + 3 * h9 + 4 * h10 + 2 * h11 + 3 * h12 + 6 * h13 + 4 * h14 + 4 * h15 + 2 * h16 + 5 * h17 + 3 * h18 + 3 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 450 would falsify these necessary sign disjuncts. -/
theorem conflict450 (x : Fin 35 → ℝ)
    (h0 : 0 < form1066 x)
    (h1 : form879 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form629 x)
    (h6 : 0 < form429 x)
    (h7 : 0 < form133 x)
    (h8 : form116 x < 0)
    (h9 : 0 < form62 x)
    (h10 : form793 x ≤ 0)
    (h11 : 0 ≤ form978 x)
    (h12 : 0 ≤ form981 x)
    (h13 : form1005 x ≤ 0)
    (h14 : form1044 x ≤ 0)
    (h15 : 0 ≤ form1065 x)
    (h16 : 0 ≤ form1340 x)
    (h17 : 0 ≤ form1551 x)
    (h18 : form1604 x ≤ 0)
    (h19 : form1734 x ≤ 0)
    : False := by
  unfold form1066 form879 form731 form729 form719 form629 form429 form133 form116 form62 form793 form978 form981 form1005 form1044 form1065 form1340 form1551 form1604 form1734 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 2 * h3 + 2 * h4 + 4 * h5 + 1 * h6 + 2 * h7 + 2 * h8 + 1 * h9 + 4 * h10 + 1 * h11 + 1 * h12 + 2 * h13 + 2 * h14 + 1 * h15 + 1 * h16 + 2 * h17 + 1 * h18 + 3 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 451 would falsify these necessary sign disjuncts. -/
theorem conflict451 (x : Fin 35 → ℝ)
    (h0 : 0 < form1029 x)
    (h1 : 0 < form1013 x)
    (h2 : form883 x < 0)
    (h3 : 0 < form522 x)
    (h4 : 0 < form510 x)
    (h5 : form470 x < 0)
    (h6 : 0 < form465 x)
    (h7 : 0 < form429 x)
    (h8 : form180 x < 0)
    (h9 : 0 < form133 x)
    (h10 : form116 x < 0)
    (h11 : 0 < form62 x)
    (h12 : form1028 x ≤ 0)
    (h13 : form1084 x ≤ 0)
    (h14 : 0 ≤ form1124 x)
    (h15 : form1340 x ≤ 0)
    (h16 : form1378 x ≤ 0)
    (h17 : 0 ≤ form1551 x)
    (h18 : 0 ≤ form1578 x)
    (h19 : 0 ≤ form1604 x)
    : False := by
  unfold form1029 form1013 form883 form522 form510 form470 form465 form429 form180 form133 form116 form62 form1028 form1084 form1124 form1340 form1378 form1551 form1578 form1604 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 3 * h0 + 4 * h1 + 4 * h2 + 3 * h3 + 3 * h4 + 5 * h5 + 2 * h6 + 3 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 3 * h11 + 3 * h12 + 1 * h13 + 1 * h14 + 3 * h15 + 1 * h16 + 1 * h17 + 1 * h18 + 1 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 452 would falsify these necessary sign disjuncts. -/
theorem conflict452 (x : Fin 35 → ℝ)
    (h0 : 0 < form1029 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form624 x)
    (h6 : 0 < form620 x)
    (h7 : 0 < form615 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form510 x)
    (h10 : form470 x < 0)
    (h11 : 0 < form465 x)
    (h12 : 0 < form429 x)
    (h13 : form180 x < 0)
    (h14 : form1028 x ≤ 0)
    (h15 : form1196 x ≤ 0)
    (h16 : form1340 x ≤ 0)
    (h17 : form1372 x ≤ 0)
    (h18 : form1401 x ≤ 0)
    (h19 : 0 ≤ form1727 x)
    : False := by
  unfold form1029 form731 form729 form719 form717 form624 form620 form615 form522 form510 form470 form465 form429 form180 form1028 form1196 form1340 form1372 form1401 form1727 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 3 * h5 + 2 * h6 + 2 * h7 + 3 * h8 + 4 * h9 + 2 * h10 + 2 * h11 + 3 * h12 + 2 * h13 + 2 * h14 + 2 * h15 + 1 * h16 + 1 * h17 + 1 * h18 + 1 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 453 would falsify these necessary sign disjuncts. -/
theorem conflict453 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form629 x)
    (h2 : 0 < form624 x)
    (h3 : 0 < form620 x)
    (h4 : 0 < form615 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form519 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form510 x)
    (h9 : form470 x < 0)
    (h10 : 0 < form465 x)
    (h11 : 0 < form429 x)
    (h12 : form180 x < 0)
    (h13 : 0 < form179 x)
    (h14 : 0 < form133 x)
    (h15 : form80 x < 0)
    (h16 : 0 < form62 x)
    (h17 : form1044 x ≤ 0)
    (h18 : 0 ≤ form1330 x)
    (h19 : form1332 x ≤ 0)
    : False := by
  unfold form719 form629 form624 form620 form615 form522 form519 form515 form510 form470 form465 form429 form180 form179 form133 form80 form62 form1044 form1330 form1332 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 3 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 2 * h11 + 3 * h12 + 1 * h13 + 1 * h14 + 2 * h15 + 4 * h16 + 1 * h17 + 1 * h18 + 1 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 454 would falsify these necessary sign disjuncts. -/
theorem conflict454 (x : Fin 35 → ℝ)
    (h0 : form1736 x < 0)
    (h1 : form1734 x < 0)
    (h2 : 0 < form1732 x)
    (h3 : 0 < form867 x)
    (h4 : form824 x < 0)
    (h5 : 0 < form717 x)
    (h6 : 0 < form620 x)
    (h7 : 0 < form615 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form515 x)
    (h10 : 0 < form510 x)
    (h11 : 0 < form429 x)
    (h12 : form180 x < 0)
    (h13 : 0 ≤ form1028 x)
    (h14 : form1084 x ≤ 0)
    (h15 : form1140 x ≤ 0)
    (h16 : form1196 x ≤ 0)
    (h17 : 0 ≤ form1372 x)
    (h18 : 0 ≤ form1504 x)
    (h19 : form1604 x ≤ 0)
    (h20 : form1733 x ≤ 0)
    : False := by
  unfold form1736 form1734 form1732 form867 form824 form717 form620 form615 form522 form515 form510 form429 form180 form1028 form1084 form1140 form1196 form1372 form1504 form1604 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 1 * h1 + 7 * h2 + 6 * h3 + 8 * h4 + 4 * h5 + 5 * h6 + 5 * h7 + 8 * h8 + 4 * h9 + 5 * h10 + 6 * h11 + 7 * h12 + 7 * h13 + 3 * h14 + 1 * h15 + 11 * h16 + 8 * h17 + 4 * h18 + 4 * h19 + 2 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 455 would falsify these necessary sign disjuncts. -/
theorem conflict455 (x : Fin 35 → ℝ)
    (h0 : form1734 x < 0)
    (h1 : 0 < form1732 x)
    (h2 : form1401 x < 0)
    (h3 : form1116 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form629 x)
    (h8 : 0 < form620 x)
    (h9 : 0 < form615 x)
    (h10 : 0 < form522 x)
    (h11 : 0 < form515 x)
    (h12 : 0 < form510 x)
    (h13 : 0 < form429 x)
    (h14 : 0 < form246 x)
    (h15 : form180 x < 0)
    (h16 : form78 x < 0)
    (h17 : form1196 x ≤ 0)
    (h18 : 0 ≤ form1504 x)
    (h19 : form1580 x ≤ 0)
    (h20 : 0 ≤ form1733 x)
    : False := by
  unfold form1734 form1732 form1401 form1116 form731 form729 form717 form629 form620 form615 form522 form515 form510 form429 form246 form180 form78 form1196 form1504 form1580 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 3 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 4 * h7 + 4 * h8 + 4 * h9 + 2 * h10 + 2 * h11 + 4 * h12 + 4 * h13 + 1 * h14 + 4 * h15 + 1 * h16 + 4 * h17 + 2 * h18 + 1 * h19 + 1 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 456 would falsify these necessary sign disjuncts. -/
theorem conflict456 (x : Fin 35 → ℝ)
    (h0 : form1734 x < 0)
    (h1 : 0 < form1732 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form620 x)
    (h6 : 0 < form615 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form510 x)
    (h10 : 0 < form429 x)
    (h11 : form180 x < 0)
    (h12 : 0 ≤ form1028 x)
    (h13 : form1084 x ≤ 0)
    (h14 : 0 ≤ form1132 x)
    (h15 : form1196 x ≤ 0)
    (h16 : 0 ≤ form1372 x)
    (h17 : 0 ≤ form1504 x)
    (h18 : form1604 x ≤ 0)
    (h19 : form1649 x ≤ 0)
    (h20 : form1733 x ≤ 0)
    : False := by
  unfold form1734 form1732 form731 form729 form717 form620 form615 form522 form515 form510 form429 form180 form1028 form1084 form1132 form1196 form1372 form1504 form1604 form1649 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 3 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 3 * h15 + 1 * h16 + 1 * h17 + 1 * h18 + 1 * h19 + 1 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 457 would falsify these necessary sign disjuncts. -/
theorem conflict457 (x : Fin 35 → ℝ)
    (h0 : form1245 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form624 x)
    (h7 : 0 < form620 x)
    (h8 : 0 < form615 x)
    (h9 : 0 < form510 x)
    (h10 : 0 < form504 x)
    (h11 : form470 x < 0)
    (h12 : 0 < form429 x)
    (h13 : 0 < form246 x)
    (h14 : 0 < form179 x)
    (h15 : 0 < form175 x)
    (h16 : 0 < form133 x)
    (h17 : form116 x < 0)
    (h18 : form1028 x ≤ 0)
    (h19 : 0 ≤ form1124 x)
    (h20 : form1340 x ≤ 0)
    : False := by
  unfold form1245 form1013 form731 form729 form719 form717 form624 form620 form615 form510 form504 form470 form429 form246 form179 form175 form133 form116 form1028 form1124 form1340 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 2 * h11 + 3 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 2 * h17 + 1 * h18 + 2 * h19 + 1 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 458 would falsify these necessary sign disjuncts. -/
theorem conflict458 (x : Fin 35 → ℝ)
    (h0 : form1221 x < 0)
    (h1 : 0 < form1066 x)
    (h2 : 0 < form1029 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form624 x)
    (h7 : 0 < form620 x)
    (h8 : 0 < form615 x)
    (h9 : 0 < form510 x)
    (h10 : 0 < form504 x)
    (h11 : 0 < form429 x)
    (h12 : form404 x < 0)
    (h13 : 0 < form246 x)
    (h14 : 0 < form133 x)
    (h15 : form116 x < 0)
    (h16 : 0 ≤ form978 x)
    (h17 : form1028 x ≤ 0)
    (h18 : 0 ≤ form1065 x)
    (h19 : form1340 x ≤ 0)
    (h20 : 0 ≤ form1551 x)
    : False := by
  unfold form1221 form1066 form1029 form731 form729 form719 form624 form620 form615 form510 form504 form429 form404 form246 form133 form116 form978 form1028 form1065 form1340 form1551 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 4 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 4 * h15 + 1 * h16 + 2 * h17 + 1 * h18 + 1 * h19 + 1 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 459 would falsify these necessary sign disjuncts. -/
theorem conflict459 (x : Fin 35 → ℝ)
    (h0 : 0 < form1158 x)
    (h1 : 0 < form1029 x)
    (h2 : 0 < form943 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form629 x)
    (h7 : 0 < form510 x)
    (h8 : 0 < form465 x)
    (h9 : 0 < form133 x)
    (h10 : form116 x < 0)
    (h11 : 0 < form62 x)
    (h12 : form793 x ≤ 0)
    (h13 : 0 ≤ form978 x)
    (h14 : 0 ≤ form1066 x)
    (h15 : form1076 x ≤ 0)
    (h16 : form1236 x ≤ 0)
    (h17 : 0 ≤ form1330 x)
    (h18 : 0 ≤ form1340 x)
    (h19 : form1480 x ≤ 0)
    (h20 : form1604 x ≤ 0)
    : False := by
  unfold form1158 form1029 form943 form731 form729 form719 form629 form510 form465 form133 form116 form62 form793 form978 form1066 form1076 form1236 form1330 form1340 form1480 form1604 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 2 * h2 + 3 * h3 + 3 * h4 + 5 * h5 + 5 * h6 + 2 * h7 + 4 * h8 + 4 * h9 + 3 * h10 + 3 * h11 + 8 * h12 + 3 * h13 + 6 * h14 + 2 * h15 + 2 * h16 + 1 * h17 + 3 * h18 + 1 * h19 + 6 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 460 would falsify these necessary sign disjuncts. -/
theorem conflict460 (x : Fin 35 → ℝ)
    (h0 : 0 < form1066 x)
    (h1 : form1046 x < 0)
    (h2 : form995 x < 0)
    (h3 : form879 x < 0)
    (h4 : 0 < form719 x)
    (h5 : 0 < form629 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form510 x)
    (h8 : 0 < form429 x)
    (h9 : form404 x < 0)
    (h10 : 0 < form179 x)
    (h11 : 0 < form133 x)
    (h12 : form116 x < 0)
    (h13 : 0 < form62 x)
    (h14 : form1044 x ≤ 0)
    (h15 : 0 ≤ form1065 x)
    (h16 : 0 ≤ form1330 x)
    (h17 : 0 ≤ form1340 x)
    (h18 : 0 ≤ form1527 x)
    (h19 : form1604 x ≤ 0)
    (h20 : form1652 x ≤ 0)
    : False := by
  unfold form1066 form1046 form995 form879 form719 form629 form522 form510 form429 form404 form179 form133 form116 form62 form1044 form1065 form1330 form1340 form1527 form1604 form1652 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 4 * h1 + 4 * h2 + 4 * h3 + 5 * h4 + 10 * h5 + 2 * h6 + 4 * h7 + 5 * h8 + 9 * h9 + 1 * h10 + 6 * h11 + 8 * h12 + 8 * h13 + 1 * h14 + 3 * h15 + 6 * h16 + 9 * h17 + 8 * h18 + 5 * h19 + 1 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 461 would falsify these necessary sign disjuncts. -/
theorem conflict461 (x : Fin 35 → ℝ)
    (h0 : 0 < form1066 x)
    (h1 : form934 x < 0)
    (h2 : form879 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form629 x)
    (h7 : 0 < form179 x)
    (h8 : 0 < form133 x)
    (h9 : form116 x < 0)
    (h10 : 0 < form62 x)
    (h11 : form793 x ≤ 0)
    (h12 : 0 ≤ form978 x)
    (h13 : form1005 x ≤ 0)
    (h14 : form1044 x ≤ 0)
    (h15 : 0 ≤ form1065 x)
    (h16 : 0 ≤ form1306 x)
    (h17 : 0 ≤ form1340 x)
    (h18 : 0 ≤ form1551 x)
    (h19 : form1604 x ≤ 0)
    (h20 : form1734 x ≤ 0)
    : False := by
  unfold form1066 form934 form879 form731 form729 form719 form629 form179 form133 form116 form62 form793 form978 form1005 form1044 form1065 form1306 form1340 form1551 form1604 form1734 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 3 * h6 + 1 * h7 + 2 * h8 + 2 * h9 + 1 * h10 + 4 * h11 + 1 * h12 + 2 * h13 + 2 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 2 * h18 + 1 * h19 + 2 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 462 would falsify these necessary sign disjuncts. -/
theorem conflict462 (x : Fin 35 → ℝ)
    (h0 : 0 < form1066 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form629 x)
    (h6 : 0 < form624 x)
    (h7 : 0 < form620 x)
    (h8 : 0 < form615 x)
    (h9 : 0 < form519 x)
    (h10 : 0 < form510 x)
    (h11 : 0 < form429 x)
    (h12 : form404 x < 0)
    (h13 : 0 < form246 x)
    (h14 : 0 < form133 x)
    (h15 : form116 x < 0)
    (h16 : 0 < form62 x)
    (h17 : 0 ≤ form1065 x)
    (h18 : form1212 x ≤ 0)
    (h19 : form1340 x ≤ 0)
    (h20 : 0 ≤ form1551 x)
    : False := by
  unfold form1066 form731 form729 form719 form717 form629 form624 form620 form615 form519 form510 form429 form404 form246 form133 form116 form62 form1065 form1212 form1340 form1551 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 3 * h15 + 2 * h16 + 1 * h17 + 1 * h18 + 1 * h19 + 1 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 463 would falsify these necessary sign disjuncts. -/
theorem conflict463 (x : Fin 35 → ℝ)
    (h0 : form1046 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : form883 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form629 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form510 x)
    (h10 : form470 x < 0)
    (h11 : 0 < form429 x)
    (h12 : 0 < form246 x)
    (h13 : 0 < form179 x)
    (h14 : form116 x < 0)
    (h15 : form793 x ≤ 0)
    (h16 : 0 ≤ form1065 x)
    (h17 : 0 ≤ form1208 x)
    (h18 : 0 ≤ form1340 x)
    (h19 : 0 ≤ form1551 x)
    (h20 : form1604 x ≤ 0)
    : False := by
  unfold form1046 form1013 form883 form731 form729 form719 form717 form629 form522 form510 form470 form429 form246 form179 form116 form793 form1065 form1208 form1340 form1551 form1604 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 4 * h1 + 18 * h2 + 1 * h3 + 1 * h4 + 8 * h5 + 1 * h6 + 14 * h7 + 7 * h8 + 1 * h9 + 12 * h10 + 25 * h11 + 6 * h12 + 7 * h13 + 4 * h14 + 8 * h15 + 7 * h16 + 1 * h17 + 2 * h18 + 8 * h19 + 13 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 464 would falsify these necessary sign disjuncts. -/
theorem conflict464 (x : Fin 35 → ℝ)
    (h0 : form1046 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : form883 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form629 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form510 x)
    (h10 : form470 x < 0)
    (h11 : 0 < form429 x)
    (h12 : 0 < form246 x)
    (h13 : 0 < form179 x)
    (h14 : form116 x < 0)
    (h15 : form793 x ≤ 0)
    (h16 : 0 ≤ form1065 x)
    (h17 : 0 ≤ form1340 x)
    (h18 : 0 ≤ form1551 x)
    (h19 : 0 ≤ form1586 x)
    (h20 : form1604 x ≤ 0)
    : False := by
  unfold form1046 form1013 form883 form731 form729 form719 form717 form629 form522 form510 form470 form429 form246 form179 form116 form793 form1065 form1340 form1551 form1586 form1604 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 4 * h1 + 20 * h2 + 1 * h3 + 1 * h4 + 9 * h5 + 1 * h6 + 15 * h7 + 8 * h8 + 1 * h9 + 13 * h10 + 27 * h11 + 7 * h12 + 9 * h13 + 5 * h14 + 10 * h15 + 8 * h16 + 2 * h17 + 9 * h18 + 1 * h19 + 14 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 465 would falsify these necessary sign disjuncts. -/
theorem conflict465 (x : Fin 35 → ℝ)
    (h0 : form1046 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : form883 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form629 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form510 x)
    (h10 : form470 x < 0)
    (h11 : 0 < form429 x)
    (h12 : 0 < form246 x)
    (h13 : 0 < form179 x)
    (h14 : form116 x < 0)
    (h15 : form793 x ≤ 0)
    (h16 : 0 ≤ form1065 x)
    (h17 : 0 ≤ form1340 x)
    (h18 : 0 ≤ form1551 x)
    (h19 : form1604 x ≤ 0)
    (h20 : 0 ≤ form1657 x)
    : False := by
  unfold form1046 form1013 form883 form731 form729 form719 form717 form629 form522 form510 form470 form429 form246 form179 form116 form793 form1065 form1340 form1551 form1604 form1657 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 6 * h1 + 18 * h2 + 1 * h3 + 1 * h4 + 8 * h5 + 1 * h6 + 14 * h7 + 8 * h8 + 1 * h9 + 13 * h10 + 26 * h11 + 6 * h12 + 7 * h13 + 4 * h14 + 8 * h15 + 7 * h16 + 2 * h17 + 8 * h18 + 13 * h19 + 1 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 466 would falsify these necessary sign disjuncts. -/
theorem conflict466 (x : Fin 35 → ℝ)
    (h0 : 0 < form1029 x)
    (h1 : form883 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form510 x)
    (h8 : form470 x < 0)
    (h9 : 0 < form429 x)
    (h10 : 0 < form246 x)
    (h11 : 0 < form179 x)
    (h12 : 0 < form133 x)
    (h13 : form116 x < 0)
    (h14 : form793 x ≤ 0)
    (h15 : form1028 x ≤ 0)
    (h16 : 0 ≤ form1065 x)
    (h17 : form1108 x ≤ 0)
    (h18 : form1340 x ≤ 0)
    (h19 : 0 ≤ form1551 x)
    (h20 : form1604 x ≤ 0)
    : False := by
  unfold form1029 form883 form731 form729 form719 form717 form522 form510 form470 form429 form246 form179 form133 form116 form793 form1028 form1065 form1108 form1340 form1551 form1604 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 6 * h1 + 1 * h2 + 1 * h3 + 3 * h4 + 1 * h5 + 2 * h6 + 4 * h7 + 2 * h8 + 3 * h9 + 2 * h10 + 2 * h11 + 1 * h12 + 5 * h13 + 2 * h14 + 3 * h15 + 3 * h16 + 1 * h17 + 3 * h18 + 3 * h19 + 1 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 467 would falsify these necessary sign disjuncts. -/
theorem conflict467 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : form883 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form629 x)
    (h7 : 0 < form522 x)
    (h8 : form470 x < 0)
    (h9 : 0 < form429 x)
    (h10 : 0 < form246 x)
    (h11 : 0 < form179 x)
    (h12 : 0 < form133 x)
    (h13 : form116 x < 0)
    (h14 : form793 x ≤ 0)
    (h15 : form1044 x ≤ 0)
    (h16 : 0 ≤ form1065 x)
    (h17 : 0 ≤ form1108 x)
    (h18 : form1220 x ≤ 0)
    (h19 : 0 ≤ form1551 x)
    (h20 : form1604 x ≤ 0)
    : False := by
  unfold form1013 form883 form731 form729 form719 form717 form629 form522 form470 form429 form246 form179 form133 form116 form793 form1044 form1065 form1108 form1220 form1551 form1604 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 8 * h1 + 1 * h2 + 1 * h3 + 4 * h4 + 1 * h5 + 5 * h6 + 3 * h7 + 5 * h8 + 10 * h9 + 3 * h10 + 4 * h11 + 1 * h12 + 3 * h13 + 4 * h14 + 1 * h15 + 4 * h16 + 1 * h17 + 1 * h18 + 4 * h19 + 5 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 468 would falsify these necessary sign disjuncts. -/
theorem conflict468 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form629 x)
    (h6 : 0 < form624 x)
    (h7 : 0 < form620 x)
    (h8 : 0 < form615 x)
    (h9 : 0 < form510 x)
    (h10 : form470 x < 0)
    (h11 : 0 < form429 x)
    (h12 : 0 < form246 x)
    (h13 : 0 < form179 x)
    (h14 : 0 < form175 x)
    (h15 : form116 x < 0)
    (h16 : 0 < form62 x)
    (h17 : form1028 x ≤ 0)
    (h18 : form1098 x ≤ 0)
    (h19 : 0 ≤ form1124 x)
    (h20 : form1340 x ≤ 0)
    : False := by
  unfold form1013 form731 form729 form719 form717 form629 form624 form620 form615 form510 form470 form429 form246 form179 form175 form116 form62 form1028 form1098 form1124 form1340 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 3 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 2 * h15 + 1 * h16 + 1 * h17 + 1 * h18 + 2 * h19 + 1 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 469 would falsify these necessary sign disjuncts. -/
theorem conflict469 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form629 x)
    (h6 : 0 < form624 x)
    (h7 : 0 < form620 x)
    (h8 : 0 < form615 x)
    (h9 : 0 < form510 x)
    (h10 : form470 x < 0)
    (h11 : 0 < form429 x)
    (h12 : 0 < form246 x)
    (h13 : 0 < form175 x)
    (h14 : 0 < form133 x)
    (h15 : form116 x < 0)
    (h16 : 0 < form62 x)
    (h17 : form1028 x ≤ 0)
    (h18 : 0 ≤ form1124 x)
    (h19 : form1164 x ≤ 0)
    (h20 : form1340 x ≤ 0)
    : False := by
  unfold form1013 form731 form729 form719 form717 form629 form624 form620 form615 form510 form470 form429 form246 form175 form133 form116 form62 form1028 form1124 form1164 form1340 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 2 * h7 + 2 * h8 + 2 * h9 + 2 * h10 + 4 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 2 * h15 + 1 * h16 + 1 * h17 + 2 * h18 + 1 * h19 + 1 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 470 would falsify these necessary sign disjuncts. -/
theorem conflict470 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form629 x)
    (h6 : 0 < form624 x)
    (h7 : 0 < form620 x)
    (h8 : 0 < form615 x)
    (h9 : 0 < form510 x)
    (h10 : form470 x < 0)
    (h11 : 0 < form429 x)
    (h12 : 0 < form246 x)
    (h13 : 0 < form175 x)
    (h14 : 0 < form133 x)
    (h15 : form116 x < 0)
    (h16 : 0 < form62 x)
    (h17 : form1028 x ≤ 0)
    (h18 : 0 ≤ form1124 x)
    (h19 : form1172 x ≤ 0)
    (h20 : form1340 x ≤ 0)
    : False := by
  unfold form1013 form731 form729 form719 form717 form629 form624 form620 form615 form510 form470 form429 form246 form175 form133 form116 form62 form1028 form1124 form1172 form1340 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 3 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 2 * h15 + 1 * h16 + 1 * h17 + 2 * h18 + 1 * h19 + 1 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 471 would falsify these necessary sign disjuncts. -/
theorem conflict471 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form629 x)
    (h5 : 0 < form624 x)
    (h6 : 0 < form620 x)
    (h7 : 0 < form615 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form519 x)
    (h10 : 0 < form510 x)
    (h11 : form470 x < 0)
    (h12 : 0 < form465 x)
    (h13 : 0 < form429 x)
    (h14 : form180 x < 0)
    (h15 : 0 < form133 x)
    (h16 : form116 x < 0)
    (h17 : 0 < form62 x)
    (h18 : form1340 x ≤ 0)
    (h19 : form1364 x ≤ 0)
    (h20 : 0 ≤ form1551 x)
    : False := by
  unfold form731 form729 form719 form717 form629 form624 form620 form615 form522 form519 form510 form470 form465 form429 form180 form133 form116 form62 form1340 form1364 form1551 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 2 * h17 + 1 * h18 + 1 * h19 + 1 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 472 would falsify these necessary sign disjuncts. -/
theorem conflict472 (x : Fin 35 → ℝ)
    (h0 : form1735 x < 0)
    (h1 : form1734 x < 0)
    (h2 : 0 < form1479 x)
    (h3 : form1330 x < 0)
    (h4 : 0 < form980 x)
    (h5 : 0 < form731 x)
    (h6 : 0 < form729 x)
    (h7 : 0 < form717 x)
    (h8 : 0 < form629 x)
    (h9 : 0 < form624 x)
    (h10 : 0 < form620 x)
    (h11 : 0 < form615 x)
    (h12 : 0 < form522 x)
    (h13 : 0 < form510 x)
    (h14 : 0 < form465 x)
    (h15 : form180 x < 0)
    (h16 : 0 ≤ form1028 x)
    (h17 : form1196 x ≤ 0)
    (h18 : form1340 x ≤ 0)
    (h19 : 0 ≤ form1480 x)
    (h20 : form1649 x ≤ 0)
    (h21 : 0 ≤ form1732 x)
    : False := by
  unfold form1735 form1734 form1479 form1330 form980 form731 form729 form717 form629 form624 form620 form615 form522 form510 form465 form180 form1028 form1196 form1340 form1480 form1649 form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 5 * h1 + 2 * h2 + 2 * h3 + 6 * h4 + 3 * h5 + 3 * h6 + 3 * h7 + 1 * h8 + 1 * h9 + 6 * h10 + 6 * h11 + 6 * h12 + 6 * h13 + 5 * h14 + 10 * h15 + 6 * h16 + 12 * h17 + 3 * h18 + 1 * h19 + 1 * h20 + 9 * h21
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 473 would falsify these necessary sign disjuncts. -/
theorem conflict473 (x : Fin 35 → ℝ)
    (h0 : form1734 x < 0)
    (h1 : 0 < form1732 x)
    (h2 : form1401 x < 0)
    (h3 : form1116 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form719 x)
    (h7 : 0 < form717 x)
    (h8 : 0 < form629 x)
    (h9 : 0 < form620 x)
    (h10 : 0 < form615 x)
    (h11 : 0 < form522 x)
    (h12 : 0 < form515 x)
    (h13 : 0 < form510 x)
    (h14 : 0 < form429 x)
    (h15 : 0 < form246 x)
    (h16 : form180 x < 0)
    (h17 : 0 ≤ form1124 x)
    (h18 : form1196 x ≤ 0)
    (h19 : 0 ≤ form1504 x)
    (h20 : form1604 x ≤ 0)
    (h21 : 0 ≤ form1733 x)
    : False := by
  unfold form1734 form1732 form1401 form1116 form731 form729 form719 form717 form629 form620 form615 form522 form515 form510 form429 form246 form180 form1124 form1196 form1504 form1604 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 3 * h8 + 2 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 2 * h13 + 3 * h14 + 1 * h15 + 2 * h16 + 1 * h17 + 2 * h18 + 1 * h19 + 1 * h20 + 1 * h21
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 474 would falsify these necessary sign disjuncts. -/
theorem conflict474 (x : Fin 35 → ℝ)
    (h0 : form1734 x < 0)
    (h1 : 0 < form1732 x)
    (h2 : form1401 x < 0)
    (h3 : form1116 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form629 x)
    (h8 : 0 < form620 x)
    (h9 : 0 < form615 x)
    (h10 : 0 < form522 x)
    (h11 : 0 < form515 x)
    (h12 : 0 < form510 x)
    (h13 : form470 x < 0)
    (h14 : 0 < form429 x)
    (h15 : 0 < form246 x)
    (h16 : form180 x < 0)
    (h17 : form78 x < 0)
    (h18 : form1196 x ≤ 0)
    (h19 : form1332 x ≤ 0)
    (h20 : 0 ≤ form1504 x)
    (h21 : 0 ≤ form1733 x)
    : False := by
  unfold form1734 form1732 form1401 form1116 form731 form729 form717 form629 form620 form615 form522 form515 form510 form470 form429 form246 form180 form78 form1196 form1332 form1504 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 6 * h0 + 3 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 7 * h7 + 5 * h8 + 5 * h9 + 2 * h10 + 2 * h11 + 5 * h12 + 1 * h13 + 6 * h14 + 1 * h15 + 4 * h16 + 1 * h17 + 4 * h18 + 1 * h19 + 2 * h20 + 3 * h21
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 475 would falsify these necessary sign disjuncts. -/
theorem conflict475 (x : Fin 35 → ℝ)
    (h0 : form1734 x < 0)
    (h1 : 0 < form1732 x)
    (h2 : form1401 x < 0)
    (h3 : form1116 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form629 x)
    (h8 : 0 < form620 x)
    (h9 : 0 < form615 x)
    (h10 : 0 < form522 x)
    (h11 : 0 < form515 x)
    (h12 : 0 < form510 x)
    (h13 : 0 < form429 x)
    (h14 : 0 < form246 x)
    (h15 : form180 x < 0)
    (h16 : form78 x < 0)
    (h17 : 0 ≤ form1028 x)
    (h18 : form1196 x ≤ 0)
    (h19 : form1348 x ≤ 0)
    (h20 : 0 ≤ form1504 x)
    (h21 : 0 ≤ form1733 x)
    : False := by
  unfold form1734 form1732 form1401 form1116 form731 form729 form717 form629 form620 form615 form522 form515 form510 form429 form246 form180 form78 form1028 form1196 form1348 form1504 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 3 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 4 * h7 + 4 * h8 + 4 * h9 + 2 * h10 + 2 * h11 + 4 * h12 + 4 * h13 + 1 * h14 + 4 * h15 + 1 * h16 + 1 * h17 + 4 * h18 + 1 * h19 + 2 * h20 + 1 * h21
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 476 would falsify these necessary sign disjuncts. -/
theorem conflict476 (x : Fin 35 → ℝ)
    (h0 : 0 < form1733 x)
    (h1 : 0 < form1732 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form629 x)
    (h7 : 0 < form620 x)
    (h8 : 0 < form615 x)
    (h9 : 0 < form522 x)
    (h10 : 0 < form510 x)
    (h11 : 0 < form429 x)
    (h12 : form247 x < 0)
    (h13 : form180 x < 0)
    (h14 : form116 x < 0)
    (h15 : form78 x < 0)
    (h16 : 0 ≤ form1028 x)
    (h17 : form1084 x ≤ 0)
    (h18 : form1196 x ≤ 0)
    (h19 : form1401 x ≤ 0)
    (h20 : 0 ≤ form1602 x)
    (h21 : form1734 x ≤ 0)
    : False := by
  unfold form1733 form1732 form731 form729 form719 form717 form629 form620 form615 form522 form510 form429 form247 form180 form116 form78 form1028 form1084 form1196 form1401 form1602 form1734 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 3 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 3 * h6 + 3 * h7 + 3 * h8 + 2 * h9 + 3 * h10 + 3 * h11 + 1 * h12 + 3 * h13 + 2 * h14 + 2 * h15 + 1 * h16 + 1 * h17 + 4 * h18 + 1 * h19 + 1 * h20 + 3 * h21
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 477 would falsify these necessary sign disjuncts. -/
theorem conflict477 (x : Fin 35 → ℝ)
    (h0 : 0 < form1733 x)
    (h1 : 0 < form1732 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form629 x)
    (h7 : 0 < form620 x)
    (h8 : 0 < form615 x)
    (h9 : 0 < form522 x)
    (h10 : 0 < form510 x)
    (h11 : 0 < form429 x)
    (h12 : form247 x < 0)
    (h13 : form180 x < 0)
    (h14 : form116 x < 0)
    (h15 : form78 x < 0)
    (h16 : 0 ≤ form1028 x)
    (h17 : form1084 x ≤ 0)
    (h18 : form1196 x ≤ 0)
    (h19 : form1401 x ≤ 0)
    (h20 : 0 ≤ form1673 x)
    (h21 : form1734 x ≤ 0)
    : False := by
  unfold form1733 form1732 form731 form729 form719 form717 form629 form620 form615 form522 form510 form429 form247 form180 form116 form78 form1028 form1084 form1196 form1401 form1673 form1734 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 3 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 2 * h7 + 2 * h8 + 2 * h9 + 2 * h10 + 2 * h11 + 1 * h12 + 3 * h13 + 2 * h14 + 2 * h15 + 1 * h16 + 1 * h17 + 3 * h18 + 1 * h19 + 1 * h20 + 2 * h21
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 478 would falsify these necessary sign disjuncts. -/
theorem conflict478 (x : Fin 35 → ℝ)
    (h0 : form1378 x < 0)
    (h1 : 0 < form1029 x)
    (h2 : form1024 x < 0)
    (h3 : 0 < form629 x)
    (h4 : 0 < form624 x)
    (h5 : 0 < form620 x)
    (h6 : 0 < form615 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form510 x)
    (h9 : form470 x < 0)
    (h10 : 0 < form465 x)
    (h11 : form404 x < 0)
    (h12 : 0 < form133 x)
    (h13 : form116 x < 0)
    (h14 : form1028 x ≤ 0)
    (h15 : 0 ≤ form1058 x)
    (h16 : 0 ≤ form1084 x)
    (h17 : form1108 x ≤ 0)
    (h18 : 0 ≤ form1330 x)
    (h19 : form1444 x ≤ 0)
    (h20 : 0 ≤ form1527 x)
    (h21 : form1704 x ≤ 0)
    : False := by
  unfold form1378 form1029 form1024 form629 form624 form620 form615 form522 form510 form470 form465 form404 form133 form116 form1028 form1058 form1084 form1108 form1330 form1444 form1527 form1704 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 6 * h1 + 4 * h2 + 3 * h3 + 4 * h4 + 4 * h5 + 4 * h6 + 6 * h7 + 10 * h8 + 5 * h9 + 5 * h10 + 2 * h11 + 2 * h12 + 1 * h13 + 5 * h14 + 1 * h15 + 3 * h16 + 4 * h17 + 2 * h18 + 1 * h19 + 5 * h20 + 4 * h21
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 479 would falsify these necessary sign disjuncts. -/
theorem conflict479 (x : Fin 35 → ℝ)
    (h0 : 0 < form1364 x)
    (h1 : form1356 x < 0)
    (h2 : 0 < form1066 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form624 x)
    (h8 : 0 < form620 x)
    (h9 : 0 < form615 x)
    (h10 : 0 < form522 x)
    (h11 : 0 < form519 x)
    (h12 : 0 < form510 x)
    (h13 : form470 x < 0)
    (h14 : 0 < form429 x)
    (h15 : 0 < form246 x)
    (h16 : form180 x < 0)
    (h17 : 0 < form133 x)
    (h18 : form116 x < 0)
    (h19 : form1116 x ≤ 0)
    (h20 : form1196 x ≤ 0)
    (h21 : form1332 x ≤ 0)
    : False := by
  unfold form1364 form1356 form1066 form731 form729 form719 form717 form624 form620 form615 form522 form519 form510 form470 form429 form246 form180 form133 form116 form1116 form1196 form1332 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 2 * h14 + 1 * h15 + 2 * h16 + 1 * h17 + 1 * h18 + 1 * h19 + 1 * h20 + 1 * h21
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 480 would falsify these necessary sign disjuncts. -/
theorem conflict480 (x : Fin 35 → ℝ)
    (h0 : 0 < form1337 x)
    (h1 : form1046 x < 0)
    (h2 : 0 < form1013 x)
    (h3 : form883 x < 0)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form629 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form510 x)
    (h10 : form470 x < 0)
    (h11 : 0 < form429 x)
    (h12 : 0 < form246 x)
    (h13 : 0 < form179 x)
    (h14 : form116 x < 0)
    (h15 : form793 x ≤ 0)
    (h16 : 0 ≤ form1044 x)
    (h17 : 0 ≤ form1065 x)
    (h18 : form1108 x ≤ 0)
    (h19 : 0 ≤ form1340 x)
    (h20 : 0 ≤ form1551 x)
    (h21 : form1604 x ≤ 0)
    : False := by
  unfold form1337 form1046 form1013 form883 form729 form719 form717 form629 form522 form510 form470 form429 form246 form179 form116 form793 form1044 form1065 form1108 form1340 form1551 form1604 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 4 * h2 + 8 * h3 + 1 * h4 + 3 * h5 + 1 * h6 + 7 * h7 + 5 * h8 + 1 * h9 + 7 * h10 + 15 * h11 + 3 * h12 + 2 * h13 + 1 * h14 + 2 * h15 + 1 * h16 + 4 * h17 + 1 * h18 + 2 * h19 + 3 * h20 + 8 * h21
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 481 would falsify these necessary sign disjuncts. -/
theorem conflict481 (x : Fin 35 → ℝ)
    (h0 : form1221 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form629 x)
    (h7 : 0 < form624 x)
    (h8 : 0 < form620 x)
    (h9 : 0 < form615 x)
    (h10 : 0 < form510 x)
    (h11 : 0 < form504 x)
    (h12 : form470 x < 0)
    (h13 : 0 < form429 x)
    (h14 : 0 < form246 x)
    (h15 : 0 < form179 x)
    (h16 : 0 < form175 x)
    (h17 : 0 < form133 x)
    (h18 : form116 x < 0)
    (h19 : form1028 x ≤ 0)
    (h20 : 0 ≤ form1124 x)
    (h21 : form1340 x ≤ 0)
    : False := by
  unfold form1221 form1013 form731 form729 form719 form717 form629 form624 form620 form615 form510 form504 form470 form429 form246 form179 form175 form133 form116 form1028 form1124 form1340 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 2 * h8 + 2 * h9 + 3 * h10 + 1 * h11 + 2 * h12 + 4 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 2 * h18 + 1 * h19 + 2 * h20 + 1 * h21
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 482 would falsify these necessary sign disjuncts. -/
theorem conflict482 (x : Fin 35 → ℝ)
    (h0 : 0 < form1158 x)
    (h1 : 0 < form1029 x)
    (h2 : 0 < form943 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form629 x)
    (h7 : 0 < form510 x)
    (h8 : 0 < form465 x)
    (h9 : form180 x < 0)
    (h10 : 0 < form133 x)
    (h11 : form116 x < 0)
    (h12 : 0 < form62 x)
    (h13 : form793 x ≤ 0)
    (h14 : 0 ≤ form978 x)
    (h15 : 0 ≤ form1066 x)
    (h16 : form1076 x ≤ 0)
    (h17 : form1244 x ≤ 0)
    (h18 : 0 ≤ form1330 x)
    (h19 : 0 ≤ form1340 x)
    (h20 : form1480 x ≤ 0)
    (h21 : form1604 x ≤ 0)
    : False := by
  unfold form1158 form1029 form943 form731 form729 form719 form629 form510 form465 form180 form133 form116 form62 form793 form978 form1066 form1076 form1244 form1330 form1340 form1480 form1604 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 2 * h2 + 3 * h3 + 3 * h4 + 5 * h5 + 5 * h6 + 2 * h7 + 4 * h8 + 2 * h9 + 4 * h10 + 3 * h11 + 1 * h12 + 8 * h13 + 3 * h14 + 6 * h15 + 2 * h16 + 2 * h17 + 1 * h18 + 3 * h19 + 1 * h20 + 6 * h21
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 483 would falsify these necessary sign disjuncts. -/
theorem conflict483 (x : Fin 35 → ℝ)
    (h0 : form1077 x < 0)
    (h1 : form1065 x < 0)
    (h2 : 0 < form1029 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form624 x)
    (h7 : 0 < form620 x)
    (h8 : 0 < form615 x)
    (h9 : 0 < form510 x)
    (h10 : 0 < form504 x)
    (h11 : 0 < form465 x)
    (h12 : 0 < form429 x)
    (h13 : form180 x < 0)
    (h14 : 0 < form133 x)
    (h15 : form116 x < 0)
    (h16 : 0 ≤ form978 x)
    (h17 : form1028 x ≤ 0)
    (h18 : 0 ≤ form1066 x)
    (h19 : 0 ≤ form1096 x)
    (h20 : form1196 x ≤ 0)
    (h21 : form1340 x ≤ 0)
    : False := by
  unfold form1077 form1065 form1029 form731 form729 form719 form624 form620 form615 form510 form504 form465 form429 form180 form133 form116 form978 form1028 form1066 form1096 form1196 form1340 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 2 * h7 + 2 * h8 + 5 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 2 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 1 * h18 + 1 * h19 + 2 * h20 + 1 * h21
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 484 would falsify these necessary sign disjuncts. -/
theorem conflict484 (x : Fin 35 → ℝ)
    (h0 : form1077 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : form883 x < 0)
    (h3 : 0 < form719 x)
    (h4 : 0 < form629 x)
    (h5 : 0 < form624 x)
    (h6 : 0 < form620 x)
    (h7 : 0 < form615 x)
    (h8 : 0 < form510 x)
    (h9 : 0 < form504 x)
    (h10 : form470 x < 0)
    (h11 : 0 < form429 x)
    (h12 : form180 x < 0)
    (h13 : 0 < form133 x)
    (h14 : form116 x < 0)
    (h15 : 0 < form62 x)
    (h16 : 0 ≤ form1066 x)
    (h17 : 0 ≤ form1076 x)
    (h18 : 0 ≤ form1330 x)
    (h19 : form1340 x ≤ 0)
    (h20 : form1428 x ≤ 0)
    (h21 : 0 ≤ form1551 x)
    : False := by
  unfold form1077 form1013 form883 form719 form629 form624 form620 form615 form510 form504 form470 form429 form180 form133 form116 form62 form1066 form1076 form1330 form1340 form1428 form1551 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 3 * h0 + 4 * h1 + 4 * h2 + 1 * h3 + 3 * h4 + 3 * h5 + 2 * h6 + 2 * h7 + 5 * h8 + 3 * h9 + 5 * h10 + 7 * h11 + 2 * h12 + 2 * h13 + 2 * h14 + 4 * h15 + 1 * h16 + 2 * h17 + 2 * h18 + 2 * h19 + 1 * h20 + 1 * h21
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 485 would falsify these necessary sign disjuncts. -/
theorem conflict485 (x : Fin 35 → ℝ)
    (h0 : 0 < form1029 x)
    (h1 : form995 x < 0)
    (h2 : form948 x < 0)
    (h3 : form879 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form719 x)
    (h7 : 0 < form629 x)
    (h8 : 0 < form510 x)
    (h9 : 0 < form465 x)
    (h10 : 0 < form133 x)
    (h11 : form116 x < 0)
    (h12 : 0 < form62 x)
    (h13 : form793 x ≤ 0)
    (h14 : 0 ≤ form978 x)
    (h15 : form1044 x ≤ 0)
    (h16 : 0 ≤ form1066 x)
    (h17 : form1076 x ≤ 0)
    (h18 : 0 ≤ form1330 x)
    (h19 : 0 ≤ form1340 x)
    (h20 : 0 ≤ form1551 x)
    (h21 : form1604 x ≤ 0)
    : False := by
  unfold form1029 form995 form948 form879 form731 form729 form719 form629 form510 form465 form133 form116 form62 form793 form978 form1044 form1066 form1076 form1330 form1340 form1551 form1604 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 2 * h11 + 1 * h12 + 4 * h13 + 2 * h14 + 1 * h15 + 2 * h16 + 1 * h17 + 1 * h18 + 1 * h19 + 1 * h20 + 2 * h21
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 486 would falsify these necessary sign disjuncts. -/
theorem conflict486 (x : Fin 35 → ℝ)
    (h0 : 0 < form1029 x)
    (h1 : form995 x < 0)
    (h2 : form879 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form629 x)
    (h7 : 0 < form510 x)
    (h8 : 0 < form465 x)
    (h9 : 0 < form133 x)
    (h10 : form116 x < 0)
    (h11 : 0 < form62 x)
    (h12 : form793 x ≤ 0)
    (h13 : form948 x ≤ 0)
    (h14 : 0 ≤ form978 x)
    (h15 : form1044 x ≤ 0)
    (h16 : 0 ≤ form1066 x)
    (h17 : form1076 x ≤ 0)
    (h18 : 0 ≤ form1330 x)
    (h19 : 0 ≤ form1340 x)
    (h20 : 0 ≤ form1551 x)
    (h21 : form1604 x ≤ 0)
    : False := by
  unfold form1029 form995 form879 form731 form729 form719 form629 form510 form465 form133 form116 form62 form793 form948 form978 form1044 form1066 form1076 form1330 form1340 form1551 form1604 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 2 * h10 + 1 * h11 + 4 * h12 + 1 * h13 + 2 * h14 + 1 * h15 + 2 * h16 + 1 * h17 + 1 * h18 + 1 * h19 + 1 * h20 + 2 * h21
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 487 would falsify these necessary sign disjuncts. -/
theorem conflict487 (x : Fin 35 → ℝ)
    (h0 : 0 < form1029 x)
    (h1 : form883 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form624 x)
    (h6 : 0 < form620 x)
    (h7 : 0 < form615 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form510 x)
    (h10 : form470 x < 0)
    (h11 : 0 < form465 x)
    (h12 : 0 < form429 x)
    (h13 : form180 x < 0)
    (h14 : 0 < form133 x)
    (h15 : form1028 x ≤ 0)
    (h16 : 0 ≤ form1058 x)
    (h17 : 0 ≤ form1084 x)
    (h18 : form1108 x ≤ 0)
    (h19 : form1340 x ≤ 0)
    (h20 : 0 ≤ form1551 x)
    (h21 : form1734 x ≤ 0)
    : False := by
  unfold form1029 form883 form731 form729 form717 form624 form620 form615 form522 form510 form470 form465 form429 form180 form133 form1028 form1058 form1084 form1108 form1340 form1551 form1734 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 2 * h7 + 2 * h8 + 4 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 3 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 2 * h17 + 3 * h18 + 2 * h19 + 1 * h20 + 1 * h21
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 488 would falsify these necessary sign disjuncts. -/
theorem conflict488 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form629 x)
    (h6 : 0 < form624 x)
    (h7 : 0 < form620 x)
    (h8 : 0 < form615 x)
    (h9 : 0 < form522 x)
    (h10 : 0 < form519 x)
    (h11 : 0 < form510 x)
    (h12 : form470 x < 0)
    (h13 : 0 < form465 x)
    (h14 : 0 < form429 x)
    (h15 : form180 x < 0)
    (h16 : 0 < form133 x)
    (h17 : form116 x < 0)
    (h18 : 0 < form62 x)
    (h19 : form1340 x ≤ 0)
    (h20 : form1348 x ≤ 0)
    (h21 : 0 ≤ form1551 x)
    : False := by
  unfold form1013 form731 form729 form719 form717 form629 form624 form620 form615 form522 form519 form510 form470 form465 form429 form180 form133 form116 form62 form1340 form1348 form1551 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 3 * h12 + 1 * h13 + 3 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 2 * h18 + 1 * h19 + 1 * h20 + 1 * h21
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 489 would falsify these necessary sign disjuncts. -/
theorem conflict489 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form629 x)
    (h6 : 0 < form624 x)
    (h7 : 0 < form620 x)
    (h8 : 0 < form615 x)
    (h9 : 0 < form510 x)
    (h10 : form470 x < 0)
    (h11 : 0 < form429 x)
    (h12 : 0 < form246 x)
    (h13 : 0 < form179 x)
    (h14 : 0 < form175 x)
    (h15 : 0 < form133 x)
    (h16 : form116 x < 0)
    (h17 : 0 < form62 x)
    (h18 : form1028 x ≤ 0)
    (h19 : 0 ≤ form1124 x)
    (h20 : form1212 x ≤ 0)
    (h21 : form1340 x ≤ 0)
    : False := by
  unfold form1013 form731 form729 form719 form717 form629 form624 form620 form615 form510 form470 form429 form246 form179 form175 form133 form116 form62 form1028 form1124 form1212 form1340 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 2 * h5 + 2 * h6 + 2 * h7 + 2 * h8 + 2 * h9 + 2 * h10 + 4 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 2 * h16 + 2 * h17 + 1 * h18 + 2 * h19 + 1 * h20 + 1 * h21
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 490 would falsify these necessary sign disjuncts. -/
theorem conflict490 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form629 x)
    (h6 : 0 < form624 x)
    (h7 : 0 < form620 x)
    (h8 : 0 < form615 x)
    (h9 : 0 < form510 x)
    (h10 : form470 x < 0)
    (h11 : 0 < form429 x)
    (h12 : 0 < form246 x)
    (h13 : 0 < form179 x)
    (h14 : 0 < form175 x)
    (h15 : 0 < form133 x)
    (h16 : form116 x < 0)
    (h17 : 0 < form62 x)
    (h18 : form1028 x ≤ 0)
    (h19 : 0 ≤ form1124 x)
    (h20 : form1236 x ≤ 0)
    (h21 : form1340 x ≤ 0)
    : False := by
  unfold form1013 form731 form729 form719 form717 form629 form624 form620 form615 form510 form470 form429 form246 form179 form175 form133 form116 form62 form1028 form1124 form1236 form1340 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 3 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 2 * h16 + 2 * h17 + 1 * h18 + 2 * h19 + 1 * h20 + 1 * h21
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 491 would falsify these necessary sign disjuncts. -/
theorem conflict491 (x : Fin 35 → ℝ)
    (h0 : form1656 x < 0)
    (h1 : form1077 x < 0)
    (h2 : 0 < form1029 x)
    (h3 : form1024 x < 0)
    (h4 : 0 < form955 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form624 x)
    (h7 : 0 < form620 x)
    (h8 : 0 < form615 x)
    (h9 : 0 < form510 x)
    (h10 : 0 < form504 x)
    (h11 : form404 x < 0)
    (h12 : 0 < form133 x)
    (h13 : form116 x < 0)
    (h14 : 0 ≤ form978 x)
    (h15 : form1028 x ≤ 0)
    (h16 : 0 ≤ form1066 x)
    (h17 : 0 ≤ form1076 x)
    (h18 : form1164 x ≤ 0)
    (h19 : form1196 x ≤ 0)
    (h20 : 0 ≤ form1330 x)
    (h21 : form1340 x ≤ 0)
    (h22 : 0 ≤ form1604 x)
    : False := by
  unfold form1656 form1077 form1029 form1024 form955 form729 form624 form620 form615 form510 form504 form404 form133 form116 form978 form1028 form1066 form1076 form1164 form1196 form1330 form1340 form1604 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 6 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 3 * h7 + 3 * h8 + 7 * h9 + 2 * h10 + 1 * h11 + 2 * h12 + 5 * h13 + 2 * h14 + 2 * h15 + 2 * h16 + 3 * h17 + 2 * h18 + 2 * h19 + 2 * h20 + 4 * h21 + 3 * h22
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 492 would falsify these necessary sign disjuncts. -/
theorem conflict492 (x : Fin 35 → ℝ)
    (h0 : 0 < form1551 x)
    (h1 : 0 < form1029 x)
    (h2 : form883 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form624 x)
    (h7 : 0 < form620 x)
    (h8 : 0 < form615 x)
    (h9 : 0 < form522 x)
    (h10 : 0 < form510 x)
    (h11 : form470 x < 0)
    (h12 : 0 < form465 x)
    (h13 : 0 < form429 x)
    (h14 : form180 x < 0)
    (h15 : 0 < form133 x)
    (h16 : form1028 x ≤ 0)
    (h17 : 0 ≤ form1058 x)
    (h18 : 0 ≤ form1084 x)
    (h19 : form1108 x ≤ 0)
    (h20 : 0 ≤ form1330 x)
    (h21 : form1340 x ≤ 0)
    (h22 : form1604 x ≤ 0)
    : False := by
  unfold form1551 form1029 form883 form731 form729 form717 form624 form620 form615 form522 form510 form470 form465 form429 form180 form133 form1028 form1058 form1084 form1108 form1330 form1340 form1604 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 4 * h1 + 4 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 3 * h6 + 3 * h7 + 3 * h8 + 3 * h9 + 7 * h10 + 1 * h11 + 1 * h12 + 4 * h13 + 4 * h14 + 2 * h15 + 2 * h16 + 2 * h17 + 3 * h18 + 5 * h19 + 1 * h20 + 2 * h21 + 1 * h22
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 493 would falsify these necessary sign disjuncts. -/
theorem conflict493 (x : Fin 35 → ℝ)
    (h0 : form1432 x < 0)
    (h1 : form1378 x < 0)
    (h2 : 0 < form1029 x)
    (h3 : form1024 x < 0)
    (h4 : 0 < form629 x)
    (h5 : 0 < form624 x)
    (h6 : 0 < form620 x)
    (h7 : 0 < form615 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form510 x)
    (h10 : form470 x < 0)
    (h11 : 0 < form465 x)
    (h12 : form404 x < 0)
    (h13 : 0 < form133 x)
    (h14 : form116 x < 0)
    (h15 : 0 ≤ form978 x)
    (h16 : form1028 x ≤ 0)
    (h17 : 0 ≤ form1058 x)
    (h18 : 0 ≤ form1084 x)
    (h19 : form1108 x ≤ 0)
    (h20 : 0 ≤ form1330 x)
    (h21 : 0 ≤ form1527 x)
    (h22 : form1704 x ≤ 0)
    : False := by
  unfold form1432 form1378 form1029 form1024 form629 form624 form620 form615 form522 form510 form470 form465 form404 form133 form116 form978 form1028 form1058 form1084 form1108 form1330 form1527 form1704 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 4 * h2 + 4 * h3 + 2 * h4 + 2 * h5 + 3 * h6 + 3 * h7 + 3 * h8 + 7 * h9 + 1 * h10 + 2 * h11 + 2 * h12 + 2 * h13 + 1 * h14 + 1 * h15 + 2 * h16 + 1 * h17 + 3 * h18 + 4 * h19 + 2 * h20 + 3 * h21 + 2 * h22
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 494 would falsify these necessary sign disjuncts. -/
theorem conflict494 (x : Fin 35 → ℝ)
    (h0 : form1432 x < 0)
    (h1 : form1077 x < 0)
    (h2 : 0 < form1029 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form624 x)
    (h6 : 0 < form620 x)
    (h7 : 0 < form615 x)
    (h8 : 0 < form510 x)
    (h9 : 0 < form504 x)
    (h10 : 0 < form465 x)
    (h11 : 0 < form429 x)
    (h12 : 0 < form133 x)
    (h13 : 0 ≤ form978 x)
    (h14 : 0 ≤ form1028 x)
    (h15 : 0 ≤ form1057 x)
    (h16 : form1066 x ≤ 0)
    (h17 : 0 ≤ form1076 x)
    (h18 : 0 ≤ form1172 x)
    (h19 : form1196 x ≤ 0)
    (h20 : form1340 x ≤ 0)
    (h21 : 0 ≤ form1551 x)
    (h22 : form1604 x ≤ 0)
    : False := by
  unfold form1432 form1077 form1029 form731 form729 form624 form620 form615 form510 form504 form465 form429 form133 form978 form1028 form1057 form1066 form1076 form1172 form1196 form1340 form1551 form1604 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 3 * h1 + 2 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 3 * h6 + 3 * h7 + 8 * h8 + 3 * h9 + 2 * h10 + 2 * h11 + 2 * h12 + 3 * h13 + 1 * h14 + 2 * h15 + 1 * h16 + 1 * h17 + 1 * h18 + 3 * h19 + 1 * h20 + 1 * h21 + 1 * h22
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 495 would falsify these necessary sign disjuncts. -/
theorem conflict495 (x : Fin 35 → ℝ)
    (h0 : 0 < form1133 x)
    (h1 : 0 < form1066 x)
    (h2 : 0 < form1029 x)
    (h3 : form1024 x < 0)
    (h4 : 0 < form1013 x)
    (h5 : form824 x < 0)
    (h6 : 0 < form731 x)
    (h7 : 0 < form729 x)
    (h8 : 0 < form719 x)
    (h9 : 0 < form717 x)
    (h10 : 0 < form510 x)
    (h11 : 0 < form465 x)
    (h12 : 0 < form246 x)
    (h13 : 0 < form133 x)
    (h14 : form1028 x ≤ 0)
    (h15 : 0 ≤ form1065 x)
    (h16 : form1116 x ≤ 0)
    (h17 : 0 ≤ form1128 x)
    (h18 : form1132 x ≤ 0)
    (h19 : form1196 x ≤ 0)
    (h20 : form1340 x ≤ 0)
    (h21 : 0 ≤ form1401 x)
    (h22 : form1604 x ≤ 0)
    : False := by
  unfold form1133 form1066 form1029 form1024 form1013 form824 form731 form729 form719 form717 form510 form465 form246 form133 form1028 form1065 form1116 form1128 form1132 form1196 form1340 form1401 form1604 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 2 * h1 + 11 * h2 + 8 * h3 + 6 * h4 + 2 * h5 + 6 * h6 + 6 * h7 + 2 * h8 + 6 * h9 + 15 * h10 + 3 * h11 + 5 * h12 + 7 * h13 + 4 * h14 + 1 * h15 + 7 * h16 + 9 * h17 + 4 * h18 + 7 * h19 + 4 * h20 + 1 * h21 + 3 * h22
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 496 would falsify these necessary sign disjuncts. -/
theorem conflict496 (x : Fin 35 → ℝ)
    (h0 : form1077 x < 0)
    (h1 : 0 < form1029 x)
    (h2 : form883 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form624 x)
    (h8 : 0 < form510 x)
    (h9 : 0 < form504 x)
    (h10 : form470 x < 0)
    (h11 : 0 < form465 x)
    (h12 : form180 x < 0)
    (h13 : 0 < form133 x)
    (h14 : form116 x < 0)
    (h15 : 0 < form62 x)
    (h16 : form1028 x ≤ 0)
    (h17 : 0 ≤ form1066 x)
    (h18 : 0 ≤ form1076 x)
    (h19 : 0 ≤ form1232 x)
    (h20 : form1340 x ≤ 0)
    (h21 : 0 ≤ form1551 x)
    (h22 : 0 ≤ form1604 x)
    : False := by
  unfold form1077 form1029 form883 form731 form729 form719 form717 form624 form510 form504 form470 form465 form180 form133 form116 form62 form1028 form1066 form1076 form1232 form1340 form1551 form1604 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 6 * h0 + 3 * h1 + 4 * h2 + 2 * h3 + 2 * h4 + 3 * h5 + 2 * h6 + 1 * h7 + 9 * h8 + 6 * h9 + 4 * h10 + 3 * h11 + 6 * h12 + 1 * h13 + 6 * h14 + 6 * h15 + 2 * h16 + 2 * h17 + 4 * h18 + 1 * h19 + 6 * h20 + 1 * h21 + 1 * h22
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 497 would falsify these necessary sign disjuncts. -/
theorem conflict497 (x : Fin 35 → ℝ)
    (h0 : form1077 x < 0)
    (h1 : 0 < form1029 x)
    (h2 : form883 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form624 x)
    (h8 : 0 < form510 x)
    (h9 : 0 < form504 x)
    (h10 : form470 x < 0)
    (h11 : 0 < form465 x)
    (h12 : form180 x < 0)
    (h13 : 0 < form133 x)
    (h14 : form116 x < 0)
    (h15 : 0 < form62 x)
    (h16 : form1028 x ≤ 0)
    (h17 : 0 ≤ form1066 x)
    (h18 : 0 ≤ form1076 x)
    (h19 : form1340 x ≤ 0)
    (h20 : 0 ≤ form1433 x)
    (h21 : 0 ≤ form1551 x)
    (h22 : 0 ≤ form1604 x)
    : False := by
  unfold form1077 form1029 form883 form731 form729 form719 form717 form624 form510 form504 form470 form465 form180 form133 form116 form62 form1028 form1066 form1076 form1340 form1433 form1551 form1604 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 8 * h0 + 3 * h1 + 4 * h2 + 3 * h3 + 3 * h4 + 4 * h5 + 3 * h6 + 1 * h7 + 11 * h8 + 8 * h9 + 5 * h10 + 4 * h11 + 8 * h12 + 2 * h13 + 7 * h14 + 8 * h15 + 1 * h16 + 3 * h17 + 5 * h18 + 7 * h19 + 1 * h20 + 1 * h21 + 1 * h22
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 498 would falsify these necessary sign disjuncts. -/
theorem conflict498 (x : Fin 35 → ℝ)
    (h0 : form1046 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : form883 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form629 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form510 x)
    (h10 : form470 x < 0)
    (h11 : 0 < form429 x)
    (h12 : 0 < form246 x)
    (h13 : 0 < form179 x)
    (h14 : form116 x < 0)
    (h15 : form793 x ≤ 0)
    (h16 : 0 ≤ form1044 x)
    (h17 : 0 ≤ form1065 x)
    (h18 : form1108 x ≤ 0)
    (h19 : 0 ≤ form1232 x)
    (h20 : 0 ≤ form1340 x)
    (h21 : 0 ≤ form1551 x)
    (h22 : form1604 x ≤ 0)
    : False := by
  unfold form1046 form1013 form883 form731 form729 form719 form717 form629 form522 form510 form470 form429 form246 form179 form116 form793 form1044 form1065 form1108 form1232 form1340 form1551 form1604 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 4 * h1 + 16 * h2 + 1 * h3 + 1 * h4 + 7 * h5 + 1 * h6 + 12 * h7 + 6 * h8 + 1 * h9 + 10 * h10 + 22 * h11 + 5 * h12 + 5 * h13 + 3 * h14 + 6 * h15 + 1 * h16 + 6 * h17 + 1 * h18 + 1 * h19 + 2 * h20 + 7 * h21 + 12 * h22
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 499 would falsify these necessary sign disjuncts. -/
theorem conflict499 (x : Fin 35 → ℝ)
    (h0 : form1046 x < 0)
    (h1 : 0 < form1013 x)
    (h2 : form883 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form629 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form510 x)
    (h10 : form470 x < 0)
    (h11 : 0 < form429 x)
    (h12 : 0 < form246 x)
    (h13 : 0 < form179 x)
    (h14 : form116 x < 0)
    (h15 : form793 x ≤ 0)
    (h16 : 0 ≤ form1044 x)
    (h17 : 0 ≤ form1065 x)
    (h18 : form1108 x ≤ 0)
    (h19 : 0 ≤ form1340 x)
    (h20 : 0 ≤ form1433 x)
    (h21 : 0 ≤ form1551 x)
    (h22 : form1604 x ≤ 0)
    : False := by
  unfold form1046 form1013 form883 form731 form729 form719 form717 form629 form522 form510 form470 form429 form246 form179 form116 form793 form1044 form1065 form1108 form1340 form1433 form1551 form1604 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 6 * h1 + 16 * h2 + 1 * h3 + 1 * h4 + 7 * h5 + 1 * h6 + 12 * h7 + 7 * h8 + 1 * h9 + 12 * h10 + 24 * h11 + 5 * h12 + 5 * h13 + 3 * h14 + 6 * h15 + 1 * h16 + 6 * h17 + 1 * h18 + 2 * h19 + 1 * h20 + 7 * h21 + 12 * h22
  exact (lt_irrefl _ impossible)

#print axioms conflict499
end E827Upper.Hard34327166976
