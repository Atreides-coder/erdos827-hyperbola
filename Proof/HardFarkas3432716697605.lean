module

public import Proof.HardForms34327166976
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace E827Upper.Hard34327166976
set_option maxHeartbeats 0
set_option maxRecDepth 20000

/-- Falsifying clause 500 would falsify these necessary sign disjuncts. -/
theorem conflict500 (x : Fin 35 → ℝ)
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
    (h19 : 0 ≤ form1330 x)
    (h20 : form1340 x ≤ 0)
    (h21 : 0 ≤ form1551 x)
    (h22 : form1604 x ≤ 0)
    : False := by
  unfold form1029 form883 form731 form729 form717 form624 form620 form615 form522 form510 form470 form465 form429 form180 form133 form1028 form1058 form1084 form1108 form1330 form1340 form1551 form1604 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 4 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 3 * h5 + 3 * h6 + 3 * h7 + 3 * h8 + 7 * h9 + 1 * h10 + 1 * h11 + 4 * h12 + 4 * h13 + 2 * h14 + 2 * h15 + 2 * h16 + 3 * h17 + 5 * h18 + 1 * h19 + 2 * h20 + 1 * h21 + 1 * h22
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 501 would falsify these necessary sign disjuncts. -/
theorem conflict501 (x : Fin 35 → ℝ)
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
    (h19 : form1028 x ≤ 0)
    (h20 : form1332 x ≤ 0)
    (h21 : form1340 x ≤ 0)
    (h22 : 0 ≤ form1551 x)
    : False := by
  unfold form1013 form731 form729 form719 form717 form629 form624 form620 form615 form522 form519 form510 form470 form465 form429 form180 form133 form116 form62 form1028 form1332 form1340 form1551 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 3 * h6 + 2 * h7 + 2 * h8 + 2 * h9 + 1 * h10 + 2 * h11 + 4 * h12 + 1 * h13 + 5 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 2 * h18 + 1 * h19 + 1 * h20 + 1 * h21 + 1 * h22
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 502 would falsify these necessary sign disjuncts. -/
theorem conflict502 (x : Fin 35 → ℝ)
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
    (h19 : form1028 x ≤ 0)
    (h20 : form1340 x ≤ 0)
    (h21 : 0 ≤ form1551 x)
    (h22 : form1580 x ≤ 0)
    : False := by
  unfold form1013 form731 form729 form719 form717 form629 form624 form620 form615 form522 form519 form510 form470 form465 form429 form180 form133 form116 form62 form1028 form1340 form1551 form1580 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 3 * h12 + 1 * h13 + 3 * h14 + 1 * h15 + 1 * h16 + 1 * h17 + 2 * h18 + 1 * h19 + 1 * h20 + 1 * h21 + 1 * h22
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 503 would falsify these necessary sign disjuncts. -/
theorem conflict503 (x : Fin 35 → ℝ)
    (h0 : form1116 x < 0)
    (h1 : form1065 x < 0)
    (h2 : 0 < form1029 x)
    (h3 : form1024 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form719 x)
    (h7 : 0 < form717 x)
    (h8 : 0 < form629 x)
    (h9 : 0 < form624 x)
    (h10 : 0 < form620 x)
    (h11 : 0 < form615 x)
    (h12 : 0 < form522 x)
    (h13 : 0 < form510 x)
    (h14 : form470 x < 0)
    (h15 : 0 < form465 x)
    (h16 : 0 < form429 x)
    (h17 : form404 x < 0)
    (h18 : form116 x < 0)
    (h19 : form1028 x ≤ 0)
    (h20 : 0 ≤ form1066 x)
    (h21 : form1196 x ≤ 0)
    (h22 : form1340 x ≤ 0)
    (h23 : 0 ≤ form1586 x)
    : False := by
  unfold form1116 form1065 form1029 form1024 form731 form729 form719 form717 form629 form624 form620 form615 form522 form510 form470 form465 form429 form404 form116 form1028 form1066 form1196 form1340 form1586 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 4 * h2 + 10 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 6 * h8 + 5 * h9 + 4 * h10 + 4 * h11 + 4 * h12 + 8 * h13 + 3 * h14 + 2 * h15 + 5 * h16 + 1 * h17 + 3 * h18 + 4 * h19 + 2 * h20 + 4 * h21 + 2 * h22 + 1 * h23
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 504 would falsify these necessary sign disjuncts. -/
theorem conflict504 (x : Fin 35 → ℝ)
    (h0 : form1116 x < 0)
    (h1 : form1065 x < 0)
    (h2 : 0 < form1029 x)
    (h3 : form1024 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form719 x)
    (h7 : 0 < form717 x)
    (h8 : 0 < form629 x)
    (h9 : 0 < form624 x)
    (h10 : 0 < form620 x)
    (h11 : 0 < form615 x)
    (h12 : 0 < form522 x)
    (h13 : 0 < form510 x)
    (h14 : form470 x < 0)
    (h15 : 0 < form465 x)
    (h16 : 0 < form429 x)
    (h17 : form404 x < 0)
    (h18 : form116 x < 0)
    (h19 : form1028 x ≤ 0)
    (h20 : 0 ≤ form1066 x)
    (h21 : form1196 x ≤ 0)
    (h22 : form1340 x ≤ 0)
    (h23 : 0 ≤ form1657 x)
    : False := by
  unfold form1116 form1065 form1029 form1024 form731 form729 form719 form717 form629 form624 form620 form615 form522 form510 form470 form465 form429 form404 form116 form1028 form1066 form1196 form1340 form1657 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 4 * h2 + 10 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 6 * h8 + 4 * h9 + 3 * h10 + 3 * h11 + 4 * h12 + 7 * h13 + 3 * h14 + 2 * h15 + 4 * h16 + 1 * h17 + 3 * h18 + 4 * h19 + 2 * h20 + 3 * h21 + 2 * h22 + 1 * h23
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 505 would falsify these necessary sign disjuncts. -/
theorem conflict505 (x : Fin 35 → ℝ)
    (h0 : 0 < form1078 x)
    (h1 : 0 < form1029 x)
    (h2 : form995 x < 0)
    (h3 : 0 < form945 x)
    (h4 : form879 x < 0)
    (h5 : 0 < form731 x)
    (h6 : 0 < form729 x)
    (h7 : 0 < form719 x)
    (h8 : 0 < form629 x)
    (h9 : 0 < form522 x)
    (h10 : 0 < form510 x)
    (h11 : 0 < form465 x)
    (h12 : 0 < form133 x)
    (h13 : form116 x < 0)
    (h14 : form793 x ≤ 0)
    (h15 : 0 ≤ form978 x)
    (h16 : form1044 x ≤ 0)
    (h17 : 0 ≤ form1066 x)
    (h18 : form1076 x ≤ 0)
    (h19 : form1164 x ≤ 0)
    (h20 : 0 ≤ form1330 x)
    (h21 : 0 ≤ form1340 x)
    (h22 : 0 ≤ form1551 x)
    (h23 : form1604 x ≤ 0)
    : False := by
  unfold form1078 form1029 form995 form945 form879 form731 form729 form719 form629 form522 form510 form465 form133 form116 form793 form978 form1044 form1066 form1076 form1164 form1330 form1340 form1551 form1604 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 2 * h2 + 2 * h3 + 2 * h4 + 4 * h5 + 4 * h6 + 7 * h7 + 4 * h8 + 1 * h9 + 2 * h10 + 4 * h11 + 5 * h12 + 6 * h13 + 12 * h14 + 4 * h15 + 5 * h16 + 7 * h17 + 1 * h18 + 1 * h19 + 1 * h20 + 4 * h21 + 1 * h22 + 6 * h23
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 506 would falsify these necessary sign disjuncts. -/
theorem conflict506 (x : Fin 35 → ℝ)
    (h0 : form1077 x < 0)
    (h1 : 0 < form1029 x)
    (h2 : form1024 x < 0)
    (h3 : 0 < form955 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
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
    (h23 : form1668 x ≤ 0)
    : False := by
  unfold form1077 form1029 form1024 form955 form729 form719 form624 form620 form615 form510 form504 form404 form133 form116 form978 form1028 form1066 form1076 form1164 form1196 form1330 form1340 form1604 form1668 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 4 * h1 + 6 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 4 * h6 + 4 * h7 + 4 * h8 + 10 * h9 + 2 * h10 + 1 * h11 + 2 * h12 + 7 * h13 + 1 * h14 + 4 * h15 + 2 * h16 + 2 * h17 + 1 * h18 + 3 * h19 + 2 * h20 + 5 * h21 + 4 * h22 + 1 * h23
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 507 would falsify these necessary sign disjuncts. -/
theorem conflict507 (x : Fin 35 → ℝ)
    (h0 : form1077 x < 0)
    (h1 : 0 < form1029 x)
    (h2 : form883 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form629 x)
    (h8 : 0 < form624 x)
    (h9 : 0 < form510 x)
    (h10 : 0 < form504 x)
    (h11 : form470 x < 0)
    (h12 : 0 < form465 x)
    (h13 : form180 x < 0)
    (h14 : 0 < form133 x)
    (h15 : form116 x < 0)
    (h16 : 0 < form62 x)
    (h17 : form1028 x ≤ 0)
    (h18 : 0 ≤ form1066 x)
    (h19 : 0 ≤ form1076 x)
    (h20 : 0 ≤ form1338 x)
    (h21 : form1340 x ≤ 0)
    (h22 : 0 ≤ form1551 x)
    (h23 : 0 ≤ form1604 x)
    : False := by
  unfold form1077 form1029 form883 form731 form729 form719 form717 form629 form624 form510 form504 form470 form465 form180 form133 form116 form62 form1028 form1066 form1076 form1338 form1340 form1551 form1604 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 8 * h0 + 3 * h1 + 4 * h2 + 3 * h3 + 3 * h4 + 4 * h5 + 3 * h6 + 1 * h7 + 1 * h8 + 11 * h9 + 8 * h10 + 5 * h11 + 4 * h12 + 8 * h13 + 2 * h14 + 7 * h15 + 9 * h16 + 1 * h17 + 3 * h18 + 5 * h19 + 1 * h20 + 7 * h21 + 1 * h22 + 1 * h23
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 508 would falsify these necessary sign disjuncts. -/
theorem conflict508 (x : Fin 35 → ℝ)
    (h0 : 0 < form1030 x)
    (h1 : 0 < form1029 x)
    (h2 : 0 < form943 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form629 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form510 x)
    (h9 : 0 < form465 x)
    (h10 : 0 < form133 x)
    (h11 : form116 x < 0)
    (h12 : 0 < form62 x)
    (h13 : form793 x ≤ 0)
    (h14 : 0 ≤ form978 x)
    (h15 : 0 ≤ form1066 x)
    (h16 : form1076 x ≤ 0)
    (h17 : 0 ≤ form1156 x)
    (h18 : form1196 x ≤ 0)
    (h19 : 0 ≤ form1330 x)
    (h20 : 0 ≤ form1340 x)
    (h21 : form1480 x ≤ 0)
    (h22 : form1604 x ≤ 0)
    (h23 : 0 ≤ form1734 x)
    : False := by
  unfold form1030 form1029 form943 form731 form729 form719 form629 form522 form510 form465 form133 form116 form62 form793 form978 form1066 form1076 form1156 form1196 form1330 form1340 form1480 form1604 form1734 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 3 * h5 + 3 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 2 * h10 + 2 * h11 + 1 * h12 + 6 * h13 + 1 * h14 + 3 * h15 + 2 * h16 + 2 * h17 + 1 * h18 + 1 * h19 + 2 * h20 + 1 * h21 + 3 * h22 + 1 * h23
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 509 would falsify these necessary sign disjuncts. -/
theorem conflict509 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : form820 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form684 x)
    (h7 : 0 < form629 x)
    (h8 : 0 < form624 x)
    (h9 : 0 < form620 x)
    (h10 : 0 < form615 x)
    (h11 : 0 < form519 x)
    (h12 : 0 < form510 x)
    (h13 : form470 x < 0)
    (h14 : 0 < form429 x)
    (h15 : 0 < form246 x)
    (h16 : 0 < form133 x)
    (h17 : form116 x < 0)
    (h18 : 0 < form62 x)
    (h19 : form1028 x ≤ 0)
    (h20 : 0 ≤ form1092 x)
    (h21 : form1164 x ≤ 0)
    (h22 : form1340 x ≤ 0)
    (h23 : 0 ≤ form1551 x)
    : False := by
  unfold form1013 form820 form731 form729 form719 form717 form684 form629 form624 form620 form615 form519 form510 form470 form429 form246 form133 form116 form62 form1028 form1092 form1164 form1340 form1551 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 2 * h6 + 2 * h7 + 5 * h8 + 3 * h9 + 3 * h10 + 1 * h11 + 3 * h12 + 3 * h13 + 6 * h14 + 1 * h15 + 1 * h16 + 4 * h17 + 1 * h18 + 2 * h19 + 2 * h20 + 1 * h21 + 1 * h22 + 2 * h23
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 510 would falsify these necessary sign disjuncts. -/
theorem conflict510 (x : Fin 35 → ℝ)
    (h0 : 0 < form1013 x)
    (h1 : form820 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form684 x)
    (h7 : 0 < form629 x)
    (h8 : 0 < form624 x)
    (h9 : 0 < form620 x)
    (h10 : 0 < form615 x)
    (h11 : 0 < form519 x)
    (h12 : 0 < form510 x)
    (h13 : form470 x < 0)
    (h14 : 0 < form429 x)
    (h15 : 0 < form246 x)
    (h16 : 0 < form133 x)
    (h17 : form116 x < 0)
    (h18 : 0 < form62 x)
    (h19 : form1028 x ≤ 0)
    (h20 : 0 ≤ form1092 x)
    (h21 : form1172 x ≤ 0)
    (h22 : form1340 x ≤ 0)
    (h23 : 0 ≤ form1551 x)
    : False := by
  unfold form1013 form820 form731 form729 form719 form717 form684 form629 form624 form620 form615 form519 form510 form470 form429 form246 form133 form116 form62 form1028 form1092 form1172 form1340 form1551 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 2 * h6 + 2 * h7 + 4 * h8 + 2 * h9 + 2 * h10 + 1 * h11 + 2 * h12 + 3 * h13 + 5 * h14 + 1 * h15 + 1 * h16 + 4 * h17 + 1 * h18 + 2 * h19 + 2 * h20 + 1 * h21 + 1 * h22 + 2 * h23
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 511 would falsify these necessary sign disjuncts. -/
theorem conflict511 (x : Fin 35 → ℝ)
    (h0 : form1736 x < 0)
    (h1 : form1734 x < 0)
    (h2 : 0 < form1732 x)
    (h3 : 0 < form867 x)
    (h4 : form824 x < 0)
    (h5 : 0 < form731 x)
    (h6 : 0 < form729 x)
    (h7 : 0 < form717 x)
    (h8 : 0 < form620 x)
    (h9 : 0 < form615 x)
    (h10 : 0 < form522 x)
    (h11 : 0 < form515 x)
    (h12 : 0 < form510 x)
    (h13 : 0 < form429 x)
    (h14 : 0 < form246 x)
    (h15 : form180 x < 0)
    (h16 : 0 ≤ form1028 x)
    (h17 : form1084 x ≤ 0)
    (h18 : 0 ≤ form1096 x)
    (h19 : form1196 x ≤ 0)
    (h20 : 0 ≤ form1372 x)
    (h21 : 0 ≤ form1504 x)
    (h22 : form1604 x ≤ 0)
    (h23 : form1649 x ≤ 0)
    (h24 : form1733 x ≤ 0)
    : False := by
  unfold form1736 form1734 form1732 form867 form824 form731 form729 form717 form620 form615 form522 form515 form510 form429 form246 form180 form1028 form1084 form1096 form1196 form1372 form1504 form1604 form1649 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 4 * h1 + 12 * h2 + 8 * h3 + 10 * h4 + 1 * h5 + 1 * h6 + 5 * h7 + 8 * h8 + 8 * h9 + 11 * h10 + 6 * h11 + 8 * h12 + 9 * h13 + 1 * h14 + 13 * h15 + 10 * h16 + 6 * h17 + 1 * h18 + 18 * h19 + 10 * h20 + 6 * h21 + 6 * h22 + 1 * h23 + 4 * h24
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 512 would falsify these necessary sign disjuncts. -/
theorem conflict512 (x : Fin 35 → ℝ)
    (h0 : form1116 x < 0)
    (h1 : 0 < form1029 x)
    (h2 : form1024 x < 0)
    (h3 : form883 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form719 x)
    (h7 : 0 < form717 x)
    (h8 : 0 < form629 x)
    (h9 : 0 < form624 x)
    (h10 : 0 < form620 x)
    (h11 : 0 < form615 x)
    (h12 : 0 < form522 x)
    (h13 : 0 < form510 x)
    (h14 : form470 x < 0)
    (h15 : 0 < form465 x)
    (h16 : 0 < form133 x)
    (h17 : form116 x < 0)
    (h18 : form1028 x ≤ 0)
    (h19 : 0 ≤ form1066 x)
    (h20 : form1196 x ≤ 0)
    (h21 : 0 ≤ form1208 x)
    (h22 : form1340 x ≤ 0)
    (h23 : 0 ≤ form1551 x)
    (h24 : 0 ≤ form1604 x)
    : False := by
  unfold form1116 form1029 form1024 form883 form731 form729 form719 form717 form629 form624 form620 form615 form522 form510 form470 form465 form133 form116 form1028 form1066 form1196 form1208 form1340 form1551 form1604 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 13 * h1 + 12 * h2 + 4 * h3 + 2 * h4 + 2 * h5 + 3 * h6 + 2 * h7 + 1 * h8 + 4 * h9 + 3 * h10 + 3 * h11 + 6 * h12 + 16 * h13 + 5 * h14 + 3 * h15 + 1 * h16 + 10 * h17 + 12 * h18 + 2 * h19 + 4 * h20 + 1 * h21 + 10 * h22 + 1 * h23 + 5 * h24
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 513 would falsify these necessary sign disjuncts. -/
theorem conflict513 (x : Fin 35 → ℝ)
    (h0 : form1077 x < 0)
    (h1 : 0 < form1029 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form624 x)
    (h5 : 0 < form620 x)
    (h6 : 0 < form615 x)
    (h7 : 0 < form510 x)
    (h8 : 0 < form504 x)
    (h9 : 0 < form465 x)
    (h10 : 0 < form429 x)
    (h11 : 0 < form133 x)
    (h12 : form116 x < 0)
    (h13 : 0 < form0 x)
    (h14 : 0 ≤ form978 x)
    (h15 : 0 ≤ form1057 x)
    (h16 : form1066 x ≤ 0)
    (h17 : form1076 x ≤ 0)
    (h18 : 0 ≤ form1172 x)
    (h19 : form1196 x ≤ 0)
    (h20 : 0 ≤ form1330 x)
    (h21 : form1340 x ≤ 0)
    (h22 : form1444 x ≤ 0)
    (h23 : 0 ≤ form1551 x)
    (h24 : 0 ≤ form1604 x)
    : False := by
  unfold form1077 form1029 form731 form729 form624 form620 form615 form510 form504 form465 form429 form133 form116 form0 form978 form1057 form1066 form1076 form1172 form1196 form1330 form1340 form1444 form1551 form1604 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 5 * h0 + 7 * h1 + 1 * h2 + 1 * h3 + 12 * h4 + 12 * h5 + 12 * h6 + 20 * h7 + 1 * h8 + 3 * h9 + 6 * h10 + 4 * h11 + 3 * h12 + 4 * h13 + 1 * h14 + 2 * h15 + 2 * h16 + 2 * h17 + 3 * h18 + 8 * h19 + 3 * h20 + 4 * h21 + 4 * h22 + 1 * h23 + 3 * h24
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 514 would falsify these necessary sign disjuncts. -/
theorem conflict514 (x : Fin 35 → ℝ)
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
    (h14 : form404 x < 0)
    (h15 : 0 < form246 x)
    (h16 : form180 x < 0)
    (h17 : 0 < form179 x)
    (h18 : 0 < form175 x)
    (h19 : 0 < form133 x)
    (h20 : form116 x < 0)
    (h21 : form80 x < 0)
    (h22 : form78 x < 0)
    (h23 : 0 < form62 x)
    (h24 : form1180 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form629 form624 form620 form615 form522 form519 form510 form470 form465 form429 form404 form246 form180 form179 form175 form133 form116 form80 form78 form62 form1180 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 2 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 3 * h8 + 2 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 3 * h13 + 1 * h14 + 1 * h15 + 3 * h16 + 2 * h17 + 1 * h18 + 2 * h19 + 2 * h20 + 2 * h21 + 2 * h22 + 4 * h23 + 1 * h24
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 515 would falsify these necessary sign disjuncts. -/
theorem conflict515 (x : Fin 35 → ℝ)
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
    (h14 : form404 x < 0)
    (h15 : 0 < form246 x)
    (h16 : form180 x < 0)
    (h17 : 0 < form179 x)
    (h18 : 0 < form175 x)
    (h19 : 0 < form133 x)
    (h20 : form116 x < 0)
    (h21 : form80 x < 0)
    (h22 : form78 x < 0)
    (h23 : 0 < form62 x)
    (h24 : form1204 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form629 form624 form620 form615 form522 form519 form510 form470 form465 form429 form404 form246 form180 form179 form175 form133 form116 form80 form78 form62 form1204 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 2 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 3 * h8 + 2 * h9 + 1 * h10 + 3 * h11 + 2 * h12 + 3 * h13 + 1 * h14 + 1 * h15 + 3 * h16 + 2 * h17 + 1 * h18 + 2 * h19 + 2 * h20 + 2 * h21 + 2 * h22 + 4 * h23 + 1 * h24
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 516 would falsify these necessary sign disjuncts. -/
theorem conflict516 (x : Fin 35 → ℝ)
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
    (h14 : form404 x < 0)
    (h15 : 0 < form246 x)
    (h16 : form180 x < 0)
    (h17 : 0 < form179 x)
    (h18 : 0 < form175 x)
    (h19 : 0 < form133 x)
    (h20 : form116 x < 0)
    (h21 : form80 x < 0)
    (h22 : form78 x < 0)
    (h23 : 0 < form62 x)
    (h24 : form1228 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form629 form624 form620 form615 form522 form519 form510 form470 form465 form429 form404 form246 form180 form179 form175 form133 form116 form80 form78 form62 form1228 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 2 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 3 * h8 + 2 * h9 + 1 * h10 + 2 * h11 + 2 * h12 + 3 * h13 + 1 * h14 + 1 * h15 + 3 * h16 + 2 * h17 + 1 * h18 + 2 * h19 + 2 * h20 + 2 * h21 + 2 * h22 + 4 * h23 + 1 * h24
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 517 would falsify these necessary sign disjuncts. -/
theorem conflict517 (x : Fin 35 → ℝ)
    (h0 : form1221 x < 0)
    (h1 : 0 < form1030 x)
    (h2 : 0 < form1029 x)
    (h3 : 0 < form943 x)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form719 x)
    (h7 : 0 < form629 x)
    (h8 : 0 < form522 x)
    (h9 : 0 < form465 x)
    (h10 : 0 < form133 x)
    (h11 : 0 < form21 x)
    (h12 : 0 < form18 x)
    (h13 : 0 < form6 x)
    (h14 : 0 < form0 x)
    (h15 : form793 x ≤ 0)
    (h16 : 0 ≤ form978 x)
    (h17 : 0 ≤ form1028 x)
    (h18 : 0 ≤ form1066 x)
    (h19 : form1076 x ≤ 0)
    (h20 : 0 ≤ form1156 x)
    (h21 : 0 ≤ form1330 x)
    (h22 : 0 ≤ form1340 x)
    (h23 : form1480 x ≤ 0)
    (h24 : form1604 x ≤ 0)
    (h25 : 0 ≤ form1734 x)
    : False := by
  unfold form1221 form1030 form1029 form943 form731 form729 form719 form629 form522 form465 form133 form21 form18 form6 form0 form793 form978 form1028 form1066 form1076 form1156 form1330 form1340 form1480 form1604 form1734 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 12 * h0 + 2 * h1 + 3 * h2 + 2 * h3 + 4 * h4 + 4 * h5 + 8 * h6 + 13 * h7 + 6 * h8 + 13 * h9 + 6 * h10 + 3 * h11 + 6 * h12 + 2 * h13 + 9 * h14 + 11 * h15 + 4 * h16 + 4 * h17 + 8 * h18 + 9 * h19 + 12 * h20 + 2 * h21 + 10 * h22 + 2 * h23 + 14 * h24 + 2 * h25
  exact (lt_irrefl _ impossible)

#print axioms conflict517
end E827Upper.Hard34327166976
