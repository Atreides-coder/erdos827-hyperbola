module

public import Proof.HardForms
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace E827Upper.Hard34327199744
set_option maxHeartbeats 0
set_option maxRecDepth 20000

/-- Falsifying clause 700 would falsify these necessary sign disjuncts. -/
theorem conflict700 (x : Fin 35 → ℝ)
    (h0 : form1225 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form524 x)
    (h6 : form62 x < 0)
    (h7 : 0 < form41 x)
    (h8 : 0 < form18 x)
    (h9 : 0 ≤ form1207 x)
    (h10 : form1340 x ≤ 0)
    (h11 : 0 ≤ form1378 x)
    (h12 : 0 ≤ form1425 x)
    (h13 : form1578 x ≤ 0)
    (h14 : form1580 x ≤ 0)
    (h15 : form1733 x ≤ 0)
    : False := by
  unfold form1225 form731 form729 form719 form717 form524 form62 form41 form18 form1207 form1340 form1378 form1425 form1578 form1580 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 5 * h1 + 1 * h2 + 3 * h3 + 1 * h4 + 5 * h5 + 4 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 2 * h10 + 2 * h11 + 4 * h12 + 4 * h13 + 1 * h14 + 2 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 701 would falsify these necessary sign disjuncts. -/
theorem conflict701 (x : Fin 35 → ℝ)
    (h0 : form1201 x < 0)
    (h1 : form1037 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form510 x)
    (h7 : 0 < form504 x)
    (h8 : 0 < form179 x)
    (h9 : form62 x < 0)
    (h10 : 0 ≤ form1076 x)
    (h11 : form1340 x ≤ 0)
    (h12 : 0 ≤ form1401 x)
    (h13 : form1578 x ≤ 0)
    (h14 : 0 ≤ form1604 x)
    (h15 : form1732 x ≤ 0)
    : False := by
  unfold form1201 form1037 form731 form719 form524 form522 form510 form504 form179 form62 form1076 form1340 form1401 form1578 form1604 form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 3 * h0 + 1 * h1 + 3 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 3 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 2 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 702 would falsify these necessary sign disjuncts. -/
theorem conflict702 (x : Fin 35 → ℝ)
    (h0 : form1201 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form212 x)
    (h5 : form62 x < 0)
    (h6 : 0 < form41 x)
    (h7 : 0 < form39 x)
    (h8 : 0 ≤ form1207 x)
    (h9 : form1340 x ≤ 0)
    (h10 : 0 ≤ form1378 x)
    (h11 : 0 ≤ form1401 x)
    (h12 : form1578 x ≤ 0)
    (h13 : form1596 x ≤ 0)
    (h14 : form1685 x ≤ 0)
    (h15 : form1732 x ≤ 0)
    : False := by
  unfold form1201 form731 form719 form524 form212 form62 form41 form39 form1207 form1340 form1378 form1401 form1578 form1596 form1685 form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 2 * h12 + 1 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 703 would falsify these necessary sign disjuncts. -/
theorem conflict703 (x : Fin 35 → ℝ)
    (h0 : 0 < form1066 x)
    (h1 : form793 x < 0)
    (h2 : 0 < form719 x)
    (h3 : 0 < form620 x)
    (h4 : 0 < form615 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form510 x)
    (h7 : 0 < form463 x)
    (h8 : 0 < form246 x)
    (h9 : form1068 x ≤ 0)
    (h10 : form1356 x ≤ 0)
    (h11 : form1486 x ≤ 0)
    (h12 : 0 ≤ form1504 x)
    (h13 : form1578 x ≤ 0)
    (h14 : form1733 x ≤ 0)
    (h15 : 0 ≤ form1796 x)
    : False := by
  unfold form1066 form793 form719 form620 form615 form515 form510 form463 form246 form1068 form1356 form1486 form1504 form1578 form1733 form1796 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 4 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 3 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 704 would falsify these necessary sign disjuncts. -/
theorem conflict704 (x : Fin 35 → ℝ)
    (h0 : 0 < form1066 x)
    (h1 : 0 < form734 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form689 x)
    (h6 : 0 < form246 x)
    (h7 : 0 ≤ form808 x)
    (h8 : 0 ≤ form909 x)
    (h9 : 0 ≤ form978 x)
    (h10 : form1068 x ≤ 0)
    (h11 : form1356 x ≤ 0)
    (h12 : form1486 x ≤ 0)
    (h13 : 0 ≤ form1504 x)
    (h14 : form1578 x ≤ 0)
    (h15 : form1733 x ≤ 0)
    : False := by
  unfold form1066 form734 form731 form729 form719 form689 form246 form808 form909 form978 form1068 form1356 form1486 form1504 form1578 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 3 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 2 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 2 * h12 + 1 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 705 would falsify these necessary sign disjuncts. -/
theorem conflict705 (x : Fin 35 → ℝ)
    (h0 : form1065 x < 0)
    (h1 : 0 < form1029 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form510 x)
    (h7 : 0 < form246 x)
    (h8 : form62 x < 0)
    (h9 : 0 < form41 x)
    (h10 : form1028 x ≤ 0)
    (h11 : 0 ≤ form1066 x)
    (h12 : form1076 x ≤ 0)
    (h13 : form1207 x ≤ 0)
    (h14 : 0 ≤ form1354 x)
    (h15 : form1733 x ≤ 0)
    : False := by
  unfold form1065 form1029 form719 form524 form522 form515 form510 form246 form62 form41 form1028 form1066 form1076 form1207 form1354 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 3 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 706 would falsify these necessary sign disjuncts. -/
theorem conflict706 (x : Fin 35 → ℝ)
    (h0 : form1044 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form519 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form246 x)
    (h10 : 0 < form179 x)
    (h11 : 0 ≤ form1066 x)
    (h12 : form1356 x ≤ 0)
    (h13 : form1401 x ≤ 0)
    (h14 : 0 ≤ form1504 x)
    (h15 : form1580 x ≤ 0)
    : False := by
  unfold form1044 form731 form729 form719 form717 form524 form522 form519 form515 form246 form179 form1066 form1356 form1401 form1504 form1580 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 3 * h5 + 3 * h6 + 3 * h7 + 2 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 2 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 707 would falsify these necessary sign disjuncts. -/
theorem conflict707 (x : Fin 35 → ℝ)
    (h0 : 0 < form1007 x)
    (h1 : 0 < form719 x)
    (h2 : 0 < form624 x)
    (h3 : 0 < form515 x)
    (h4 : form464 x < 0)
    (h5 : 0 < form463 x)
    (h6 : 0 < form429 x)
    (h7 : 0 < form246 x)
    (h8 : form132 x < 0)
    (h9 : form62 x < 0)
    (h10 : 0 ≤ form1065 x)
    (h11 : 0 ≤ form1124 x)
    (h12 : form1330 x ≤ 0)
    (h13 : form1486 x ≤ 0)
    (h14 : 0 ≤ form1704 x)
    (h15 : form1733 x ≤ 0)
    : False := by
  unfold form1007 form719 form624 form515 form464 form463 form429 form246 form132 form62 form1065 form1124 form1330 form1486 form1704 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 6 * h0 + 1 * h1 + 3 * h2 + 3 * h3 + 2 * h4 + 2 * h5 + 6 * h6 + 7 * h7 + 2 * h8 + 1 * h9 + 2 * h10 + 2 * h11 + 3 * h12 + 1 * h13 + 3 * h14 + 4 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 708 would falsify these necessary sign disjuncts. -/
theorem conflict708 (x : Fin 35 → ℝ)
    (h0 : form970 x < 0)
    (h1 : form955 x < 0)
    (h2 : form808 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form615 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form510 x)
    (h9 : 0 < form429 x)
    (h10 : 0 < form246 x)
    (h11 : 0 < form179 x)
    (h12 : form1028 x ≤ 0)
    (h13 : 0 ≤ form1504 x)
    (h14 : form1578 x ≤ 0)
    (h15 : form1733 x ≤ 0)
    : False := by
  unfold form970 form955 form808 form731 form719 form615 form524 form515 form510 form429 form246 form179 form1028 form1504 form1578 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 709 would falsify these necessary sign disjuncts. -/
theorem conflict709 (x : Fin 35 → ℝ)
    (h0 : form955 x < 0)
    (h1 : form808 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form615 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form510 x)
    (h8 : 0 < form429 x)
    (h9 : 0 < form246 x)
    (h10 : 0 < form179 x)
    (h11 : form970 x ≤ 0)
    (h12 : form1028 x ≤ 0)
    (h13 : 0 ≤ form1504 x)
    (h14 : form1578 x ≤ 0)
    (h15 : form1733 x ≤ 0)
    : False := by
  unfold form955 form808 form731 form719 form615 form524 form515 form510 form429 form246 form179 form970 form1028 form1504 form1578 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 710 would falsify these necessary sign disjuncts. -/
theorem conflict710 (x : Fin 35 → ℝ)
    (h0 : form955 x < 0)
    (h1 : form808 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form429 x)
    (h7 : 0 < form246 x)
    (h8 : 0 < form179 x)
    (h9 : 0 < form129 x)
    (h10 : form62 x < 0)
    (h11 : 0 < form41 x)
    (h12 : 0 ≤ form1378 x)
    (h13 : form1444 x ≤ 0)
    (h14 : 0 ≤ form1504 x)
    (h15 : form1733 x ≤ 0)
    : False := by
  unfold form955 form808 form731 form719 form524 form515 form429 form246 form179 form129 form62 form41 form1378 form1444 form1504 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 711 would falsify these necessary sign disjuncts. -/
theorem conflict711 (x : Fin 35 → ℝ)
    (h0 : form955 x < 0)
    (h1 : form808 x < 0)
    (h2 : 0 < form719 x)
    (h3 : 0 < form689 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form519 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form429 x)
    (h8 : 0 < form246 x)
    (h9 : 0 < form179 x)
    (h10 : form78 x < 0)
    (h11 : 0 ≤ form1060 x)
    (h12 : 0 ≤ form1504 x)
    (h13 : form1577 x ≤ 0)
    (h14 : 0 ≤ form1704 x)
    (h15 : form1733 x ≤ 0)
    : False := by
  unfold form955 form808 form719 form689 form524 form519 form515 form429 form246 form179 form78 form1060 form1504 form1577 form1704 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 4 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 3 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 2 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 712 would falsify these necessary sign disjuncts. -/
theorem conflict712 (x : Fin 35 → ℝ)
    (h0 : 0 < form909 x)
    (h1 : 0 < form734 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form689 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : form464 x < 0)
    (h8 : 0 < form429 x)
    (h9 : 0 < form179 x)
    (h10 : form62 x < 0)
    (h11 : 0 < form41 x)
    (h12 : 0 < form36 x)
    (h13 : 0 ≤ form1330 x)
    (h14 : form1332 x ≤ 0)
    (h15 : form1401 x ≤ 0)
    : False := by
  unfold form909 form734 form731 form719 form689 form524 form522 form464 form429 form179 form62 form41 form36 form1330 form1332 form1401 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 3 * h3 + 5 * h4 + 3 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 6 * h10 + 3 * h11 + 1 * h12 + 2 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 713 would falsify these necessary sign disjuncts. -/
theorem conflict713 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form689 x)
    (h2 : 0 < form624 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form519 x)
    (h6 : 0 < form515 x)
    (h7 : form464 x < 0)
    (h8 : 0 < form463 x)
    (h9 : 0 < form429 x)
    (h10 : 0 < form246 x)
    (h11 : form115 x < 0)
    (h12 : form78 x < 0)
    (h13 : form62 x < 0)
    (h14 : 0 < form41 x)
    (h15 : form1326 x ≤ 0)
    : False := by
  unfold form719 form689 form624 form524 form522 form519 form515 form464 form463 form429 form246 form115 form78 form62 form41 form1326 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 714 would falsify these necessary sign disjuncts. -/
theorem conflict714 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form689 x)
    (h2 : 0 < form624 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form519 x)
    (h6 : 0 < form515 x)
    (h7 : form464 x < 0)
    (h8 : 0 < form463 x)
    (h9 : 0 < form429 x)
    (h10 : 0 < form246 x)
    (h11 : form115 x < 0)
    (h12 : form78 x < 0)
    (h13 : form62 x < 0)
    (h14 : 0 < form41 x)
    (h15 : form1422 x ≤ 0)
    : False := by
  unfold form719 form689 form624 form524 form522 form519 form515 form464 form463 form429 form246 form115 form78 form62 form41 form1422 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 2 * h13 + 1 * h14 + 1 * h15
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 715 would falsify these necessary sign disjuncts. -/
theorem conflict715 (x : Fin 35 → ℝ)
    (h0 : form1734 x < 0)
    (h1 : form1225 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form620 x)
    (h5 : 0 < form615 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form510 x)
    (h8 : 0 < form463 x)
    (h9 : 0 < form429 x)
    (h10 : form62 x < 0)
    (h11 : 0 < form41 x)
    (h12 : form1028 x ≤ 0)
    (h13 : form1578 x ≤ 0)
    (h14 : 0 ≤ form1596 x)
    (h15 : form1684 x ≤ 0)
    (h16 : 0 ≤ form1733 x)
    : False := by
  unfold form1734 form1225 form731 form719 form620 form615 form524 form510 form463 form429 form62 form41 form1028 form1578 form1596 form1684 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 4 * h10 + 3 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 716 would falsify these necessary sign disjuncts. -/
theorem conflict716 (x : Fin 35 → ℝ)
    (h0 : form1734 x < 0)
    (h1 : 0 < form1066 x)
    (h2 : 0 < form978 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form429 x)
    (h8 : form404 x < 0)
    (h9 : 0 < form246 x)
    (h10 : form115 x < 0)
    (h11 : 0 ≤ form1065 x)
    (h12 : form1330 x ≤ 0)
    (h13 : form1356 x ≤ 0)
    (h14 : form1588 x ≤ 0)
    (h15 : 0 ≤ form1704 x)
    (h16 : form1733 x ≤ 0)
    : False := by
  unfold form1734 form1066 form978 form731 form729 form719 form524 form429 form404 form246 form115 form1065 form1330 form1356 form1588 form1704 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 3 * h1 + 2 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 1 * h6 + 4 * h7 + 1 * h8 + 5 * h9 + 3 * h10 + 2 * h11 + 2 * h12 + 1 * h13 + 1 * h14 + 3 * h15 + 2 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 717 would falsify these necessary sign disjuncts. -/
theorem conflict717 (x : Fin 35 → ℝ)
    (h0 : form1733 x < 0)
    (h1 : form940 x < 0)
    (h2 : 0 < form689 x)
    (h3 : 0 < form615 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form510 x)
    (h8 : 0 < form463 x)
    (h9 : 0 < form429 x)
    (h10 : form404 x < 0)
    (h11 : 0 < form246 x)
    (h12 : form78 x < 0)
    (h13 : form62 x < 0)
    (h14 : form1108 x ≤ 0)
    (h15 : 0 ≤ form1704 x)
    (h16 : 0 ≤ form1732 x)
    : False := by
  unfold form1733 form940 form689 form615 form524 form522 form515 form510 form463 form429 form404 form246 form78 form62 form1108 form1704 form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 3 * h4 + 3 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 718 would falsify these necessary sign disjuncts. -/
theorem conflict718 (x : Fin 35 → ℝ)
    (h0 : 0 < form1732 x)
    (h1 : form1461 x < 0)
    (h2 : form1046 x < 0)
    (h3 : 0 < form902 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form510 x)
    (h8 : form464 x < 0)
    (h9 : 0 < form463 x)
    (h10 : 0 < form429 x)
    (h11 : form132 x < 0)
    (h12 : form62 x < 0)
    (h13 : 0 ≤ form1044 x)
    (h14 : 0 ≤ form1068 x)
    (h15 : form1108 x ≤ 0)
    (h16 : form1733 x ≤ 0)
    : False := by
  unfold form1732 form1461 form1046 form902 form524 form522 form515 form510 form464 form463 form429 form132 form62 form1044 form1068 form1108 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 5 * h4 + 4 * h5 + 3 * h6 + 2 * h7 + 1 * h8 + 3 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 2 * h15 + 4 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 719 would falsify these necessary sign disjuncts. -/
theorem conflict719 (x : Fin 35 → ℝ)
    (h0 : 0 < form1732 x)
    (h1 : form1046 x < 0)
    (h2 : form955 x < 0)
    (h3 : form808 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form510 x)
    (h10 : 0 < form463 x)
    (h11 : 0 < form429 x)
    (h12 : 0 < form246 x)
    (h13 : 0 ≤ form1044 x)
    (h14 : form1578 x ≤ 0)
    (h15 : 0 ≤ form1727 x)
    (h16 : form1733 x ≤ 0)
    : False := by
  unfold form1732 form1046 form955 form808 form731 form719 form524 form522 form515 form510 form463 form429 form246 form1044 form1578 form1727 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 2 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 720 would falsify these necessary sign disjuncts. -/
theorem conflict720 (x : Fin 35 → ℝ)
    (h0 : 0 < form1732 x)
    (h1 : form1046 x < 0)
    (h2 : 0 < form902 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form510 x)
    (h7 : form464 x < 0)
    (h8 : 0 < form463 x)
    (h9 : 0 < form429 x)
    (h10 : form132 x < 0)
    (h11 : form62 x < 0)
    (h12 : 0 ≤ form1044 x)
    (h13 : 0 ≤ form1068 x)
    (h14 : form1108 x ≤ 0)
    (h15 : form1460 x ≤ 0)
    (h16 : form1733 x ≤ 0)
    : False := by
  unfold form1732 form1046 form902 form524 form522 form515 form510 form464 form463 form429 form132 form62 form1044 form1068 form1108 form1460 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 6 * h0 + 1 * h1 + 2 * h2 + 8 * h3 + 6 * h4 + 4 * h5 + 3 * h6 + 1 * h7 + 3 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 2 * h14 + 1 * h15 + 6 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 721 would falsify these necessary sign disjuncts. -/
theorem conflict721 (x : Fin 35 → ℝ)
    (h0 : 0 < form1732 x)
    (h1 : form1046 x < 0)
    (h2 : 0 < form902 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form510 x)
    (h7 : form464 x < 0)
    (h8 : 0 < form463 x)
    (h9 : 0 < form429 x)
    (h10 : form132 x < 0)
    (h11 : form62 x < 0)
    (h12 : 0 ≤ form1044 x)
    (h13 : 0 ≤ form1068 x)
    (h14 : form1108 x ≤ 0)
    (h15 : form1484 x ≤ 0)
    (h16 : form1733 x ≤ 0)
    : False := by
  unfold form1732 form1046 form902 form524 form522 form515 form510 form464 form463 form429 form132 form62 form1044 form1068 form1108 form1484 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 6 * h0 + 1 * h1 + 2 * h2 + 8 * h3 + 6 * h4 + 4 * h5 + 3 * h6 + 1 * h7 + 4 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 2 * h14 + 1 * h15 + 6 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 722 would falsify these necessary sign disjuncts. -/
theorem conflict722 (x : Fin 35 → ℝ)
    (h0 : 0 < form1732 x)
    (h1 : form1046 x < 0)
    (h2 : 0 < form524 x)
    (h3 : 0 < form522 x)
    (h4 : 0 < form510 x)
    (h5 : form464 x < 0)
    (h6 : 0 < form463 x)
    (h7 : 0 < form429 x)
    (h8 : form404 x < 0)
    (h9 : form132 x < 0)
    (h10 : form78 x < 0)
    (h11 : form62 x < 0)
    (h12 : 0 ≤ form1044 x)
    (h13 : form1108 x ≤ 0)
    (h14 : form1215 x ≤ 0)
    (h15 : 0 ≤ form1449 x)
    (h16 : form1733 x ≤ 0)
    : False := by
  unfold form1732 form1046 form524 form522 form510 form464 form463 form429 form404 form132 form78 form62 form1044 form1108 form1215 form1449 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 723 would falsify these necessary sign disjuncts. -/
theorem conflict723 (x : Fin 35 → ℝ)
    (h0 : 0 < form1732 x)
    (h1 : form1024 x < 0)
    (h2 : form793 x < 0)
    (h3 : 0 < form620 x)
    (h4 : 0 < form615 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form510 x)
    (h7 : 0 < form463 x)
    (h8 : 0 < form246 x)
    (h9 : 0 ≤ form1066 x)
    (h10 : form1068 x ≤ 0)
    (h11 : form1108 x ≤ 0)
    (h12 : 0 ≤ form1191 x)
    (h13 : form1486 x ≤ 0)
    (h14 : 0 ≤ form1504 x)
    (h15 : form1578 x ≤ 0)
    (h16 : form1733 x ≤ 0)
    : False := by
  unfold form1732 form1024 form793 form620 form615 form515 form510 form463 form246 form1066 form1068 form1108 form1191 form1486 form1504 form1578 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 8 * h2 + 2 * h3 + 2 * h4 + 3 * h5 + 2 * h6 + 3 * h7 + 4 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 2 * h13 + 2 * h14 + 2 * h15 + 4 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 724 would falsify these necessary sign disjuncts. -/
theorem conflict724 (x : Fin 35 → ℝ)
    (h0 : 0 < form1732 x)
    (h1 : form955 x < 0)
    (h2 : form808 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form463 x)
    (h8 : 0 < form429 x)
    (h9 : 0 < form246 x)
    (h10 : form62 x < 0)
    (h11 : 0 < form41 x)
    (h12 : 0 ≤ form1044 x)
    (h13 : 0 ≤ form1207 x)
    (h14 : form1356 x ≤ 0)
    (h15 : 0 ≤ form1504 x)
    (h16 : form1578 x ≤ 0)
    : False := by
  unfold form1732 form955 form808 form731 form719 form524 form515 form463 form429 form246 form62 form41 form1044 form1207 form1356 form1504 form1578 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 3 * h1 + 6 * h2 + 3 * h3 + 2 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 2 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 725 would falsify these necessary sign disjuncts. -/
theorem conflict725 (x : Fin 35 → ℝ)
    (h0 : 0 < form1732 x)
    (h1 : form955 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form286 x)
    (h7 : 0 < form246 x)
    (h8 : 0 < form129 x)
    (h9 : 0 < form41 x)
    (h10 : form1028 x ≤ 0)
    (h11 : 0 ≤ form1066 x)
    (h12 : form1076 x ≤ 0)
    (h13 : form1486 x ≤ 0)
    (h14 : 0 ≤ form1504 x)
    (h15 : form1578 x ≤ 0)
    (h16 : form1733 x ≤ 0)
    : False := by
  unfold form1732 form955 form731 form719 form524 form515 form286 form246 form129 form41 form1028 form1066 form1076 form1486 form1504 form1578 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 2 * h13 + 1 * h14 + 1 * h15 + 2 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 726 would falsify these necessary sign disjuncts. -/
theorem conflict726 (x : Fin 35 → ℝ)
    (h0 : 0 < form1732 x)
    (h1 : form924 x < 0)
    (h2 : 0 < form734 x)
    (h3 : 0 < form689 x)
    (h4 : 0 < form620 x)
    (h5 : 0 < form615 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form510 x)
    (h8 : 0 < form246 x)
    (h9 : 0 ≤ form808 x)
    (h10 : 0 ≤ form843 x)
    (h11 : 0 ≤ form909 x)
    (h12 : 0 ≤ form1191 x)
    (h13 : form1252 x ≤ 0)
    (h14 : 0 ≤ form1504 x)
    (h15 : form1578 x ≤ 0)
    (h16 : form1733 x ≤ 0)
    : False := by
  unfold form1732 form924 form734 form689 form620 form615 form515 form510 form246 form808 form843 form909 form1191 form1252 form1504 form1578 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 2 * h3 + 2 * h4 + 3 * h5 + 1 * h6 + 3 * h7 + 2 * h8 + 4 * h9 + 2 * h10 + 2 * h11 + 3 * h12 + 5 * h13 + 1 * h14 + 1 * h15 + 2 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 727 would falsify these necessary sign disjuncts. -/
theorem conflict727 (x : Fin 35 → ℝ)
    (h0 : 0 < form1732 x)
    (h1 : form922 x < 0)
    (h2 : 0 < form734 x)
    (h3 : 0 < form689 x)
    (h4 : 0 < form620 x)
    (h5 : 0 < form615 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form510 x)
    (h8 : 0 < form246 x)
    (h9 : 0 ≤ form808 x)
    (h10 : 0 ≤ form843 x)
    (h11 : 0 ≤ form909 x)
    (h12 : 0 ≤ form1191 x)
    (h13 : form1252 x ≤ 0)
    (h14 : 0 ≤ form1504 x)
    (h15 : form1578 x ≤ 0)
    (h16 : form1733 x ≤ 0)
    : False := by
  unfold form1732 form922 form734 form689 form620 form615 form515 form510 form246 form808 form843 form909 form1191 form1252 form1504 form1578 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 3 * h3 + 2 * h4 + 3 * h5 + 1 * h6 + 3 * h7 + 2 * h8 + 4 * h9 + 2 * h10 + 2 * h11 + 3 * h12 + 5 * h13 + 1 * h14 + 1 * h15 + 2 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 728 would falsify these necessary sign disjuncts. -/
theorem conflict728 (x : Fin 35 → ℝ)
    (h0 : 0 < form1732 x)
    (h1 : form793 x < 0)
    (h2 : 0 < form620 x)
    (h3 : 0 < form615 x)
    (h4 : 0 < form515 x)
    (h5 : 0 < form510 x)
    (h6 : 0 < form463 x)
    (h7 : 0 < form246 x)
    (h8 : form1024 x ≤ 0)
    (h9 : 0 ≤ form1066 x)
    (h10 : form1068 x ≤ 0)
    (h11 : form1108 x ≤ 0)
    (h12 : 0 ≤ form1191 x)
    (h13 : form1486 x ≤ 0)
    (h14 : 0 ≤ form1504 x)
    (h15 : form1578 x ≤ 0)
    (h16 : form1733 x ≤ 0)
    : False := by
  unfold form1732 form793 form620 form615 form515 form510 form463 form246 form1024 form1066 form1068 form1108 form1191 form1486 form1504 form1578 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 8 * h1 + 2 * h2 + 2 * h3 + 3 * h4 + 2 * h5 + 3 * h6 + 4 * h7 + 2 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 2 * h13 + 2 * h14 + 2 * h15 + 4 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 729 would falsify these necessary sign disjuncts. -/
theorem conflict729 (x : Fin 35 → ℝ)
    (h0 : 0 < form1732 x)
    (h1 : 0 < form734 x)
    (h2 : 0 < form689 x)
    (h3 : 0 < form620 x)
    (h4 : 0 < form615 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form510 x)
    (h7 : 0 < form246 x)
    (h8 : 0 ≤ form808 x)
    (h9 : 0 ≤ form843 x)
    (h10 : 0 ≤ form909 x)
    (h11 : form922 x ≤ 0)
    (h12 : 0 ≤ form1191 x)
    (h13 : form1252 x ≤ 0)
    (h14 : 0 ≤ form1504 x)
    (h15 : form1578 x ≤ 0)
    (h16 : form1733 x ≤ 0)
    : False := by
  unfold form1732 form734 form689 form620 form615 form515 form510 form246 form808 form843 form909 form922 form1191 form1252 form1504 form1578 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 3 * h2 + 2 * h3 + 3 * h4 + 1 * h5 + 3 * h6 + 2 * h7 + 4 * h8 + 2 * h9 + 2 * h10 + 1 * h11 + 3 * h12 + 5 * h13 + 1 * h14 + 1 * h15 + 2 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 730 would falsify these necessary sign disjuncts. -/
theorem conflict730 (x : Fin 35 → ℝ)
    (h0 : form1650 x < 0)
    (h1 : 0 < form734 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form519 x)
    (h6 : 0 < form515 x)
    (h7 : form301 x < 0)
    (h8 : form278 x < 0)
    (h9 : 0 < form246 x)
    (h10 : form132 x < 0)
    (h11 : form62 x < 0)
    (h12 : 0 ≤ form1044 x)
    (h13 : 0 ≤ form1068 x)
    (h14 : form1108 x ≤ 0)
    (h15 : 0 ≤ form1207 x)
    (h16 : 0 ≤ form1649 x)
    : False := by
  unfold form1650 form734 form731 form719 form524 form519 form515 form301 form278 form246 form132 form62 form1044 form1068 form1108 form1207 form1649 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 731 would falsify these necessary sign disjuncts. -/
theorem conflict731 (x : Fin 35 → ℝ)
    (h0 : 0 < form1596 x)
    (h1 : 0 < form719 x)
    (h2 : 0 < form620 x)
    (h3 : 0 < form615 x)
    (h4 : 0 < form510 x)
    (h5 : 0 < form429 x)
    (h6 : form96 x < 0)
    (h7 : form62 x < 0)
    (h8 : 0 < form41 x)
    (h9 : form1028 x ≤ 0)
    (h10 : 0 ≤ form1340 x)
    (h11 : 0 ≤ form1378 x)
    (h12 : form1425 x ≤ 0)
    (h13 : form1486 x ≤ 0)
    (h14 : form1604 x ≤ 0)
    (h15 : 0 ≤ form1733 x)
    (h16 : 0 ≤ form1796 x)
    : False := by
  unfold form1596 form719 form620 form615 form510 form429 form96 form62 form41 form1028 form1340 form1378 form1425 form1486 form1604 form1733 form1796 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 2 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 732 would falsify these necessary sign disjuncts. -/
theorem conflict732 (x : Fin 35 → ℝ)
    (h0 : 0 < form1577 x)
    (h1 : form1401 x < 0)
    (h2 : 0 < form1101 x)
    (h3 : form1037 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form510 x)
    (h10 : 0 < form504 x)
    (h11 : 0 < form429 x)
    (h12 : 0 < form179 x)
    (h13 : form62 x < 0)
    (h14 : 0 < form41 x)
    (h15 : 0 ≤ form1425 x)
    (h16 : form1578 x ≤ 0)
    : False := by
  unfold form1577 form1401 form1101 form1037 form731 form719 form524 form522 form515 form510 form504 form429 form179 form62 form41 form1425 form1578 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 2 * h6 + 2 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 3 * h13 + 2 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 733 would falsify these necessary sign disjuncts. -/
theorem conflict733 (x : Fin 35 → ℝ)
    (h0 : 0 < form1577 x)
    (h1 : form1336 x < 0)
    (h2 : 0 < form1239 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form463 x)
    (h9 : 0 < form429 x)
    (h10 : 0 < form179 x)
    (h11 : 0 < form129 x)
    (h12 : form62 x < 0)
    (h13 : 0 < form41 x)
    (h14 : form1332 x ≤ 0)
    (h15 : form1578 x ≤ 0)
    (h16 : 0 ≤ form1733 x)
    : False := by
  unfold form1577 form1336 form1239 form731 form719 form717 form524 form522 form463 form429 form179 form129 form62 form41 form1332 form1578 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 3 * h0 + 1 * h1 + 1 * h2 + 3 * h3 + 2 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 2 * h10 + 2 * h11 + 5 * h12 + 4 * h13 + 1 * h14 + 1 * h15 + 2 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 734 would falsify these necessary sign disjuncts. -/
theorem conflict734 (x : Fin 35 → ℝ)
    (h0 : 0 < form1577 x)
    (h1 : form955 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form429 x)
    (h7 : 0 < form246 x)
    (h8 : form62 x < 0)
    (h9 : 0 < form41 x)
    (h10 : 0 ≤ form1044 x)
    (h11 : 0 ≤ form1183 x)
    (h12 : form1356 x ≤ 0)
    (h13 : 0 ≤ form1378 x)
    (h14 : form1425 x ≤ 0)
    (h15 : form1578 x ≤ 0)
    (h16 : form1733 x ≤ 0)
    : False := by
  unfold form1577 form955 form731 form719 form524 form515 form429 form246 form62 form41 form1044 form1183 form1356 form1378 form1425 form1578 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 7 * h0 + 2 * h1 + 9 * h2 + 6 * h3 + 4 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 6 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 2 * h13 + 2 * h14 + 6 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 735 would falsify these necessary sign disjuncts. -/
theorem conflict735 (x : Fin 35 → ℝ)
    (h0 : 0 < form1576 x)
    (h1 : 0 < form1575 x)
    (h2 : 0 < form1436 x)
    (h3 : form1201 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form714 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form246 x)
    (h9 : 0 < form175 x)
    (h10 : form62 x < 0)
    (h11 : form1356 x ≤ 0)
    (h12 : 0 ≤ form1401 x)
    (h13 : form1578 x ≤ 0)
    (h14 : form1580 x ≤ 0)
    (h15 : 0 ≤ form1685 x)
    (h16 : 0 ≤ form1732 x)
    : False := by
  unfold form1576 form1575 form1436 form1201 form731 form714 form524 form515 form246 form175 form62 form1356 form1401 form1578 form1580 form1685 form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 7 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 5 * h6 + 4 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 3 * h11 + 5 * h12 + 3 * h13 + 4 * h14 + 2 * h15 + 4 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 736 would falsify these necessary sign disjuncts. -/
theorem conflict736 (x : Fin 35 → ℝ)
    (h0 : 0 < form1576 x)
    (h1 : form1201 x < 0)
    (h2 : form976 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form246 x)
    (h8 : 0 < form179 x)
    (h9 : form62 x < 0)
    (h10 : 0 < form41 x)
    (h11 : 0 ≤ form1207 x)
    (h12 : 0 ≤ form1401 x)
    (h13 : form1462 x ≤ 0)
    (h14 : form1578 x ≤ 0)
    (h15 : form1596 x ≤ 0)
    (h16 : 0 ≤ form1676 x)
    : False := by
  unfold form1576 form1201 form976 form731 form719 form524 form515 form246 form179 form62 form41 form1207 form1401 form1462 form1578 form1596 form1676 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 1 * h6 + 2 * h7 + 2 * h8 + 3 * h9 + 1 * h10 + 1 * h11 + 3 * h12 + 1 * h13 + 3 * h14 + 2 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 737 would falsify these necessary sign disjuncts. -/
theorem conflict737 (x : Fin 35 → ℝ)
    (h0 : 0 < form1480 x)
    (h1 : 0 < form624 x)
    (h2 : 0 < form620 x)
    (h3 : 0 < form615 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form519 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form510 x)
    (h9 : form464 x < 0)
    (h10 : 0 < form463 x)
    (h11 : 0 < form429 x)
    (h12 : 0 < form246 x)
    (h13 : 0 < form179 x)
    (h14 : form62 x < 0)
    (h15 : 0 < form41 x)
    (h16 : form1348 x ≤ 0)
    : False := by
  unfold form1480 form624 form620 form615 form524 form522 form519 form515 form510 form464 form463 form429 form246 form179 form62 form41 form1348 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 738 would falsify these necessary sign disjuncts. -/
theorem conflict738 (x : Fin 35 → ℝ)
    (h0 : form1462 x < 0)
    (h1 : form1225 x < 0)
    (h2 : 0 < form1024 x)
    (h3 : form955 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form463 x)
    (h8 : 0 < form429 x)
    (h9 : 0 < form246 x)
    (h10 : form62 x < 0)
    (h11 : 0 ≤ form1207 x)
    (h12 : form1356 x ≤ 0)
    (h13 : 0 ≤ form1425 x)
    (h14 : form1578 x ≤ 0)
    (h15 : 0 ≤ form1596 x)
    (h16 : 0 ≤ form1733 x)
    : False := by
  unfold form1462 form1225 form1024 form955 form731 form719 form524 form463 form429 form246 form62 form1207 form1356 form1425 form1578 form1596 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 3 * h1 + 2 * h2 + 2 * h3 + 5 * h4 + 3 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 3 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 739 would falsify these necessary sign disjuncts. -/
theorem conflict739 (x : Fin 35 → ℝ)
    (h0 : form1461 x < 0)
    (h1 : form1225 x < 0)
    (h2 : 0 < form1191 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form620 x)
    (h6 : 0 < form615 x)
    (h7 : 0 < form524 x)
    (h8 : 0 < form515 x)
    (h9 : form62 x < 0)
    (h10 : 0 < form41 x)
    (h11 : 0 ≤ form1378 x)
    (h12 : 0 ≤ form1425 x)
    (h13 : form1486 x ≤ 0)
    (h14 : form1578 x ≤ 0)
    (h15 : 0 ≤ form1685 x)
    (h16 : form1733 x ≤ 0)
    : False := by
  unfold form1461 form1225 form1191 form731 form719 form620 form615 form524 form515 form62 form41 form1378 form1425 form1486 form1578 form1685 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 8 * h1 + 4 * h2 + 8 * h3 + 3 * h4 + 2 * h5 + 2 * h6 + 8 * h7 + 1 * h8 + 10 * h9 + 3 * h10 + 2 * h11 + 7 * h12 + 1 * h13 + 7 * h14 + 3 * h15 + 2 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 740 would falsify these necessary sign disjuncts. -/
theorem conflict740 (x : Fin 35 → ℝ)
    (h0 : form1449 x < 0)
    (h1 : form1225 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form515 x)
    (h7 : form62 x < 0)
    (h8 : 0 < form41 x)
    (h9 : form1044 x ≤ 0)
    (h10 : 0 ≤ form1378 x)
    (h11 : 0 ≤ form1425 x)
    (h12 : 0 ≤ form1433 x)
    (h13 : form1578 x ≤ 0)
    (h14 : form1604 x ≤ 0)
    (h15 : form1733 x ≤ 0)
    (h16 : 0 ≤ form1796 x)
    : False := by
  unfold form1449 form1225 form731 form719 form524 form522 form515 form62 form41 form1044 form1378 form1425 form1433 form1578 form1604 form1733 form1796 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 4 * h1 + 4 * h2 + 3 * h3 + 6 * h4 + 2 * h5 + 1 * h6 + 5 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 4 * h11 + 1 * h12 + 4 * h13 + 1 * h14 + 3 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 741 would falsify these necessary sign disjuncts. -/
theorem conflict741 (x : Fin 35 → ℝ)
    (h0 : form1421 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form689 x)
    (h3 : 0 < form624 x)
    (h4 : 0 < form620 x)
    (h5 : 0 < form615 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form519 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form510 x)
    (h10 : 0 < form504 x)
    (h11 : 0 < form463 x)
    (h12 : 0 < form429 x)
    (h13 : 0 < form246 x)
    (h14 : form115 x < 0)
    (h15 : form78 x < 0)
    (h16 : form62 x < 0)
    : False := by
  unfold form1421 form719 form689 form624 form620 form615 form522 form519 form515 form510 form504 form463 form429 form246 form115 form78 form62 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 2 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 742 would falsify these necessary sign disjuncts. -/
theorem conflict742 (x : Fin 35 → ℝ)
    (h0 : 0 < form1353 x)
    (h1 : form955 x < 0)
    (h2 : form808 x < 0)
    (h3 : 0 < form719 x)
    (h4 : 0 < form689 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form519 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form316 x)
    (h9 : 0 < form246 x)
    (h10 : form115 x < 0)
    (h11 : form78 x < 0)
    (h12 : 0 ≤ form1044 x)
    (h13 : form1108 x ≤ 0)
    (h14 : 0 ≤ form1378 x)
    (h15 : 0 ≤ form1527 x)
    (h16 : form1612 x ≤ 0)
    : False := by
  unfold form1353 form955 form808 form719 form689 form524 form519 form515 form316 form246 form115 form78 form1044 form1108 form1378 form1527 form1612 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 3 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 2 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 743 would falsify these necessary sign disjuncts. -/
theorem conflict743 (x : Fin 35 → ℝ)
    (h0 : form1330 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form624 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form515 x)
    (h5 : form464 x < 0)
    (h6 : 0 < form429 x)
    (h7 : 0 < form246 x)
    (h8 : 0 < form179 x)
    (h9 : form132 x < 0)
    (h10 : form115 x < 0)
    (h11 : form62 x < 0)
    (h12 : 0 ≤ form1066 x)
    (h13 : 0 ≤ form1076 x)
    (h14 : 0 ≤ form1207 x)
    (h15 : form1356 x ≤ 0)
    (h16 : form1460 x ≤ 0)
    : False := by
  unfold form1330 form719 form624 form524 form515 form464 form429 form246 form179 form132 form115 form62 form1066 form1076 form1207 form1356 form1460 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 4 * h1 + 1 * h2 + 3 * h3 + 1 * h4 + 3 * h5 + 3 * h6 + 6 * h7 + 2 * h8 + 3 * h9 + 2 * h10 + 3 * h11 + 4 * h12 + 1 * h13 + 2 * h14 + 2 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 744 would falsify these necessary sign disjuncts. -/
theorem conflict744 (x : Fin 35 → ℝ)
    (h0 : form1330 x < 0)
    (h1 : 0 < form719 x)
    (h2 : form464 x < 0)
    (h3 : 0 < form463 x)
    (h4 : 0 < form429 x)
    (h5 : 0 < form246 x)
    (h6 : 0 < form179 x)
    (h7 : form132 x < 0)
    (h8 : form115 x < 0)
    (h9 : form62 x < 0)
    (h10 : 0 < form41 x)
    (h11 : 0 ≤ form1044 x)
    (h12 : 0 ≤ form1066 x)
    (h13 : 0 ≤ form1207 x)
    (h14 : form1356 x ≤ 0)
    (h15 : form1596 x ≤ 0)
    (h16 : 0 ≤ form1733 x)
    : False := by
  unfold form1330 form719 form464 form463 form429 form246 form179 form132 form115 form62 form41 form1044 form1066 form1207 form1356 form1596 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 1 * h3 + 2 * h4 + 3 * h5 + 1 * h6 + 3 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 2 * h13 + 2 * h14 + 1 * h15 + 2 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 745 would falsify these necessary sign disjuncts. -/
theorem conflict745 (x : Fin 35 → ℝ)
    (h0 : form1225 x < 0)
    (h1 : form955 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form463 x)
    (h6 : form62 x < 0)
    (h7 : 0 < form41 x)
    (h8 : form1028 x ≤ 0)
    (h9 : form1207 x ≤ 0)
    (h10 : form1340 x ≤ 0)
    (h11 : 0 ≤ form1425 x)
    (h12 : 0 ≤ form1449 x)
    (h13 : form1578 x ≤ 0)
    (h14 : 0 ≤ form1596 x)
    (h15 : 0 ≤ form1676 x)
    (h16 : form1733 x ≤ 0)
    : False := by
  unfold form1225 form955 form731 form719 form524 form463 form62 form41 form1028 form1207 form1340 form1425 form1449 form1578 form1596 form1676 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 5 * h0 + 1 * h1 + 6 * h2 + 3 * h3 + 3 * h4 + 1 * h5 + 5 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 3 * h11 + 1 * h12 + 4 * h13 + 1 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 746 would falsify these necessary sign disjuncts. -/
theorem conflict746 (x : Fin 35 → ℝ)
    (h0 : form1225 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form246 x)
    (h7 : form62 x < 0)
    (h8 : 0 < form41 x)
    (h9 : form1044 x ≤ 0)
    (h10 : 0 ≤ form1065 x)
    (h11 : 0 ≤ form1425 x)
    (h12 : form1486 x ≤ 0)
    (h13 : 0 ≤ form1510 x)
    (h14 : form1578 x ≤ 0)
    (h15 : form1685 x ≤ 0)
    (h16 : form1733 x ≤ 0)
    : False := by
  unfold form1225 form731 form719 form524 form522 form515 form246 form62 form41 form1044 form1065 form1425 form1486 form1510 form1578 form1685 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 10 * h0 + 10 * h1 + 5 * h2 + 4 * h3 + 2 * h4 + 3 * h5 + 4 * h6 + 6 * h7 + 1 * h8 + 2 * h9 + 4 * h10 + 9 * h11 + 1 * h12 + 2 * h13 + 9 * h14 + 1 * h15 + 4 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 747 would falsify these necessary sign disjuncts. -/
theorem conflict747 (x : Fin 35 → ℝ)
    (h0 : form1201 x < 0)
    (h1 : form1037 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form510 x)
    (h7 : 0 < form504 x)
    (h8 : 0 < form179 x)
    (h9 : form62 x < 0)
    (h10 : 0 < form6 x)
    (h11 : 0 ≤ form1084 x)
    (h12 : form1340 x ≤ 0)
    (h13 : 0 ≤ form1401 x)
    (h14 : form1578 x ≤ 0)
    (h15 : 0 ≤ form1604 x)
    (h16 : form1732 x ≤ 0)
    : False := by
  unfold form1201 form1037 form731 form719 form524 form522 form510 form504 form179 form62 form6 form1084 form1340 form1401 form1578 form1604 form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 2 * h1 + 4 * h2 + 1 * h3 + 3 * h4 + 2 * h5 + 2 * h6 + 2 * h7 + 2 * h8 + 5 * h9 + 2 * h10 + 2 * h11 + 2 * h12 + 3 * h13 + 3 * h14 + 2 * h15 + 2 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 748 would falsify these necessary sign disjuncts. -/
theorem conflict748 (x : Fin 35 → ℝ)
    (h0 : form1201 x < 0)
    (h1 : form955 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form429 x)
    (h7 : 0 < form229 x)
    (h8 : form62 x < 0)
    (h9 : 0 < form41 x)
    (h10 : 0 ≤ form1044 x)
    (h11 : 0 ≤ form1207 x)
    (h12 : form1340 x ≤ 0)
    (h13 : form1378 x ≤ 0)
    (h14 : 0 ≤ form1401 x)
    (h15 : form1578 x ≤ 0)
    (h16 : 0 ≤ form1732 x)
    : False := by
  unfold form1201 form955 form731 form719 form524 form522 form429 form229 form62 form41 form1044 form1207 form1340 form1378 form1401 form1578 form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 4 * h0 + 2 * h1 + 6 * h2 + 2 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 4 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 2 * h14 + 3 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 749 would falsify these necessary sign disjuncts. -/
theorem conflict749 (x : Fin 35 → ℝ)
    (h0 : 0 < form1069 x)
    (h1 : 0 < form719 x)
    (h2 : 0 < form689 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form519 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form510 x)
    (h7 : form278 x < 0)
    (h8 : 0 < form246 x)
    (h9 : form115 x < 0)
    (h10 : 0 ≤ form1044 x)
    (h11 : form1108 x ≤ 0)
    (h12 : 0 ≤ form1330 x)
    (h13 : 0 ≤ form1378 x)
    (h14 : 0 ≤ form1449 x)
    (h15 : 0 ≤ form1527 x)
    (h16 : form1612 x ≤ 0)
    : False := by
  unfold form1069 form719 form689 form524 form519 form515 form510 form278 form246 form115 form1044 form1108 form1330 form1378 form1449 form1527 form1612 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 9 * h1 + 4 * h2 + 3 * h3 + 8 * h4 + 5 * h5 + 1 * h6 + 1 * h7 + 4 * h8 + 7 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 4 * h13 + 1 * h14 + 3 * h15 + 5 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 750 would falsify these necessary sign disjuncts. -/
theorem conflict750 (x : Fin 35 → ℝ)
    (h0 : 0 < form1066 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form429 x)
    (h7 : 0 < form246 x)
    (h8 : 0 < form179 x)
    (h9 : 0 < form175 x)
    (h10 : form62 x < 0)
    (h11 : 0 ≤ form955 x)
    (h12 : 0 ≤ form1183 x)
    (h13 : form1356 x ≤ 0)
    (h14 : form1486 x ≤ 0)
    (h15 : form1578 x ≤ 0)
    (h16 : form1733 x ≤ 0)
    : False := by
  unfold form1066 form729 form719 form717 form524 form522 form429 form246 form179 form175 form62 form955 form1183 form1356 form1486 form1578 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 5 * h0 + 2 * h1 + 3 * h2 + 2 * h3 + 8 * h4 + 3 * h5 + 1 * h6 + 4 * h7 + 2 * h8 + 1 * h9 + 3 * h10 + 2 * h11 + 1 * h12 + 3 * h13 + 2 * h14 + 1 * h15 + 2 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 751 would falsify these necessary sign disjuncts. -/
theorem conflict751 (x : Fin 35 → ℝ)
    (h0 : 0 < form1066 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form429 x)
    (h7 : 0 < form246 x)
    (h8 : 0 < form179 x)
    (h9 : 0 < form175 x)
    (h10 : form62 x < 0)
    (h11 : 0 ≤ form955 x)
    (h12 : 0 ≤ form1207 x)
    (h13 : form1356 x ≤ 0)
    (h14 : form1486 x ≤ 0)
    (h15 : form1578 x ≤ 0)
    (h16 : form1733 x ≤ 0)
    : False := by
  unfold form1066 form729 form719 form717 form524 form522 form429 form246 form179 form175 form62 form955 form1207 form1356 form1486 form1578 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 3 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 5 * h4 + 2 * h5 + 1 * h6 + 3 * h7 + 2 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 2 * h13 + 2 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 752 would falsify these necessary sign disjuncts. -/
theorem conflict752 (x : Fin 35 → ℝ)
    (h0 : form1065 x < 0)
    (h1 : form1046 x < 0)
    (h2 : 0 < form996 x)
    (h3 : 0 < form734 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form510 x)
    (h7 : 0 < form429 x)
    (h8 : 0 < form246 x)
    (h9 : 0 ≤ form808 x)
    (h10 : 0 ≤ form909 x)
    (h11 : 0 ≤ form955 x)
    (h12 : 0 ≤ form1044 x)
    (h13 : 0 ≤ form1066 x)
    (h14 : 0 ≤ form1068 x)
    (h15 : form1252 x ≤ 0)
    (h16 : form1733 x ≤ 0)
    : False := by
  unfold form1065 form1046 form996 form734 form719 form524 form510 form429 form246 form808 form909 form955 form1044 form1066 form1068 form1252 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 2 * h13 + 1 * h14 + 2 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 753 would falsify these necessary sign disjuncts. -/
theorem conflict753 (x : Fin 35 → ℝ)
    (h0 : form1024 x < 0)
    (h1 : 0 < form729 x)
    (h2 : 0 < form717 x)
    (h3 : 0 < form624 x)
    (h4 : 0 < form620 x)
    (h5 : 0 < form615 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form510 x)
    (h9 : 0 < form41 x)
    (h10 : 0 ≤ form956 x)
    (h11 : form1340 x ≤ 0)
    (h12 : form1370 x ≤ 0)
    (h13 : form1480 x ≤ 0)
    (h14 : 0 ≤ form1551 x)
    (h15 : 0 ≤ form1604 x)
    (h16 : form1733 x ≤ 0)
    : False := by
  unfold form1024 form729 form717 form624 form620 form615 form522 form515 form510 form41 form956 form1340 form1370 form1480 form1551 form1604 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 6 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 2 * h14 + 1 * h15 + 3 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 754 would falsify these necessary sign disjuncts. -/
theorem conflict754 (x : Fin 35 → ℝ)
    (h0 : form955 x < 0)
    (h1 : form833 x < 0)
    (h2 : form808 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form429 x)
    (h8 : 0 < form246 x)
    (h9 : 0 < form129 x)
    (h10 : form62 x < 0)
    (h11 : 0 < form41 x)
    (h12 : 0 ≤ form1044 x)
    (h13 : 0 ≤ form1066 x)
    (h14 : form1076 x ≤ 0)
    (h15 : form1356 x ≤ 0)
    (h16 : 0 ≤ form1504 x)
    : False := by
  unfold form955 form833 form808 form731 form719 form717 form524 form429 form246 form129 form62 form41 form1044 form1066 form1076 form1356 form1504 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 2 * h13 + 1 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 755 would falsify these necessary sign disjuncts. -/
theorem conflict755 (x : Fin 35 → ℝ)
    (h0 : form955 x < 0)
    (h1 : form808 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form429 x)
    (h7 : 0 < form246 x)
    (h8 : 0 < form129 x)
    (h9 : form62 x < 0)
    (h10 : 0 < form41 x)
    (h11 : form833 x ≤ 0)
    (h12 : 0 ≤ form1044 x)
    (h13 : 0 ≤ form1066 x)
    (h14 : form1076 x ≤ 0)
    (h15 : form1356 x ≤ 0)
    (h16 : 0 ≤ form1504 x)
    : False := by
  unfold form955 form808 form731 form719 form717 form524 form429 form246 form129 form62 form41 form833 form1044 form1066 form1076 form1356 form1504 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 2 * h13 + 1 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 756 would falsify these necessary sign disjuncts. -/
theorem conflict756 (x : Fin 35 → ℝ)
    (h0 : form955 x < 0)
    (h1 : form808 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form429 x)
    (h7 : 0 < form246 x)
    (h8 : 0 < form179 x)
    (h9 : form62 x < 0)
    (h10 : 0 < form41 x)
    (h11 : form1028 x ≤ 0)
    (h12 : 0 ≤ form1066 x)
    (h13 : 0 ≤ form1068 x)
    (h14 : 0 ≤ form1504 x)
    (h15 : form1578 x ≤ 0)
    (h16 : form1733 x ≤ 0)
    : False := by
  unfold form955 form808 form731 form719 form524 form515 form429 form246 form179 form62 form41 form1028 form1066 form1068 form1504 form1578 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 4 * h1 + 1 * h2 + 1 * h3 + 3 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 757 would falsify these necessary sign disjuncts. -/
theorem conflict757 (x : Fin 35 → ℝ)
    (h0 : form955 x < 0)
    (h1 : form808 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form429 x)
    (h7 : 0 < form246 x)
    (h8 : 0 < form179 x)
    (h9 : form62 x < 0)
    (h10 : 0 < form41 x)
    (h11 : form1028 x ≤ 0)
    (h12 : 0 ≤ form1068 x)
    (h13 : 0 ≤ form1378 x)
    (h14 : 0 ≤ form1504 x)
    (h15 : form1578 x ≤ 0)
    (h16 : form1733 x ≤ 0)
    : False := by
  unfold form955 form808 form731 form719 form524 form515 form429 form246 form179 form62 form41 form1028 form1068 form1378 form1504 form1578 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 4 * h1 + 1 * h2 + 1 * h3 + 3 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 758 would falsify these necessary sign disjuncts. -/
theorem conflict758 (x : Fin 35 → ℝ)
    (h0 : form955 x < 0)
    (h1 : form808 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form429 x)
    (h7 : 0 < form246 x)
    (h8 : 0 < form179 x)
    (h9 : form62 x < 0)
    (h10 : 0 < form41 x)
    (h11 : form1028 x ≤ 0)
    (h12 : 0 ≤ form1100 x)
    (h13 : 0 ≤ form1378 x)
    (h14 : 0 ≤ form1504 x)
    (h15 : form1578 x ≤ 0)
    (h16 : form1733 x ≤ 0)
    : False := by
  unfold form955 form808 form731 form719 form524 form515 form429 form246 form179 form62 form41 form1028 form1100 form1378 form1504 form1578 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 4 * h1 + 1 * h2 + 1 * h3 + 3 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 759 would falsify these necessary sign disjuncts. -/
theorem conflict759 (x : Fin 35 → ℝ)
    (h0 : form955 x < 0)
    (h1 : form808 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form429 x)
    (h7 : 0 < form246 x)
    (h8 : 0 < form179 x)
    (h9 : form62 x < 0)
    (h10 : 0 < form41 x)
    (h11 : form1036 x ≤ 0)
    (h12 : 0 ≤ form1066 x)
    (h13 : 0 ≤ form1076 x)
    (h14 : 0 ≤ form1504 x)
    (h15 : form1578 x ≤ 0)
    (h16 : form1733 x ≤ 0)
    : False := by
  unfold form955 form808 form731 form719 form524 form515 form429 form246 form179 form62 form41 form1036 form1066 form1076 form1504 form1578 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 4 * h1 + 1 * h2 + 1 * h3 + 3 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 760 would falsify these necessary sign disjuncts. -/
theorem conflict760 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form689 x)
    (h2 : 0 < form624 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form519 x)
    (h6 : form464 x < 0)
    (h7 : 0 < form463 x)
    (h8 : 0 < form429 x)
    (h9 : form404 x < 0)
    (h10 : 0 < form175 x)
    (h11 : form132 x < 0)
    (h12 : form115 x < 0)
    (h13 : form78 x < 0)
    (h14 : form62 x < 0)
    (h15 : 0 < form41 x)
    (h16 : 0 ≤ form1208 x)
    : False := by
  unfold form719 form689 form624 form524 form522 form519 form464 form463 form429 form404 form175 form132 form115 form78 form62 form41 form1208 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 1 * h13 + 2 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 761 would falsify these necessary sign disjuncts. -/
theorem conflict761 (x : Fin 35 → ℝ)
    (h0 : form1735 x < 0)
    (h1 : 0 < form994 x)
    (h2 : form824 x < 0)
    (h3 : 0 < form719 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form515 x)
    (h7 : form464 x < 0)
    (h8 : 0 < form429 x)
    (h9 : 0 < form246 x)
    (h10 : form132 x < 0)
    (h11 : 0 ≤ form1044 x)
    (h12 : 0 ≤ form1066 x)
    (h13 : form1172 x ≤ 0)
    (h14 : form1356 x ≤ 0)
    (h15 : form1401 x ≤ 0)
    (h16 : 0 ≤ form1504 x)
    (h17 : 0 ≤ form1734 x)
    : False := by
  unfold form1735 form994 form824 form719 form524 form522 form515 form464 form429 form246 form132 form1044 form1066 form1172 form1356 form1401 form1504 form1734 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 3 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 1 * h13 + 2 * h14 + 1 * h15 + 2 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 762 would falsify these necessary sign disjuncts. -/
theorem conflict762 (x : Fin 35 → ℝ)
    (h0 : form1734 x < 0)
    (h1 : form1733 x < 0)
    (h2 : 0 < form1240 x)
    (h3 : form1201 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form729 x)
    (h6 : 0 < form719 x)
    (h7 : 0 < form717 x)
    (h8 : 0 < form524 x)
    (h9 : 0 < form522 x)
    (h10 : 0 < form175 x)
    (h11 : form62 x < 0)
    (h12 : 0 ≤ form1232 x)
    (h13 : form1340 x ≤ 0)
    (h14 : form1370 x ≤ 0)
    (h15 : 0 ≤ form1401 x)
    (h16 : form1578 x ≤ 0)
    (h17 : 0 ≤ form1732 x)
    : False := by
  unfold form1734 form1733 form1240 form1201 form731 form729 form719 form717 form524 form522 form175 form62 form1232 form1340 form1370 form1401 form1578 form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 3 * h1 + 2 * h2 + 4 * h3 + 5 * h4 + 1 * h5 + 3 * h6 + 1 * h7 + 6 * h8 + 1 * h9 + 1 * h10 + 5 * h11 + 1 * h12 + 2 * h13 + 1 * h14 + 4 * h15 + 4 * h16 + 2 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 763 would falsify these necessary sign disjuncts. -/
theorem conflict763 (x : Fin 35 → ℝ)
    (h0 : form1734 x < 0)
    (h1 : 0 < form1732 x)
    (h2 : form1378 x < 0)
    (h3 : form920 x < 0)
    (h4 : 0 < form615 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form510 x)
    (h9 : 0 < form463 x)
    (h10 : 0 < form429 x)
    (h11 : 0 < form246 x)
    (h12 : form79 x < 0)
    (h13 : form62 x < 0)
    (h14 : 0 ≤ form1044 x)
    (h15 : 0 ≤ form1068 x)
    (h16 : form1108 x ≤ 0)
    (h17 : form1733 x ≤ 0)
    : False := by
  unfold form1734 form1732 form1378 form920 form615 form524 form522 form515 form510 form463 form429 form246 form79 form62 form1044 form1068 form1108 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 3 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 4 * h5 + 3 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 2 * h16 + 2 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 764 would falsify these necessary sign disjuncts. -/
theorem conflict764 (x : Fin 35 → ℝ)
    (h0 : form1734 x < 0)
    (h1 : 0 < form1732 x)
    (h2 : form1378 x < 0)
    (h3 : form920 x < 0)
    (h4 : 0 < form615 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form510 x)
    (h9 : 0 < form463 x)
    (h10 : 0 < form429 x)
    (h11 : 0 < form246 x)
    (h12 : form62 x < 0)
    (h13 : 0 ≤ form1044 x)
    (h14 : 0 ≤ form1068 x)
    (h15 : form1108 x ≤ 0)
    (h16 : form1356 x ≤ 0)
    (h17 : form1733 x ≤ 0)
    : False := by
  unfold form1734 form1732 form1378 form920 form615 form524 form522 form515 form510 form463 form429 form246 form62 form1044 form1068 form1108 form1356 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 4 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 5 * h5 + 4 * h6 + 1 * h7 + 1 * h8 + 3 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 2 * h15 + 1 * h16 + 2 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 765 would falsify these necessary sign disjuncts. -/
theorem conflict765 (x : Fin 35 → ℝ)
    (h0 : form1734 x < 0)
    (h1 : 0 < form1732 x)
    (h2 : 0 < form1066 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form429 x)
    (h8 : 0 < form246 x)
    (h9 : form1044 x ≤ 0)
    (h10 : 0 ≤ form1065 x)
    (h11 : form1191 x ≤ 0)
    (h12 : form1356 x ≤ 0)
    (h13 : form1486 x ≤ 0)
    (h14 : form1578 x ≤ 0)
    (h15 : 0 ≤ form1596 x)
    (h16 : form1733 x ≤ 0)
    (h17 : 0 ≤ form1812 x)
    : False := by
  unfold form1734 form1732 form1066 form719 form524 form522 form515 form429 form246 form1044 form1065 form1191 form1356 form1486 form1578 form1596 form1733 form1812 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 2 * h3 + 3 * h4 + 3 * h5 + 2 * h6 + 1 * h7 + 3 * h8 + 2 * h9 + 2 * h10 + 2 * h11 + 1 * h12 + 2 * h13 + 2 * h14 + 2 * h15 + 3 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 766 would falsify these necessary sign disjuncts. -/
theorem conflict766 (x : Fin 35 → ℝ)
    (h0 : form1734 x < 0)
    (h1 : form1225 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form620 x)
    (h5 : 0 < form615 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form510 x)
    (h8 : 0 < form463 x)
    (h9 : 0 < form429 x)
    (h10 : form62 x < 0)
    (h11 : 0 < form41 x)
    (h12 : form1028 x ≤ 0)
    (h13 : 0 ≤ form1425 x)
    (h14 : form1460 x ≤ 0)
    (h15 : form1578 x ≤ 0)
    (h16 : 0 ≤ form1596 x)
    (h17 : 0 ≤ form1733 x)
    : False := by
  unfold form1734 form1225 form731 form719 form620 form615 form524 form510 form463 form429 form62 form41 form1028 form1425 form1460 form1578 form1596 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 3 * h0 + 4 * h1 + 4 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 2 * h6 + 2 * h7 + 2 * h8 + 4 * h9 + 9 * h10 + 7 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 2 * h15 + 1 * h16 + 3 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 767 would falsify these necessary sign disjuncts. -/
theorem conflict767 (x : Fin 35 → ℝ)
    (h0 : 0 < form1732 x)
    (h1 : 0 < form1578 x)
    (h2 : 0 < form902 x)
    (h3 : form883 x < 0)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form510 x)
    (h8 : 0 < form429 x)
    (h9 : 0 < form246 x)
    (h10 : form132 x < 0)
    (h11 : form62 x < 0)
    (h12 : 0 ≤ form1044 x)
    (h13 : 0 ≤ form1068 x)
    (h14 : form1108 x ≤ 0)
    (h15 : 0 ≤ form1346 x)
    (h16 : form1356 x ≤ 0)
    (h17 : 0 ≤ form1436 x)
    : False := by
  unfold form1732 form1578 form902 form883 form524 form522 form515 form510 form429 form246 form132 form62 form1044 form1068 form1108 form1346 form1356 form1436 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 5 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 6 * h4 + 3 * h5 + 3 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 2 * h14 + 2 * h15 + 5 * h16 + 4 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 768 would falsify these necessary sign disjuncts. -/
theorem conflict768 (x : Fin 35 → ℝ)
    (h0 : 0 < form1732 x)
    (h1 : 0 < form1066 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form624 x)
    (h4 : 0 < form620 x)
    (h5 : 0 < form615 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form510 x)
    (h10 : 0 < form246 x)
    (h11 : form1068 x ≤ 0)
    (h12 : form1356 x ≤ 0)
    (h13 : form1486 x ≤ 0)
    (h14 : 0 ≤ form1504 x)
    (h15 : form1578 x ≤ 0)
    (h16 : form1733 x ≤ 0)
    (h17 : 0 ≤ form1812 x)
    : False := by
  unfold form1732 form1066 form719 form624 form620 form615 form524 form522 form515 form510 form246 form1068 form1356 form1486 form1504 form1578 form1733 form1812 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 3 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 2 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 769 would falsify these necessary sign disjuncts. -/
theorem conflict769 (x : Fin 35 → ℝ)
    (h0 : 0 < form1732 x)
    (h1 : form955 x < 0)
    (h2 : form808 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form429 x)
    (h8 : 0 < form246 x)
    (h9 : 0 < form179 x)
    (h10 : 0 < form129 x)
    (h11 : form62 x < 0)
    (h12 : 0 < form41 x)
    (h13 : form1348 x ≤ 0)
    (h14 : 0 ≤ form1378 x)
    (h15 : 0 ≤ form1504 x)
    (h16 : form1578 x ≤ 0)
    (h17 : form1733 x ≤ 0)
    : False := by
  unfold form1732 form955 form808 form731 form719 form524 form515 form429 form246 form179 form129 form62 form41 form1348 form1378 form1504 form1578 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 3 * h1 + 6 * h2 + 3 * h3 + 2 * h4 + 5 * h5 + 3 * h6 + 1 * h7 + 3 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 2 * h12 + 1 * h13 + 1 * h14 + 3 * h15 + 2 * h16 + 3 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 770 would falsify these necessary sign disjuncts. -/
theorem conflict770 (x : Fin 35 → ℝ)
    (h0 : 0 < form1732 x)
    (h1 : form955 x < 0)
    (h2 : form808 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form429 x)
    (h8 : 0 < form246 x)
    (h9 : form62 x < 0)
    (h10 : 0 < form41 x)
    (h11 : 0 ≤ form1044 x)
    (h12 : 0 ≤ form1183 x)
    (h13 : form1356 x ≤ 0)
    (h14 : 0 ≤ form1378 x)
    (h15 : 0 ≤ form1504 x)
    (h16 : form1578 x ≤ 0)
    (h17 : form1733 x ≤ 0)
    : False := by
  unfold form1732 form955 form808 form731 form719 form524 form515 form429 form246 form62 form41 form1044 form1183 form1356 form1378 form1504 form1578 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 3 * h0 + 5 * h1 + 10 * h2 + 5 * h3 + 4 * h4 + 7 * h5 + 4 * h6 + 1 * h7 + 4 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 2 * h14 + 3 * h15 + 4 * h16 + 4 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 771 would falsify these necessary sign disjuncts. -/
theorem conflict771 (x : Fin 35 → ℝ)
    (h0 : 0 < form1577 x)
    (h1 : form1401 x < 0)
    (h2 : form1037 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form510 x)
    (h9 : 0 < form504 x)
    (h10 : 0 < form429 x)
    (h11 : 0 < form179 x)
    (h12 : form62 x < 0)
    (h13 : 0 < form41 x)
    (h14 : 0 ≤ form1068 x)
    (h15 : 0 ≤ form1378 x)
    (h16 : form1578 x ≤ 0)
    (h17 : form1733 x ≤ 0)
    : False := by
  unfold form1577 form1401 form1037 form731 form719 form524 form522 form515 form510 form504 form429 form179 form62 form41 form1068 form1378 form1578 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 3 * h0 + 1 * h1 + 1 * h2 + 3 * h3 + 2 * h4 + 4 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 4 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 2 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 772 would falsify these necessary sign disjuncts. -/
theorem conflict772 (x : Fin 35 → ℝ)
    (h0 : form1436 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form519 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form429 x)
    (h10 : 0 < form246 x)
    (h11 : 0 < form41 x)
    (h12 : 0 ≤ form1066 x)
    (h13 : form1356 x ≤ 0)
    (h14 : form1401 x ≤ 0)
    (h15 : form1494 x ≤ 0)
    (h16 : 0 ≤ form1504 x)
    (h17 : form1734 x ≤ 0)
    : False := by
  unfold form1436 form731 form729 form719 form717 form524 form522 form519 form515 form429 form246 form41 form1066 form1356 form1401 form1494 form1504 form1734 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 2 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 2 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 2 * h14 + 1 * h15 + 2 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 773 would falsify these necessary sign disjuncts. -/
theorem conflict773 (x : Fin 35 → ℝ)
    (h0 : 0 < form1353 x)
    (h1 : form1201 x < 0)
    (h2 : 0 < form1029 x)
    (h3 : form955 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form510 x)
    (h9 : form62 x < 0)
    (h10 : form1028 x ≤ 0)
    (h11 : form1207 x ≤ 0)
    (h12 : form1340 x ≤ 0)
    (h13 : form1378 x ≤ 0)
    (h14 : 0 ≤ form1401 x)
    (h15 : form1578 x ≤ 0)
    (h16 : 0 ≤ form1604 x)
    (h17 : 0 ≤ form1668 x)
    : False := by
  unfold form1353 form1201 form1029 form955 form731 form719 form524 form522 form510 form62 form1028 form1207 form1340 form1378 form1401 form1578 form1604 form1668 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 3 * h1 + 1 * h2 + 1 * h3 + 3 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 2 * h15 + 1 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 774 would falsify these necessary sign disjuncts. -/
theorem conflict774 (x : Fin 35 → ℝ)
    (h0 : 0 < form1353 x)
    (h1 : form955 x < 0)
    (h2 : form808 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form519 x)
    (h8 : 0 < form515 x)
    (h9 : 0 < form463 x)
    (h10 : 0 < form429 x)
    (h11 : 0 < form246 x)
    (h12 : 0 ≤ form1044 x)
    (h13 : form1108 x ≤ 0)
    (h14 : form1356 x ≤ 0)
    (h15 : 0 ≤ form1551 x)
    (h16 : form1578 x ≤ 0)
    (h17 : form1612 x ≤ 0)
    : False := by
  unfold form1353 form955 form808 form731 form719 form524 form522 form519 form515 form463 form429 form246 form1044 form1108 form1356 form1551 form1578 form1612 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 4 * h2 + 1 * h3 + 2 * h4 + 2 * h5 + 2 * h6 + 2 * h7 + 2 * h8 + 2 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 775 would falsify these necessary sign disjuncts. -/
theorem conflict775 (x : Fin 35 → ℝ)
    (h0 : 0 < form1337 x)
    (h1 : form955 x < 0)
    (h2 : form808 x < 0)
    (h3 : 0 < form719 x)
    (h4 : 0 < form689 x)
    (h5 : 0 < form624 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form519 x)
    (h9 : 0 < form515 x)
    (h10 : 0 < form429 x)
    (h11 : 0 < form246 x)
    (h12 : form115 x < 0)
    (h13 : form1108 x ≤ 0)
    (h14 : form1356 x ≤ 0)
    (h15 : 0 ≤ form1378 x)
    (h16 : 0 ≤ form1527 x)
    (h17 : form1612 x ≤ 0)
    : False := by
  unfold form1337 form955 form808 form719 form689 form624 form524 form522 form519 form515 form429 form246 form115 form1108 form1356 form1378 form1527 form1612 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 6 * h3 + 1 * h4 + 1 * h5 + 3 * h6 + 1 * h7 + 6 * h8 + 3 * h9 + 1 * h10 + 2 * h11 + 6 * h12 + 1 * h13 + 1 * h14 + 4 * h15 + 1 * h16 + 2 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 776 would falsify these necessary sign disjuncts. -/
theorem conflict776 (x : Fin 35 → ℝ)
    (h0 : 0 < form1240 x)
    (h1 : form1201 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form429 x)
    (h9 : 0 < form179 x)
    (h10 : form62 x < 0)
    (h11 : 0 < form41 x)
    (h12 : 0 ≤ form1207 x)
    (h13 : form1356 x ≤ 0)
    (h14 : 0 ≤ form1401 x)
    (h15 : form1578 x ≤ 0)
    (h16 : form1580 x ≤ 0)
    (h17 : 0 ≤ form1732 x)
    : False := by
  unfold form1240 form1201 form731 form729 form719 form717 form524 form522 form429 form179 form62 form41 form1207 form1356 form1401 form1578 form1580 form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 4 * h1 + 5 * h2 + 1 * h3 + 4 * h4 + 1 * h5 + 5 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 5 * h10 + 2 * h11 + 1 * h12 + 2 * h13 + 3 * h14 + 3 * h15 + 1 * h16 + 2 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 777 would falsify these necessary sign disjuncts. -/
theorem conflict777 (x : Fin 35 → ℝ)
    (h0 : 0 < form1240 x)
    (h1 : form1201 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form524 x)
    (h7 : 0 < form522 x)
    (h8 : 0 < form429 x)
    (h9 : 0 < form179 x)
    (h10 : form62 x < 0)
    (h11 : 0 < form41 x)
    (h12 : 0 ≤ form1207 x)
    (h13 : form1356 x ≤ 0)
    (h14 : 0 ≤ form1401 x)
    (h15 : form1578 x ≤ 0)
    (h16 : form1652 x ≤ 0)
    (h17 : 0 ≤ form1732 x)
    : False := by
  unfold form1240 form1201 form731 form729 form719 form717 form524 form522 form429 form179 form62 form41 form1207 form1356 form1401 form1578 form1652 form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 3 * h2 + 1 * h3 + 3 * h4 + 1 * h5 + 4 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 3 * h10 + 1 * h11 + 1 * h12 + 2 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 2 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 778 would falsify these necessary sign disjuncts. -/
theorem conflict778 (x : Fin 35 → ℝ)
    (h0 : form1201 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form429 x)
    (h6 : 0 < form246 x)
    (h7 : 0 < form179 x)
    (h8 : form62 x < 0)
    (h9 : 0 < form41 x)
    (h10 : 0 ≤ form1084 x)
    (h11 : 0 ≤ form1207 x)
    (h12 : form1340 x ≤ 0)
    (h13 : 0 ≤ form1378 x)
    (h14 : 0 ≤ form1401 x)
    (h15 : form1578 x ≤ 0)
    (h16 : form1596 x ≤ 0)
    (h17 : form1732 x ≤ 0)
    : False := by
  unfold form1201 form731 form719 form524 form522 form429 form246 form179 form62 form41 form1084 form1207 form1340 form1378 form1401 form1578 form1596 form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 5 * h0 + 5 * h1 + 3 * h2 + 5 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 3 * h7 + 7 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 5 * h14 + 4 * h15 + 2 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 779 would falsify these necessary sign disjuncts. -/
theorem conflict779 (x : Fin 35 → ℝ)
    (h0 : form1201 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form429 x)
    (h6 : 0 < form246 x)
    (h7 : 0 < form179 x)
    (h8 : form62 x < 0)
    (h9 : 0 < form41 x)
    (h10 : 0 ≤ form1207 x)
    (h11 : form1340 x ≤ 0)
    (h12 : 0 ≤ form1378 x)
    (h13 : 0 ≤ form1401 x)
    (h14 : form1462 x ≤ 0)
    (h15 : form1578 x ≤ 0)
    (h16 : form1596 x ≤ 0)
    (h17 : form1732 x ≤ 0)
    : False := by
  unfold form1201 form731 form719 form524 form522 form429 form246 form179 form62 form41 form1207 form1340 form1378 form1401 form1462 form1578 form1596 form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 3 * h0 + 3 * h1 + 2 * h2 + 3 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 4 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 3 * h13 + 1 * h14 + 3 * h15 + 1 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 780 would falsify these necessary sign disjuncts. -/
theorem conflict780 (x : Fin 35 → ℝ)
    (h0 : form1141 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form689 x)
    (h3 : 0 < form620 x)
    (h4 : 0 < form615 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form510 x)
    (h8 : 0 < form429 x)
    (h9 : 0 < form246 x)
    (h10 : 0 < form101 x)
    (h11 : form78 x < 0)
    (h12 : form62 x < 0)
    (h13 : 0 < form15 x)
    (h14 : 0 ≤ form1060 x)
    (h15 : 0 ≤ form1068 x)
    (h16 : form1108 x ≤ 0)
    (h17 : form1733 x ≤ 0)
    : False := by
  unfold form1141 form719 form689 form620 form615 form524 form515 form510 form429 form246 form101 form78 form62 form15 form1060 form1068 form1108 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 2 * h12 + 2 * h13 + 1 * h14 + 2 * h15 + 1 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 781 would falsify these necessary sign disjuncts. -/
theorem conflict781 (x : Fin 35 → ℝ)
    (h0 : form1109 x < 0)
    (h1 : 0 < form689 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form510 x)
    (h4 : 0 < form504 x)
    (h5 : form464 x < 0)
    (h6 : 0 < form463 x)
    (h7 : 0 < form429 x)
    (h8 : form404 x < 0)
    (h9 : form132 x < 0)
    (h10 : form115 x < 0)
    (h11 : form78 x < 0)
    (h12 : form62 x < 0)
    (h13 : 0 ≤ form1044 x)
    (h14 : 0 ≤ form1068 x)
    (h15 : form1108 x ≤ 0)
    (h16 : 0 ≤ form1207 x)
    (h17 : 0 ≤ form1733 x)
    : False := by
  unfold form1109 form689 form522 form510 form504 form464 form463 form429 form404 form132 form115 form78 form62 form1044 form1068 form1108 form1207 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 2 * h6 + 2 * h7 + 2 * h8 + 2 * h9 + 1 * h10 + 2 * h11 + 3 * h12 + 2 * h13 + 2 * h14 + 1 * h15 + 2 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 782 would falsify these necessary sign disjuncts. -/
theorem conflict782 (x : Fin 35 → ℝ)
    (h0 : 0 < form1066 x)
    (h1 : 0 < form979 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form624 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form429 x)
    (h8 : 0 < form246 x)
    (h9 : 0 < form179 x)
    (h10 : 0 < form129 x)
    (h11 : form62 x < 0)
    (h12 : 0 < form20 x)
    (h13 : form1028 x ≤ 0)
    (h14 : form1486 x ≤ 0)
    (h15 : 0 ≤ form1504 x)
    (h16 : form1578 x ≤ 0)
    (h17 : form1733 x ≤ 0)
    : False := by
  unfold form1066 form979 form719 form624 form524 form522 form515 form429 form246 form179 form129 form62 form20 form1028 form1486 form1504 form1578 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 3 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 3 * h8 + 3 * h9 + 2 * h10 + 2 * h11 + 2 * h12 + 2 * h13 + 3 * h14 + 1 * h15 + 1 * h16 + 2 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 783 would falsify these necessary sign disjuncts. -/
theorem conflict783 (x : Fin 35 → ℝ)
    (h0 : 0 < form1066 x)
    (h1 : 0 < form978 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form429 x)
    (h6 : 0 < form246 x)
    (h7 : 0 < form179 x)
    (h8 : form62 x < 0)
    (h9 : 0 ≤ form955 x)
    (h10 : form1044 x ≤ 0)
    (h11 : 0 ≤ form1065 x)
    (h12 : form1356 x ≤ 0)
    (h13 : form1486 x ≤ 0)
    (h14 : 0 ≤ form1504 x)
    (h15 : form1578 x ≤ 0)
    (h16 : form1604 x ≤ 0)
    (h17 : form1733 x ≤ 0)
    : False := by
  unfold form1066 form978 form729 form524 form522 form429 form246 form179 form62 form955 form1044 form1065 form1356 form1486 form1504 form1578 form1604 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 2 * h2 + 5 * h3 + 2 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 2 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 3 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 784 would falsify these necessary sign disjuncts. -/
theorem conflict784 (x : Fin 35 → ℝ)
    (h0 : form955 x < 0)
    (h1 : form808 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form429 x)
    (h7 : 0 < form246 x)
    (h8 : 0 < form179 x)
    (h9 : 0 < form129 x)
    (h10 : form62 x < 0)
    (h11 : 0 < form41 x)
    (h12 : form1028 x ≤ 0)
    (h13 : 0 ≤ form1378 x)
    (h14 : form1486 x ≤ 0)
    (h15 : 0 ≤ form1504 x)
    (h16 : form1578 x ≤ 0)
    (h17 : form1733 x ≤ 0)
    : False := by
  unfold form955 form808 form731 form719 form524 form515 form429 form246 form179 form129 form62 form41 form1028 form1378 form1486 form1504 form1578 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 785 would falsify these necessary sign disjuncts. -/
theorem conflict785 (x : Fin 35 → ℝ)
    (h0 : form955 x < 0)
    (h1 : form808 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form429 x)
    (h7 : 0 < form246 x)
    (h8 : 0 < form179 x)
    (h9 : 0 < form129 x)
    (h10 : form62 x < 0)
    (h11 : 0 < form41 x)
    (h12 : form1028 x ≤ 0)
    (h13 : 0 ≤ form1378 x)
    (h14 : 0 ≤ form1504 x)
    (h15 : form1578 x ≤ 0)
    (h16 : form1684 x ≤ 0)
    (h17 : form1733 x ≤ 0)
    : False := by
  unfold form955 form808 form731 form719 form524 form515 form429 form246 form179 form129 form62 form41 form1028 form1378 form1504 form1578 form1684 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 4 * h1 + 1 * h2 + 1 * h3 + 3 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 786 would falsify these necessary sign disjuncts. -/
theorem conflict786 (x : Fin 35 → ℝ)
    (h0 : form955 x < 0)
    (h1 : form808 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form429 x)
    (h7 : 0 < form246 x)
    (h8 : 0 < form179 x)
    (h9 : form62 x < 0)
    (h10 : 0 < form41 x)
    (h11 : form1028 x ≤ 0)
    (h12 : 0 ≤ form1066 x)
    (h13 : form1207 x ≤ 0)
    (h14 : 0 ≤ form1354 x)
    (h15 : 0 ≤ form1504 x)
    (h16 : form1578 x ≤ 0)
    (h17 : form1733 x ≤ 0)
    : False := by
  unfold form955 form808 form731 form719 form524 form515 form429 form246 form179 form62 form41 form1028 form1066 form1207 form1354 form1504 form1578 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 4 * h1 + 1 * h2 + 1 * h3 + 3 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 2 * h9 + 2 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 787 would falsify these necessary sign disjuncts. -/
theorem conflict787 (x : Fin 35 → ℝ)
    (h0 : form955 x < 0)
    (h1 : form808 x < 0)
    (h2 : 0 < form731 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form515 x)
    (h6 : 0 < form429 x)
    (h7 : 0 < form246 x)
    (h8 : 0 < form179 x)
    (h9 : form62 x < 0)
    (h10 : 0 < form41 x)
    (h11 : form1028 x ≤ 0)
    (h12 : 0 ≤ form1066 x)
    (h13 : form1207 x ≤ 0)
    (h14 : 0 ≤ form1449 x)
    (h15 : 0 ≤ form1504 x)
    (h16 : form1578 x ≤ 0)
    (h17 : form1733 x ≤ 0)
    : False := by
  unfold form955 form808 form731 form719 form524 form515 form429 form246 form179 form62 form41 form1028 form1066 form1207 form1449 form1504 form1578 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 4 * h1 + 1 * h2 + 1 * h3 + 3 * h4 + 1 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 1 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 788 would falsify these necessary sign disjuncts. -/
theorem conflict788 (x : Fin 35 → ℝ)
    (h0 : 0 < form909 x)
    (h1 : form824 x < 0)
    (h2 : 0 < form734 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form717 x)
    (h7 : 0 < form524 x)
    (h8 : 0 < form522 x)
    (h9 : form464 x < 0)
    (h10 : 0 < form429 x)
    (h11 : 0 < form246 x)
    (h12 : form62 x < 0)
    (h13 : 0 ≤ form1066 x)
    (h14 : form1164 x ≤ 0)
    (h15 : form1356 x ≤ 0)
    (h16 : form1401 x ≤ 0)
    (h17 : 0 ≤ form1504 x)
    : False := by
  unfold form909 form824 form734 form731 form729 form719 form717 form524 form522 form464 form429 form246 form62 form1066 form1164 form1356 form1401 form1504 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 4 * h3 + 3 * h4 + 4 * h5 + 3 * h6 + 5 * h7 + 3 * h8 + 1 * h9 + 1 * h10 + 3 * h11 + 1 * h12 + 4 * h13 + 1 * h14 + 4 * h15 + 2 * h16 + 3 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 789 would falsify these necessary sign disjuncts. -/
theorem conflict789 (x : Fin 35 → ℝ)
    (h0 : form824 x < 0)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form719 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form519 x)
    (h8 : 0 < form515 x)
    (h9 : form464 x < 0)
    (h10 : 0 < form246 x)
    (h11 : 0 < form179 x)
    (h12 : 0 ≤ form1066 x)
    (h13 : form1356 x ≤ 0)
    (h14 : form1401 x ≤ 0)
    (h15 : 0 ≤ form1504 x)
    (h16 : form1612 x ≤ 0)
    (h17 : 0 ≤ form1676 x)
    : False := by
  unfold form824 form731 form729 form719 form717 form524 form522 form519 form515 form464 form246 form179 form1066 form1356 form1401 form1504 form1612 form1676 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 4 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 3 * h10 + 1 * h11 + 2 * h12 + 3 * h13 + 1 * h14 + 3 * h15 + 1 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 790 would falsify these necessary sign disjuncts. -/
theorem conflict790 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form524 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form519 x)
    (h7 : 0 < form515 x)
    (h8 : form464 x < 0)
    (h9 : 0 < form429 x)
    (h10 : 0 < form246 x)
    (h11 : 0 ≤ form1066 x)
    (h12 : form1148 x ≤ 0)
    (h13 : 0 ≤ form1207 x)
    (h14 : form1356 x ≤ 0)
    (h15 : form1401 x ≤ 0)
    (h16 : 0 ≤ form1504 x)
    (h17 : form1652 x ≤ 0)
    : False := by
  unfold form731 form729 form719 form717 form524 form522 form519 form515 form464 form429 form246 form1066 form1148 form1207 form1356 form1401 form1504 form1652 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 3 * h0 + 3 * h1 + 4 * h2 + 3 * h3 + 5 * h4 + 3 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 4 * h10 + 4 * h11 + 1 * h12 + 1 * h13 + 4 * h14 + 2 * h15 + 2 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 791 would falsify these necessary sign disjuncts. -/
theorem conflict791 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form689 x)
    (h2 : 0 < form624 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form519 x)
    (h6 : 0 < form515 x)
    (h7 : form464 x < 0)
    (h8 : 0 < form463 x)
    (h9 : 0 < form429 x)
    (h10 : form404 x < 0)
    (h11 : 0 < form175 x)
    (h12 : form132 x < 0)
    (h13 : form115 x < 0)
    (h14 : form78 x < 0)
    (h15 : form62 x < 0)
    (h16 : 0 < form41 x)
    (h17 : 0 ≤ form1184 x)
    : False := by
  unfold form719 form689 form624 form524 form522 form519 form515 form464 form463 form429 form404 form175 form132 form115 form78 form62 form41 form1184 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 3 * h4 + 3 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 2 * h13 + 1 * h14 + 2 * h15 + 1 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 792 would falsify these necessary sign disjuncts. -/
theorem conflict792 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form689 x)
    (h2 : 0 < form624 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form519 x)
    (h6 : form464 x < 0)
    (h7 : 0 < form463 x)
    (h8 : 0 < form429 x)
    (h9 : form404 x < 0)
    (h10 : 0 < form179 x)
    (h11 : 0 < form175 x)
    (h12 : form132 x < 0)
    (h13 : form115 x < 0)
    (h14 : form78 x < 0)
    (h15 : form62 x < 0)
    (h16 : 0 < form41 x)
    (h17 : 0 ≤ form1586 x)
    : False := by
  unfold form719 form689 form624 form524 form522 form519 form464 form463 form429 form404 form179 form175 form132 form115 form78 form62 form41 form1586 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 2 * h13 + 1 * h14 + 2 * h15 + 1 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 793 would falsify these necessary sign disjuncts. -/
theorem conflict793 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form689 x)
    (h2 : 0 < form624 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form519 x)
    (h6 : form464 x < 0)
    (h7 : 0 < form463 x)
    (h8 : 0 < form429 x)
    (h9 : form404 x < 0)
    (h10 : 0 < form179 x)
    (h11 : 0 < form175 x)
    (h12 : form132 x < 0)
    (h13 : form115 x < 0)
    (h14 : form78 x < 0)
    (h15 : form62 x < 0)
    (h16 : 0 < form41 x)
    (h17 : 0 ≤ form1657 x)
    : False := by
  unfold form719 form689 form624 form524 form522 form519 form464 form463 form429 form404 form179 form175 form132 form115 form78 form62 form41 form1657 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 2 * h13 + 1 * h14 + 3 * h15 + 1 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 794 would falsify these necessary sign disjuncts. -/
theorem conflict794 (x : Fin 35 → ℝ)
    (h0 : 0 < form624 x)
    (h1 : 0 < form620 x)
    (h2 : 0 < form615 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form519 x)
    (h6 : 0 < form515 x)
    (h7 : 0 < form510 x)
    (h8 : form464 x < 0)
    (h9 : 0 < form429 x)
    (h10 : 0 < form246 x)
    (h11 : 0 < form179 x)
    (h12 : form132 x < 0)
    (h13 : 0 < form41 x)
    (h14 : form1348 x ≤ 0)
    (h15 : form1401 x ≤ 0)
    (h16 : 0 ≤ form1504 x)
    (h17 : form1612 x ≤ 0)
    : False := by
  unfold form624 form620 form615 form524 form522 form519 form515 form510 form464 form429 form246 form179 form132 form41 form1348 form1401 form1504 form1612 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 3 * h5 + 3 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 3 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 3 * h16 + 1 * h17
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 795 would falsify these necessary sign disjuncts. -/
theorem conflict795 (x : Fin 35 → ℝ)
    (h0 : form1734 x < 0)
    (h1 : form1733 x < 0)
    (h2 : form920 x < 0)
    (h3 : 0 < form719 x)
    (h4 : 0 < form615 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form510 x)
    (h9 : 0 < form463 x)
    (h10 : 0 < form429 x)
    (h11 : 0 < form246 x)
    (h12 : form78 x < 0)
    (h13 : form62 x < 0)
    (h14 : 0 ≤ form1044 x)
    (h15 : 0 ≤ form1068 x)
    (h16 : form1108 x ≤ 0)
    (h17 : form1372 x ≤ 0)
    (h18 : 0 ≤ form1732 x)
    : False := by
  unfold form1734 form1733 form920 form719 form615 form524 form522 form515 form510 form463 form429 form246 form78 form62 form1044 form1068 form1108 form1372 form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 6 * h5 + 4 * h6 + 1 * h7 + 1 * h8 + 3 * h9 + 1 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 2 * h16 + 2 * h17 + 4 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 796 would falsify these necessary sign disjuncts. -/
theorem conflict796 (x : Fin 35 → ℝ)
    (h0 : form1734 x < 0)
    (h1 : 0 < form1732 x)
    (h2 : form808 x < 0)
    (h3 : form793 x < 0)
    (h4 : 0 < form719 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form246 x)
    (h9 : form1044 x ≤ 0)
    (h10 : 0 ≤ form1066 x)
    (h11 : 0 ≤ form1068 x)
    (h12 : form1148 x ≤ 0)
    (h13 : form1231 x ≤ 0)
    (h14 : 0 ≤ form1356 x)
    (h15 : 0 ≤ form1504 x)
    (h16 : form1578 x ≤ 0)
    (h17 : form1612 x ≤ 0)
    (h18 : form1733 x ≤ 0)
    : False := by
  unfold form1734 form1732 form808 form793 form719 form524 form522 form515 form246 form1044 form1066 form1068 form1148 form1231 form1356 form1504 form1578 form1612 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 3 * h1 + 2 * h2 + 2 * h3 + 1 * h4 + 7 * h5 + 1 * h6 + 5 * h7 + 5 * h8 + 2 * h9 + 3 * h10 + 1 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 3 * h15 + 1 * h16 + 1 * h17 + 6 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 797 would falsify these necessary sign disjuncts. -/
theorem conflict797 (x : Fin 35 → ℝ)
    (h0 : form1734 x < 0)
    (h1 : 0 < form1732 x)
    (h2 : 0 < form734 x)
    (h3 : 0 < form731 x)
    (h4 : 0 < form719 x)
    (h5 : 0 < form524 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form515 x)
    (h8 : 0 < form246 x)
    (h9 : 0 ≤ form909 x)
    (h10 : form1044 x ≤ 0)
    (h11 : 0 ≤ form1066 x)
    (h12 : form1148 x ≤ 0)
    (h13 : form1231 x ≤ 0)
    (h14 : 0 ≤ form1356 x)
    (h15 : form1486 x ≤ 0)
    (h16 : 0 ≤ form1504 x)
    (h17 : form1578 x ≤ 0)
    (h18 : form1733 x ≤ 0)
    : False := by
  unfold form1734 form1732 form734 form731 form719 form524 form522 form515 form246 form909 form1044 form1066 form1148 form1231 form1356 form1486 form1504 form1578 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 3 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 6 * h5 + 2 * h6 + 4 * h7 + 3 * h8 + 1 * h9 + 2 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 1 * h14 + 1 * h15 + 2 * h16 + 1 * h17 + 5 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 798 would falsify these necessary sign disjuncts. -/
theorem conflict798 (x : Fin 35 → ℝ)
    (h0 : form1734 x < 0)
    (h1 : 0 < form1577 x)
    (h2 : form1401 x < 0)
    (h3 : form1037 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form620 x)
    (h7 : 0 < form615 x)
    (h8 : 0 < form524 x)
    (h9 : 0 < form522 x)
    (h10 : 0 < form510 x)
    (h11 : 0 < form504 x)
    (h12 : 0 < form429 x)
    (h13 : 0 < form179 x)
    (h14 : form115 x < 0)
    (h15 : form62 x < 0)
    (h16 : 0 < form41 x)
    (h17 : 0 ≤ form1084 x)
    (h18 : 0 ≤ form1733 x)
    : False := by
  unfold form1734 form1577 form1401 form1037 form731 form719 form620 form615 form524 form522 form510 form504 form429 form179 form115 form62 form41 form1084 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 2 * h12 + 1 * h13 + 1 * h14 + 4 * h15 + 3 * h16 + 1 * h17 + 2 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 799 would falsify these necessary sign disjuncts. -/
theorem conflict799 (x : Fin 35 → ℝ)
    (h0 : form1734 x < 0)
    (h1 : 0 < form1577 x)
    (h2 : form1401 x < 0)
    (h3 : form1037 x < 0)
    (h4 : 0 < form731 x)
    (h5 : 0 < form719 x)
    (h6 : 0 < form620 x)
    (h7 : 0 < form615 x)
    (h8 : 0 < form524 x)
    (h9 : 0 < form522 x)
    (h10 : 0 < form510 x)
    (h11 : 0 < form504 x)
    (h12 : 0 < form429 x)
    (h13 : 0 < form179 x)
    (h14 : form115 x < 0)
    (h15 : form62 x < 0)
    (h16 : 0 < form41 x)
    (h17 : 0 ≤ form1116 x)
    (h18 : 0 ≤ form1733 x)
    : False := by
  unfold form1734 form1577 form1401 form1037 form731 form719 form620 form615 form524 form522 form510 form504 form429 form179 form115 form62 form41 form1116 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 2 * h10 + 1 * h11 + 2 * h12 + 1 * h13 + 1 * h14 + 3 * h15 + 3 * h16 + 1 * h17 + 2 * h18
  exact (lt_irrefl _ impossible)

#print axioms conflict799
end E827Upper.Hard34327199744
