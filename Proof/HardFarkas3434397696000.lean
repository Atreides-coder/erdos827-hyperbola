module

public import Proof.HardForms34343976960
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace E827Upper.Hard34343976960
set_option maxHeartbeats 0
set_option maxRecDepth 20000

/-- Falsifying clause 0 would falsify these necessary sign disjuncts. -/
theorem conflict0 (x : Fin 35 → ℝ)
    (h0 : 0 < form1147 x)
    (h1 : 0 < form765 x)
    (h2 : form750 x < 0)
    : False := by
  unfold form1147 form765 form750 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 1 would falsify these necessary sign disjuncts. -/
theorem conflict1 (x : Fin 35 → ℝ)
    (h0 : 0 < form1096 x)
    (h1 : 0 < form177 x)
    (h2 : form1057 x ≤ 0)
    : False := by
  unfold form1096 form177 form1057 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 2 would falsify these necessary sign disjuncts. -/
theorem conflict2 (x : Fin 35 → ℝ)
    (h0 : 0 < form424 x)
    (h1 : form1138 x ≤ 0)
    (h2 : form1410 x ≤ 0)
    : False := by
  unfold form424 form1138 form1410 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 3 would falsify these necessary sign disjuncts. -/
theorem conflict3 (x : Fin 35 → ℝ)
    (h0 : 0 < form41 x)
    (h1 : form1132 x ≤ 0)
    (h2 : 0 ≤ form1172 x)
    : False := by
  unfold form41 form1132 form1172 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 4 would falsify these necessary sign disjuncts. -/
theorem conflict4 (x : Fin 35 → ℝ)
    (h0 : form429 x < 0)
    (h1 : 0 < form424 x)
    (h2 : form243 x < 0)
    (h3 : form1058 x ≤ 0)
    : False := by
  unfold form429 form424 form243 form1058 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 5 would falsify these necessary sign disjuncts. -/
theorem conflict5 (x : Fin 35 → ℝ)
    (h0 : form429 x < 0)
    (h1 : 0 < form424 x)
    (h2 : 0 < form131 x)
    (h3 : form1252 x ≤ 0)
    : False := by
  unfold form429 form424 form131 form1252 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 6 would falsify these necessary sign disjuncts. -/
theorem conflict6 (x : Fin 35 → ℝ)
    (h0 : form243 x < 0)
    (h1 : form178 x < 0)
    (h2 : 0 < form177 x)
    (h3 : 0 ≤ form1749 x)
    : False := by
  unfold form243 form178 form177 form1749 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 7 would falsify these necessary sign disjuncts. -/
theorem conflict7 (x : Fin 35 → ℝ)
    (h0 : form243 x < 0)
    (h1 : form178 x < 0)
    (h2 : form1096 x ≤ 0)
    (h3 : 0 ≤ form1320 x)
    : False := by
  unfold form243 form178 form1096 form1320 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 8 would falsify these necessary sign disjuncts. -/
theorem conflict8 (x : Fin 35 → ℝ)
    (h0 : 0 < form227 x)
    (h1 : form178 x < 0)
    (h2 : 0 < form177 x)
    (h3 : form1757 x ≤ 0)
    : False := by
  unfold form227 form178 form177 form1757 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 9 would falsify these necessary sign disjuncts. -/
theorem conflict9 (x : Fin 35 → ℝ)
    (h0 : 0 < form1216 x)
    (h1 : form243 x < 0)
    (h2 : form178 x < 0)
    (h3 : form98 x < 0)
    (h4 : form1096 x ≤ 0)
    : False := by
  unfold form1216 form243 form178 form98 form1096 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 10 would falsify these necessary sign disjuncts. -/
theorem conflict10 (x : Fin 35 → ℝ)
    (h0 : form1173 x < 0)
    (h1 : 0 < form620 x)
    (h2 : 0 < form615 x)
    (h3 : 0 < form375 x)
    (h4 : form178 x < 0)
    : False := by
  unfold form1173 form620 form615 form375 form178 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 11 would falsify these necessary sign disjuncts. -/
theorem conflict11 (x : Fin 35 → ℝ)
    (h0 : 0 < form1096 x)
    (h1 : form243 x < 0)
    (h2 : 0 < form227 x)
    (h3 : 0 < form131 x)
    (h4 : form1148 x ≤ 0)
    : False := by
  unfold form1096 form243 form227 form131 form1148 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 12 would falsify these necessary sign disjuncts. -/
theorem conflict12 (x : Fin 35 → ℝ)
    (h0 : form429 x < 0)
    (h1 : 0 < form424 x)
    (h2 : form243 x < 0)
    (h3 : form178 x < 0)
    (h4 : form1128 x ≤ 0)
    : False := by
  unfold form429 form424 form243 form178 form1128 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 13 would falsify these necessary sign disjuncts. -/
theorem conflict13 (x : Fin 35 → ℝ)
    (h0 : form429 x < 0)
    (h1 : 0 < form424 x)
    (h2 : 0 < form131 x)
    (h3 : 0 < form61 x)
    (h4 : form1236 x ≤ 0)
    : False := by
  unfold form429 form424 form131 form61 form1236 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 14 would falsify these necessary sign disjuncts. -/
theorem conflict14 (x : Fin 35 → ℝ)
    (h0 : form429 x < 0)
    (h1 : form243 x < 0)
    (h2 : form178 x < 0)
    (h3 : 0 < form177 x)
    (h4 : 0 ≤ form1566 x)
    : False := by
  unfold form429 form243 form178 form177 form1566 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 15 would falsify these necessary sign disjuncts. -/
theorem conflict15 (x : Fin 35 → ℝ)
    (h0 : 0 < form408 x)
    (h1 : 0 < form227 x)
    (h2 : form178 x < 0)
    (h3 : 0 < form177 x)
    (h4 : form1574 x ≤ 0)
    : False := by
  unfold form408 form227 form178 form177 form1574 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 16 would falsify these necessary sign disjuncts. -/
theorem conflict16 (x : Fin 35 → ℝ)
    (h0 : form1277 x < 0)
    (h1 : 0 < form620 x)
    (h2 : 0 < form615 x)
    (h3 : 0 < form375 x)
    (h4 : form178 x < 0)
    (h5 : 0 < form177 x)
    : False := by
  unfold form1277 form620 form615 form375 form178 form177 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 17 would falsify these necessary sign disjuncts. -/
theorem conflict17 (x : Fin 35 → ℝ)
    (h0 : form429 x < 0)
    (h1 : 0 < form424 x)
    (h2 : form243 x < 0)
    (h3 : form178 x < 0)
    (h4 : 0 < form131 x)
    (h5 : form1220 x ≤ 0)
    : False := by
  unfold form429 form424 form243 form178 form131 form1220 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 18 would falsify these necessary sign disjuncts. -/
theorem conflict18 (x : Fin 35 → ℝ)
    (h0 : form429 x < 0)
    (h1 : 0 < form424 x)
    (h2 : form243 x < 0)
    (h3 : 0 < form131 x)
    (h4 : 0 < form61 x)
    (h5 : form1212 x ≤ 0)
    : False := by
  unfold form429 form424 form243 form131 form61 form1212 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 19 would falsify these necessary sign disjuncts. -/
theorem conflict19 (x : Fin 35 → ℝ)
    (h0 : form429 x < 0)
    (h1 : form243 x < 0)
    (h2 : 0 < form227 x)
    (h3 : form178 x < 0)
    (h4 : 0 < form177 x)
    (h5 : 0 ≤ form1272 x)
    : False := by
  unfold form429 form243 form227 form178 form177 form1272 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 20 would falsify these necessary sign disjuncts. -/
theorem conflict20 (x : Fin 35 → ℝ)
    (h0 : 0 < form408 x)
    (h1 : form243 x < 0)
    (h2 : 0 < form227 x)
    (h3 : form178 x < 0)
    (h4 : 0 < form177 x)
    (h5 : form1280 x ≤ 0)
    : False := by
  unfold form408 form243 form227 form178 form177 form1280 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 21 would falsify these necessary sign disjuncts. -/
theorem conflict21 (x : Fin 35 → ℝ)
    (h0 : 0 < form1579 x)
    (h1 : 0 < form765 x)
    (h2 : form763 x < 0)
    (h3 : 0 < form757 x)
    (h4 : 0 < form756 x)
    (h5 : form755 x < 0)
    (h6 : form750 x < 0)
    : False := by
  unfold form1579 form765 form763 form757 form756 form755 form750 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 22 would falsify these necessary sign disjuncts. -/
theorem conflict22 (x : Fin 35 → ℝ)
    (h0 : form1573 x < 0)
    (h1 : 0 < form620 x)
    (h2 : 0 < form615 x)
    (h3 : 0 < form375 x)
    (h4 : 0 < form227 x)
    (h5 : form178 x < 0)
    (h6 : 0 < form177 x)
    : False := by
  unfold form1573 form620 form615 form375 form227 form178 form177 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 23 would falsify these necessary sign disjuncts. -/
theorem conflict23 (x : Fin 35 → ℝ)
    (h0 : form1151 x < 0)
    (h1 : 0 < form519 x)
    (h2 : form429 x < 0)
    (h3 : 0 < form424 x)
    (h4 : form178 x < 0)
    (h5 : form78 x < 0)
    (h6 : 0 < form61 x)
    : False := by
  unfold form1151 form519 form429 form424 form178 form78 form61 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 24 would falsify these necessary sign disjuncts. -/
theorem conflict24 (x : Fin 35 → ℝ)
    (h0 : form1135 x < 0)
    (h1 : form464 x < 0)
    (h2 : 0 < form424 x)
    (h3 : 0 < form375 x)
    (h4 : form78 x < 0)
    (h5 : form62 x < 0)
    (h6 : 0 < form41 x)
    : False := by
  unfold form1135 form464 form424 form375 form78 form62 form41 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 25 would falsify these necessary sign disjuncts. -/
theorem conflict25 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form717 x)
    (h3 : form429 x < 0)
    (h4 : 0 < form424 x)
    (h5 : form78 x < 0)
    (h6 : form1154 x ≤ 0)
    : False := by
  unfold form731 form729 form717 form429 form424 form78 form1154 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 26 would falsify these necessary sign disjuncts. -/
theorem conflict26 (x : Fin 35 → ℝ)
    (h0 : 0 < form620 x)
    (h1 : 0 < form615 x)
    (h2 : 0 < form510 x)
    (h3 : 0 < form424 x)
    (h4 : 0 < form375 x)
    (h5 : 0 < form131 x)
    (h6 : form1244 x ≤ 0)
    : False := by
  unfold form620 form615 form510 form424 form375 form131 form1244 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 27 would falsify these necessary sign disjuncts. -/
theorem conflict27 (x : Fin 35 → ℝ)
    (h0 : 0 < form620 x)
    (h1 : 0 < form615 x)
    (h2 : 0 < form510 x)
    (h3 : 0 < form375 x)
    (h4 : 0 < form131 x)
    (h5 : 0 < form41 x)
    (h6 : form1564 x ≤ 0)
    : False := by
  unfold form620 form615 form510 form375 form131 form41 form1564 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 28 would falsify these necessary sign disjuncts. -/
theorem conflict28 (x : Fin 35 → ℝ)
    (h0 : form429 x < 0)
    (h1 : 0 < form424 x)
    (h2 : form243 x < 0)
    (h3 : 0 < form227 x)
    (h4 : form178 x < 0)
    (h5 : 0 < form177 x)
    (h6 : form1328 x ≤ 0)
    : False := by
  unfold form429 form424 form243 form227 form178 form177 form1328 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 29 would falsify these necessary sign disjuncts. -/
theorem conflict29 (x : Fin 35 → ℝ)
    (h0 : form1190 x < 0)
    (h1 : 0 < form620 x)
    (h2 : form429 x < 0)
    (h3 : 0 < form424 x)
    (h4 : 0 < form375 x)
    (h5 : form243 x < 0)
    (h6 : 0 < form131 x)
    (h7 : 0 < form61 x)
    : False := by
  unfold form1190 form620 form429 form424 form375 form243 form131 form61 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 30 would falsify these necessary sign disjuncts. -/
theorem conflict30 (x : Fin 35 → ℝ)
    (h0 : 0 < form734 x)
    (h1 : 0 < form731 x)
    (h2 : form243 x < 0)
    (h3 : form178 x < 0)
    (h4 : form132 x < 0)
    (h5 : 0 ≤ form851 x)
    (h6 : form1096 x ≤ 0)
    (h7 : form1172 x ≤ 0)
    : False := by
  unfold form734 form731 form243 form178 form132 form851 form1096 form1172 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 31 would falsify these necessary sign disjuncts. -/
theorem conflict31 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form717 x)
    (h3 : 0 < form522 x)
    (h4 : form243 x < 0)
    (h5 : form178 x < 0)
    (h6 : form78 x < 0)
    (h7 : 0 ≤ form1741 x)
    : False := by
  unfold form731 form729 form717 form522 form243 form178 form78 form1741 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 32 would falsify these necessary sign disjuncts. -/
theorem conflict32 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form717 x)
    (h3 : form464 x < 0)
    (h4 : form429 x < 0)
    (h5 : 0 < form424 x)
    (h6 : form78 x < 0)
    (h7 : 0 ≤ form1786 x)
    : False := by
  unfold form731 form729 form717 form464 form429 form424 form78 form1786 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 33 would falsify these necessary sign disjuncts. -/
theorem conflict33 (x : Fin 35 → ℝ)
    (h0 : form1598 x < 0)
    (h1 : 0 < form424 x)
    (h2 : form243 x < 0)
    (h3 : 0 < form227 x)
    (h4 : form178 x < 0)
    (h5 : 0 < form177 x)
    (h6 : 0 < form131 x)
    (h7 : form62 x < 0)
    (h8 : 0 < form41 x)
    : False := by
  unfold form1598 form424 form243 form227 form178 form177 form131 form62 form41 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 34 would falsify these necessary sign disjuncts. -/
theorem conflict34 (x : Fin 35 → ℝ)
    (h0 : 0 < form1168 x)
    (h1 : 0 < form717 x)
    (h2 : form429 x < 0)
    (h3 : form243 x < 0)
    (h4 : 0 < form227 x)
    (h5 : form178 x < 0)
    (h6 : form78 x < 0)
    (h7 : form62 x < 0)
    (h8 : 0 < form61 x)
    : False := by
  unfold form1168 form717 form429 form243 form227 form178 form78 form62 form61 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 35 would falsify these necessary sign disjuncts. -/
theorem conflict35 (x : Fin 35 → ℝ)
    (h0 : 0 < form620 x)
    (h1 : 0 < form615 x)
    (h2 : 0 < form510 x)
    (h3 : form464 x < 0)
    (h4 : 0 < form424 x)
    (h5 : 0 < form375 x)
    (h6 : 0 < form177 x)
    (h7 : 0 < form41 x)
    (h8 : form1164 x ≤ 0)
    : False := by
  unfold form620 form615 form510 form464 form424 form375 form177 form41 form1164 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 36 would falsify these necessary sign disjuncts. -/
theorem conflict36 (x : Fin 35 → ℝ)
    (h0 : 0 < form620 x)
    (h1 : 0 < form615 x)
    (h2 : 0 < form510 x)
    (h3 : form429 x < 0)
    (h4 : 0 < form424 x)
    (h5 : 0 < form375 x)
    (h6 : 0 < form131 x)
    (h7 : 0 < form41 x)
    (h8 : form1588 x ≤ 0)
    : False := by
  unfold form620 form615 form510 form429 form424 form375 form131 form41 form1588 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 37 would falsify these necessary sign disjuncts. -/
theorem conflict37 (x : Fin 35 → ℝ)
    (h0 : form1224 x < 0)
    (h1 : 0 < form717 x)
    (h2 : form429 x < 0)
    (h3 : 0 < form424 x)
    (h4 : form243 x < 0)
    (h5 : 0 < form227 x)
    (h6 : form178 x < 0)
    (h7 : form78 x < 0)
    (h8 : form62 x < 0)
    (h9 : 0 < form61 x)
    : False := by
  unfold form1224 form717 form429 form424 form243 form227 form178 form78 form62 form61 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 38 would falsify these necessary sign disjuncts. -/
theorem conflict38 (x : Fin 35 → ℝ)
    (h0 : form922 x < 0)
    (h1 : 0 < form615 x)
    (h2 : 0 < form519 x)
    (h3 : 0 < form510 x)
    (h4 : 0 < form375 x)
    (h5 : 0 < form227 x)
    (h6 : form115 x < 0)
    (h7 : form78 x < 0)
    (h8 : form62 x < 0)
    (h9 : form1172 x ≤ 0)
    : False := by
  unfold form922 form615 form519 form510 form375 form227 form115 form78 form62 form1172 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 39 would falsify these necessary sign disjuncts. -/
theorem conflict39 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form717 x)
    (h3 : form464 x < 0)
    (h4 : form429 x < 0)
    (h5 : 0 < form424 x)
    (h6 : form243 x < 0)
    (h7 : form178 x < 0)
    (h8 : form78 x < 0)
    (h9 : 0 ≤ form1558 x)
    : False := by
  unfold form731 form729 form717 form464 form429 form424 form243 form178 form78 form1558 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 40 would falsify these necessary sign disjuncts. -/
theorem conflict40 (x : Fin 35 → ℝ)
    (h0 : 0 < form620 x)
    (h1 : 0 < form615 x)
    (h2 : 0 < form510 x)
    (h3 : form464 x < 0)
    (h4 : 0 < form463 x)
    (h5 : 0 < form408 x)
    (h6 : 0 < form375 x)
    (h7 : 0 < form129 x)
    (h8 : form1172 x ≤ 0)
    (h9 : form1556 x ≤ 0)
    : False := by
  unfold form620 form615 form510 form464 form463 form408 form375 form129 form1172 form1556 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 41 would falsify these necessary sign disjuncts. -/
theorem conflict41 (x : Fin 35 → ℝ)
    (h0 : 0 < form620 x)
    (h1 : 0 < form615 x)
    (h2 : 0 < form510 x)
    (h3 : form464 x < 0)
    (h4 : 0 < form463 x)
    (h5 : 0 < form408 x)
    (h6 : 0 < form375 x)
    (h7 : 0 < form129 x)
    (h8 : form1172 x ≤ 0)
    (h9 : form1580 x ≤ 0)
    : False := by
  unfold form620 form615 form510 form464 form463 form408 form375 form129 form1172 form1580 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 42 would falsify these necessary sign disjuncts. -/
theorem conflict42 (x : Fin 35 → ℝ)
    (h0 : 0 < form620 x)
    (h1 : 0 < form615 x)
    (h2 : 0 < form510 x)
    (h3 : form464 x < 0)
    (h4 : 0 < form424 x)
    (h5 : 0 < form375 x)
    (h6 : 0 < form177 x)
    (h7 : 0 < form131 x)
    (h8 : 0 < form41 x)
    (h9 : form1228 x ≤ 0)
    : False := by
  unfold form620 form615 form510 form464 form424 form375 form177 form131 form41 form1228 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 2 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 43 would falsify these necessary sign disjuncts. -/
theorem conflict43 (x : Fin 35 → ℝ)
    (h0 : 0 < form620 x)
    (h1 : 0 < form615 x)
    (h2 : 0 < form510 x)
    (h3 : form429 x < 0)
    (h4 : 0 < form424 x)
    (h5 : 0 < form375 x)
    (h6 : form243 x < 0)
    (h7 : form178 x < 0)
    (h8 : 0 < form131 x)
    (h9 : form1196 x ≤ 0)
    : False := by
  unfold form620 form615 form510 form429 form424 form375 form243 form178 form131 form1196 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 44 would falsify these necessary sign disjuncts. -/
theorem conflict44 (x : Fin 35 → ℝ)
    (h0 : 0 < form615 x)
    (h1 : 0 < form519 x)
    (h2 : 0 < form510 x)
    (h3 : 0 < form375 x)
    (h4 : 0 < form227 x)
    (h5 : form115 x < 0)
    (h6 : form78 x < 0)
    (h7 : form62 x < 0)
    (h8 : form922 x ≤ 0)
    (h9 : form1172 x ≤ 0)
    : False := by
  unfold form615 form519 form510 form375 form227 form115 form78 form62 form922 form1172 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 45 would falsify these necessary sign disjuncts. -/
theorem conflict45 (x : Fin 35 → ℝ)
    (h0 : form1200 x < 0)
    (h1 : 0 < form717 x)
    (h2 : form464 x < 0)
    (h3 : 0 < form424 x)
    (h4 : form243 x < 0)
    (h5 : 0 < form227 x)
    (h6 : form178 x < 0)
    (h7 : 0 < form177 x)
    (h8 : form78 x < 0)
    (h9 : form62 x < 0)
    (h10 : 0 < form41 x)
    : False := by
  unfold form1200 form717 form464 form424 form243 form227 form178 form177 form78 form62 form41 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 46 would falsify these necessary sign disjuncts. -/
theorem conflict46 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form717 x)
    (h3 : form429 x < 0)
    (h4 : 0 < form424 x)
    (h5 : form243 x < 0)
    (h6 : 0 < form227 x)
    (h7 : form178 x < 0)
    (h8 : 0 < form177 x)
    (h9 : form78 x < 0)
    (h10 : form1225 x ≤ 0)
    : False := by
  unfold form731 form729 form717 form429 form424 form243 form227 form178 form177 form78 form1225 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 1 * h8 + 1 * h9 + 1 * h10
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 47 would falsify these necessary sign disjuncts. -/
theorem conflict47 (x : Fin 35 → ℝ)
    (h0 : form1597 x < 0)
    (h1 : 0 < form620 x)
    (h2 : 0 < form615 x)
    (h3 : 0 < form510 x)
    (h4 : 0 < form504 x)
    (h5 : form429 x < 0)
    (h6 : 0 < form424 x)
    (h7 : 0 < form375 x)
    (h8 : form243 x < 0)
    (h9 : 0 < form227 x)
    (h10 : 0 < form131 x)
    (h11 : form62 x < 0)
    : False := by
  unfold form1597 form620 form615 form510 form504 form429 form424 form375 form243 form227 form131 form62 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 1 * h5 + 1 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 2 * h10 + 1 * h11
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 48 would falsify these necessary sign disjuncts. -/
theorem conflict48 (x : Fin 35 → ℝ)
    (h0 : 0 < form979 x)
    (h1 : 0 < form731 x)
    (h2 : 0 < form729 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form522 x)
    (h5 : 0 < form519 x)
    (h6 : form404 x < 0)
    (h7 : 0 < form375 x)
    (h8 : form243 x < 0)
    (h9 : 0 < form227 x)
    (h10 : form178 x < 0)
    (h11 : form115 x < 0)
    (h12 : form114 x < 0)
    (h13 : form78 x < 0)
    (h14 : form1138 x ≤ 0)
    (h15 : form1172 x ≤ 0)
    (h16 : 0 ≤ form1312 x)
    : False := by
  unfold form979 form731 form729 form717 form522 form519 form404 form375 form243 form227 form178 form115 form114 form78 form1138 form1172 form1312 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 2 * h0 + 2 * h1 + 2 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 1 * h6 + 2 * h7 + 1 * h8 + 1 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 3 * h13 + 2 * h14 + 1 * h15 + 1 * h16
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 49 would falsify these necessary sign disjuncts. -/
theorem conflict49 (x : Fin 35 → ℝ)
    (h0 : 0 < form1401 x)
    (h1 : 0 < form979 x)
    (h2 : form793 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form729 x)
    (h5 : 0 < form717 x)
    (h6 : 0 < form522 x)
    (h7 : 0 < form519 x)
    (h8 : form464 x < 0)
    (h9 : 0 < form424 x)
    (h10 : form404 x < 0)
    (h11 : 0 < form375 x)
    (h12 : form132 x < 0)
    (h13 : form115 x < 0)
    (h14 : form78 x < 0)
    (h15 : form62 x < 0)
    (h16 : form1138 x ≤ 0)
    (h17 : form1172 x ≤ 0)
    (h18 : 0 ≤ form1402 x)
    : False := by
  unfold form1401 form979 form793 form731 form729 form717 form522 form519 form464 form424 form404 form375 form132 form115 form78 form62 form1138 form1172 form1402 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 4 * h1 + 2 * h2 + 4 * h3 + 5 * h4 + 5 * h5 + 4 * h6 + 4 * h7 + 2 * h8 + 3 * h9 + 2 * h10 + 4 * h11 + 2 * h12 + 4 * h13 + 7 * h14 + 2 * h15 + 5 * h16 + 2 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 50 would falsify these necessary sign disjuncts. -/
theorem conflict50 (x : Fin 35 → ℝ)
    (h0 : 0 < form1208 x)
    (h1 : 0 < form979 x)
    (h2 : 0 < form731 x)
    (h3 : 0 < form729 x)
    (h4 : 0 < form717 x)
    (h5 : 0 < form522 x)
    (h6 : 0 < form519 x)
    (h7 : 0 < form424 x)
    (h8 : form404 x < 0)
    (h9 : 0 < form375 x)
    (h10 : form243 x < 0)
    (h11 : form178 x < 0)
    (h12 : form132 x < 0)
    (h13 : form115 x < 0)
    (h14 : form78 x < 0)
    (h15 : form1096 x ≤ 0)
    (h16 : form1138 x ≤ 0)
    (h17 : form1172 x ≤ 0)
    (h18 : 0 ≤ form1209 x)
    : False := by
  unfold form1208 form979 form731 form729 form717 form522 form519 form424 form404 form375 form243 form178 form132 form115 form78 form1096 form1138 form1172 form1209 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 4 * h1 + 5 * h2 + 5 * h3 + 4 * h4 + 5 * h5 + 4 * h6 + 2 * h7 + 2 * h8 + 4 * h9 + 2 * h10 + 4 * h11 + 2 * h12 + 4 * h13 + 6 * h14 + 2 * h15 + 6 * h16 + 2 * h17 + 1 * h18
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 51 would falsify these necessary sign disjuncts. -/
theorem conflict51 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form717 x)
    (h3 : 0 < form519 x)
    (h4 : form464 x < 0)
    (h5 : form429 x < 0)
    (h6 : 0 < form424 x)
    (h7 : form404 x < 0)
    (h8 : 0 < form375 x)
    (h9 : form243 x < 0)
    (h10 : 0 < form227 x)
    (h11 : form178 x < 0)
    (h12 : 0 < form177 x)
    (h13 : 0 < form176 x)
    (h14 : form115 x < 0)
    (h15 : form78 x < 0)
    (h16 : form62 x < 0)
    (h17 : 0 < form61 x)
    (h18 : 0 < form41 x)
    (h19 : 0 ≤ form1161 x)
    : False := by
  unfold form731 form729 form717 form519 form464 form429 form424 form404 form375 form243 form227 form178 form177 form176 form115 form78 form62 form61 form41 form1161 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 2 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 3 * h11 + 2 * h12 + 1 * h13 + 2 * h14 + 2 * h15 + 1 * h16 + 1 * h17 + 1 * h18 + 1 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 52 would falsify these necessary sign disjuncts. -/
theorem conflict52 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form717 x)
    (h3 : 0 < form519 x)
    (h4 : form464 x < 0)
    (h5 : form429 x < 0)
    (h6 : 0 < form424 x)
    (h7 : form404 x < 0)
    (h8 : 0 < form375 x)
    (h9 : form243 x < 0)
    (h10 : 0 < form227 x)
    (h11 : form178 x < 0)
    (h12 : 0 < form177 x)
    (h13 : 0 < form176 x)
    (h14 : form115 x < 0)
    (h15 : form78 x < 0)
    (h16 : form62 x < 0)
    (h17 : 0 < form61 x)
    (h18 : 0 < form41 x)
    (h19 : 0 ≤ form1264 x)
    : False := by
  unfold form731 form729 form717 form519 form464 form429 form424 form404 form375 form243 form227 form178 form177 form176 form115 form78 form62 form61 form41 form1264 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 2 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 3 * h11 + 1 * h12 + 1 * h13 + 2 * h14 + 2 * h15 + 1 * h16 + 1 * h17 + 1 * h18 + 1 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 53 would falsify these necessary sign disjuncts. -/
theorem conflict53 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : 0 < form729 x)
    (h2 : 0 < form717 x)
    (h3 : 0 < form519 x)
    (h4 : form464 x < 0)
    (h5 : form429 x < 0)
    (h6 : 0 < form424 x)
    (h7 : form404 x < 0)
    (h8 : 0 < form375 x)
    (h9 : form243 x < 0)
    (h10 : 0 < form227 x)
    (h11 : form178 x < 0)
    (h12 : 0 < form177 x)
    (h13 : 0 < form176 x)
    (h14 : form115 x < 0)
    (h15 : form78 x < 0)
    (h16 : form62 x < 0)
    (h17 : 0 < form61 x)
    (h18 : 0 < form41 x)
    (h19 : 0 ≤ form1778 x)
    : False := by
  unfold form731 form729 form717 form519 form464 form429 form424 form404 form375 form243 form227 form178 form177 form176 form115 form78 form62 form61 form41 form1778 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 2 * h3 + 1 * h4 + 2 * h5 + 2 * h6 + 1 * h7 + 1 * h8 + 2 * h9 + 1 * h10 + 2 * h11 + 1 * h12 + 1 * h13 + 2 * h14 + 2 * h15 + 1 * h16 + 1 * h17 + 1 * h18 + 1 * h19
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 54 would falsify these necessary sign disjuncts. -/
theorem conflict54 (x : Fin 35 → ℝ)
    (h0 : 0 < form620 x)
    (h1 : 0 < form615 x)
    (h2 : 0 < form519 x)
    (h3 : 0 < form510 x)
    (h4 : form464 x < 0)
    (h5 : form429 x < 0)
    (h6 : 0 < form424 x)
    (h7 : form404 x < 0)
    (h8 : 0 < form375 x)
    (h9 : form243 x < 0)
    (h10 : 0 < form227 x)
    (h11 : form178 x < 0)
    (h12 : 0 < form177 x)
    (h13 : 0 < form176 x)
    (h14 : 0 < form131 x)
    (h15 : form115 x < 0)
    (h16 : form78 x < 0)
    (h17 : form62 x < 0)
    (h18 : 0 < form61 x)
    (h19 : 0 < form41 x)
    (h20 : form1156 x ≤ 0)
    : False := by
  unfold form620 form615 form519 form510 form464 form429 form424 form404 form375 form243 form227 form178 form177 form176 form131 form115 form78 form62 form61 form41 form1156 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 2 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 2 * h10 + 2 * h11 + 2 * h12 + 1 * h13 + 2 * h14 + 2 * h15 + 1 * h16 + 1 * h17 + 1 * h18 + 2 * h19 + 1 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 55 would falsify these necessary sign disjuncts. -/
theorem conflict55 (x : Fin 35 → ℝ)
    (h0 : 0 < form620 x)
    (h1 : 0 < form615 x)
    (h2 : 0 < form519 x)
    (h3 : 0 < form510 x)
    (h4 : form464 x < 0)
    (h5 : form429 x < 0)
    (h6 : 0 < form424 x)
    (h7 : form404 x < 0)
    (h8 : 0 < form375 x)
    (h9 : form243 x < 0)
    (h10 : 0 < form227 x)
    (h11 : form178 x < 0)
    (h12 : 0 < form177 x)
    (h13 : 0 < form176 x)
    (h14 : 0 < form131 x)
    (h15 : form115 x < 0)
    (h16 : form78 x < 0)
    (h17 : form62 x < 0)
    (h18 : 0 < form61 x)
    (h19 : 0 < form41 x)
    (h20 : form1180 x ≤ 0)
    : False := by
  unfold form620 form615 form519 form510 form464 form429 form424 form404 form375 form243 form227 form178 form177 form176 form131 form115 form78 form62 form61 form41 form1180 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 2 * h5 + 3 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 2 * h10 + 2 * h11 + 2 * h12 + 1 * h13 + 2 * h14 + 2 * h15 + 1 * h16 + 1 * h17 + 1 * h18 + 2 * h19 + 1 * h20
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 56 would falsify these necessary sign disjuncts. -/
theorem conflict56 (x : Fin 35 → ℝ)
    (h0 : 0 < form620 x)
    (h1 : 0 < form615 x)
    (h2 : 0 < form519 x)
    (h3 : 0 < form510 x)
    (h4 : form464 x < 0)
    (h5 : form429 x < 0)
    (h6 : 0 < form424 x)
    (h7 : form404 x < 0)
    (h8 : 0 < form375 x)
    (h9 : form243 x < 0)
    (h10 : 0 < form227 x)
    (h11 : form178 x < 0)
    (h12 : 0 < form177 x)
    (h13 : 0 < form176 x)
    (h14 : 0 < form131 x)
    (h15 : form115 x < 0)
    (h16 : form78 x < 0)
    (h17 : form62 x < 0)
    (h18 : 0 < form61 x)
    (h19 : 0 < form41 x)
    (h20 : form1204 x ≤ 0)
    : False := by
  unfold form620 form615 form519 form510 form464 form429 form424 form404 form375 form243 form227 form178 form177 form176 form131 form115 form78 form62 form61 form41 form1204 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 2 * h2 + 1 * h3 + 1 * h4 + 1 * h5 + 3 * h6 + 1 * h7 + 2 * h8 + 1 * h9 + 2 * h10 + 2 * h11 + 2 * h12 + 1 * h13 + 2 * h14 + 2 * h15 + 1 * h16 + 1 * h17 + 1 * h18 + 2 * h19 + 1 * h20
  exact (lt_irrefl _ impossible)

#print axioms conflict56
end E827Upper.Hard34343976960
