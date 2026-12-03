module

public import Proof.HardForms
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace E827Upper.Hard34327199744
set_option maxHeartbeats 0
set_option maxRecDepth 20000

/-- Falsifying clause 100 would falsify these necessary sign disjuncts. -/
theorem conflict100 (x : Fin 35 → ℝ)
    (h0 : 0 < form1732 x)
    (h1 : 0 < form1096 x)
    (h2 : form1066 x < 0)
    (h3 : 0 < form179 x)
    : False := by
  unfold form1732 form1096 form1066 form179 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 101 would falsify these necessary sign disjuncts. -/
theorem conflict101 (x : Fin 35 → ℝ)
    (h0 : 0 < form1732 x)
    (h1 : 0 < form1096 x)
    (h2 : 0 < form179 x)
    (h3 : form1066 x ≤ 0)
    : False := by
  unfold form1732 form1096 form179 form1066 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 102 would falsify these necessary sign disjuncts. -/
theorem conflict102 (x : Fin 35 → ℝ)
    (h0 : 0 < form1732 x)
    (h1 : 0 < form179 x)
    (h2 : form1066 x ≤ 0)
    (h3 : 0 ≤ form1096 x)
    : False := by
  unfold form1732 form179 form1066 form1096 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 103 would falsify these necessary sign disjuncts. -/
theorem conflict103 (x : Fin 35 → ℝ)
    (h0 : 0 < form1707 x)
    (h1 : form765 x < 0)
    (h2 : 0 < form757 x)
    (h3 : form735 x < 0)
    : False := by
  unfold form1707 form765 form757 form735 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 104 would falsify these necessary sign disjuncts. -/
theorem conflict104 (x : Fin 35 → ℝ)
    (h0 : form1685 x < 0)
    (h1 : 0 < form463 x)
    (h2 : 0 < form129 x)
    (h3 : form1108 x ≤ 0)
    : False := by
  unfold form1685 form463 form129 form1108 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 105 would falsify these necessary sign disjuncts. -/
theorem conflict105 (x : Fin 35 → ℝ)
    (h0 : form1629 x < 0)
    (h1 : 0 < form246 x)
    (h2 : 0 < form179 x)
    (h3 : 0 < form175 x)
    : False := by
  unfold form1629 form246 form179 form175 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 106 would falsify these necessary sign disjuncts. -/
theorem conflict106 (x : Fin 35 → ℝ)
    (h0 : form1626 x < 0)
    (h1 : 0 < form1066 x)
    (h2 : 0 < form429 x)
    (h3 : 0 < form246 x)
    : False := by
  unfold form1626 form1066 form429 form246 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 107 would falsify these necessary sign disjuncts. -/
theorem conflict107 (x : Fin 35 → ℝ)
    (h0 : form1626 x < 0)
    (h1 : 0 < form429 x)
    (h2 : 0 < form246 x)
    (h3 : 0 ≤ form1066 x)
    : False := by
  unfold form1626 form429 form246 form1066 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 108 would falsify these necessary sign disjuncts. -/
theorem conflict108 (x : Fin 35 → ℝ)
    (h0 : form1626 x < 0)
    (h1 : 0 < form429 x)
    (h2 : form1480 x ≤ 0)
    (h3 : 0 ≤ form1551 x)
    : False := by
  unfold form1626 form429 form1480 form1551 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 109 would falsify these necessary sign disjuncts. -/
theorem conflict109 (x : Fin 35 → ℝ)
    (h0 : 0 < form1596 x)
    (h1 : form1044 x ≤ 0)
    (h2 : form1401 x ≤ 0)
    (h3 : form1685 x ≤ 0)
    : False := by
  unfold form1596 form1044 form1401 form1685 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 110 would falsify these necessary sign disjuncts. -/
theorem conflict110 (x : Fin 35 → ℝ)
    (h0 : 0 < form1577 x)
    (h1 : 0 ≤ form808 x)
    (h2 : 0 ≤ form955 x)
    (h3 : form1612 x ≤ 0)
    : False := by
  unfold form1577 form808 form955 form1612 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 2 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 111 would falsify these necessary sign disjuncts. -/
theorem conflict111 (x : Fin 35 → ℝ)
    (h0 : form1504 x < 0)
    (h1 : 0 < form719 x)
    (h2 : form115 x < 0)
    (h3 : 0 ≤ form1551 x)
    : False := by
  unfold form1504 form719 form115 form1551 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 112 would falsify these necessary sign disjuncts. -/
theorem conflict112 (x : Fin 35 → ℝ)
    (h0 : 0 < form1480 x)
    (h1 : 0 < form522 x)
    (h2 : 0 < form463 x)
    (h3 : form1504 x ≤ 0)
    : False := by
  unfold form1480 form522 form463 form1504 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 113 would falsify these necessary sign disjuncts. -/
theorem conflict113 (x : Fin 35 → ℝ)
    (h0 : 0 < form1480 x)
    (h1 : form404 x < 0)
    (h2 : 0 ≤ form1378 x)
    (h3 : form1732 x ≤ 0)
    : False := by
  unfold form1480 form404 form1378 form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 114 would falsify these necessary sign disjuncts. -/
theorem conflict114 (x : Fin 35 → ℝ)
    (h0 : 0 < form1378 x)
    (h1 : form1216 x < 0)
    (h2 : 0 < form429 x)
    (h3 : form1732 x ≤ 0)
    : False := by
  unfold form1378 form1216 form429 form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 115 would falsify these necessary sign disjuncts. -/
theorem conflict115 (x : Fin 35 → ℝ)
    (h0 : 0 < form1378 x)
    (h1 : 0 < form429 x)
    (h2 : form1216 x ≤ 0)
    (h3 : form1732 x ≤ 0)
    : False := by
  unfold form1378 form429 form1216 form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 116 would falsify these necessary sign disjuncts. -/
theorem conflict116 (x : Fin 35 → ℝ)
    (h0 : 0 < form1370 x)
    (h1 : 0 < form41 x)
    (h2 : 0 < form39 x)
    (h3 : form1444 x ≤ 0)
    : False := by
  unfold form1370 form41 form39 form1444 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 117 would falsify these necessary sign disjuncts. -/
theorem conflict117 (x : Fin 35 → ℝ)
    (h0 : 0 < form1364 x)
    (h1 : form1068 x ≤ 0)
    (h2 : form1486 x ≤ 0)
    (h3 : form1649 x ≤ 0)
    : False := by
  unfold form1364 form1068 form1486 form1649 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 118 would falsify these necessary sign disjuncts. -/
theorem conflict118 (x : Fin 35 → ℝ)
    (h0 : 0 < form1356 x)
    (h1 : 0 < form519 x)
    (h2 : form115 x < 0)
    (h3 : form1340 x ≤ 0)
    : False := by
  unfold form1356 form519 form115 form1340 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 119 would falsify these necessary sign disjuncts. -/
theorem conflict119 (x : Fin 35 → ℝ)
    (h0 : 0 < form1356 x)
    (h1 : form78 x < 0)
    (h2 : form1239 x ≤ 0)
    (h3 : form1733 x ≤ 0)
    : False := by
  unfold form1356 form78 form1239 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 120 would falsify these necessary sign disjuncts. -/
theorem conflict120 (x : Fin 35 → ℝ)
    (h0 : 0 < form1344 x)
    (h1 : 0 < form978 x)
    (h2 : 0 < form519 x)
    (h3 : form1356 x ≤ 0)
    : False := by
  unfold form1344 form978 form519 form1356 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 121 would falsify these necessary sign disjuncts. -/
theorem conflict121 (x : Fin 35 → ℝ)
    (h0 : 0 < form1307 x)
    (h1 : 0 < form757 x)
    (h2 : form750 x < 0)
    (h3 : form740 x < 0)
    : False := by
  unfold form1307 form757 form750 form740 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 122 would falsify these necessary sign disjuncts. -/
theorem conflict122 (x : Fin 35 → ℝ)
    (h0 : 0 < form1236 x)
    (h1 : 0 < form246 x)
    (h2 : 0 ≤ form1480 x)
    (h3 : form1612 x ≤ 0)
    : False := by
  unfold form1236 form246 form1480 form1612 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 123 would falsify these necessary sign disjuncts. -/
theorem conflict123 (x : Fin 35 → ℝ)
    (h0 : form1216 x < 0)
    (h1 : 0 < form429 x)
    (h2 : 0 ≤ form1378 x)
    (h3 : form1732 x ≤ 0)
    : False := by
  unfold form1216 form429 form1378 form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 124 would falsify these necessary sign disjuncts. -/
theorem conflict124 (x : Fin 35 → ℝ)
    (h0 : form1201 x < 0)
    (h1 : 0 ≤ form843 x)
    (h2 : 0 ≤ form1401 x)
    (h3 : form1612 x ≤ 0)
    : False := by
  unfold form1201 form843 form1401 form1612 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 125 would falsify these necessary sign disjuncts. -/
theorem conflict125 (x : Fin 35 → ℝ)
    (h0 : 0 < form1096 x)
    (h1 : form1066 x < 0)
    (h2 : 0 < form179 x)
    (h3 : 0 ≤ form1732 x)
    : False := by
  unfold form1096 form1066 form179 form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 126 would falsify these necessary sign disjuncts. -/
theorem conflict126 (x : Fin 35 → ℝ)
    (h0 : 0 < form1066 x)
    (h1 : 0 < form246 x)
    (h2 : 0 ≤ form1480 x)
    (h3 : form1551 x ≤ 0)
    : False := by
  unfold form1066 form246 form1480 form1551 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 127 would falsify these necessary sign disjuncts. -/
theorem conflict127 (x : Fin 35 → ℝ)
    (h0 : form1066 x < 0)
    (h1 : 0 < form179 x)
    (h2 : 0 < form175 x)
    (h3 : 0 ≤ form1124 x)
    : False := by
  unfold form1066 form179 form175 form1124 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 128 would falsify these necessary sign disjuncts. -/
theorem conflict128 (x : Fin 35 → ℝ)
    (h0 : form1044 x < 0)
    (h1 : form1401 x ≤ 0)
    (h2 : 0 ≤ form1596 x)
    (h3 : form1685 x ≤ 0)
    : False := by
  unfold form1044 form1401 form1596 form1685 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 129 would falsify these necessary sign disjuncts. -/
theorem conflict129 (x : Fin 35 → ℝ)
    (h0 : 0 < form878 x)
    (h1 : form821 x < 0)
    (h2 : form765 x < 0)
    (h3 : 0 < form756 x)
    : False := by
  unfold form878 form821 form765 form756 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 130 would falsify these necessary sign disjuncts. -/
theorem conflict130 (x : Fin 35 → ℝ)
    (h0 : form821 x < 0)
    (h1 : form765 x < 0)
    (h2 : 0 < form756 x)
    (h3 : 0 ≤ form878 x)
    : False := by
  unfold form821 form765 form756 form878 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 131 would falsify these necessary sign disjuncts. -/
theorem conflict131 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : form115 x < 0)
    (h2 : form1058 x ≤ 0)
    (h3 : 0 ≤ form1066 x)
    : False := by
  unfold form719 form115 form1058 form1066 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 132 would falsify these necessary sign disjuncts. -/
theorem conflict132 (x : Fin 35 → ℝ)
    (h0 : 0 < form522 x)
    (h1 : 0 < form463 x)
    (h2 : 0 ≤ form1480 x)
    (h3 : form1504 x ≤ 0)
    : False := by
  unfold form522 form463 form1480 form1504 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 133 would falsify these necessary sign disjuncts. -/
theorem conflict133 (x : Fin 35 → ℝ)
    (h0 : 0 < form519 x)
    (h1 : form115 x < 0)
    (h2 : form1340 x ≤ 0)
    (h3 : 0 ≤ form1356 x)
    : False := by
  unfold form519 form115 form1340 form1356 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 134 would falsify these necessary sign disjuncts. -/
theorem conflict134 (x : Fin 35 → ℝ)
    (h0 : form464 x < 0)
    (h1 : 0 < form463 x)
    (h2 : 0 ≤ form1306 x)
    (h3 : form1578 x ≤ 0)
    : False := by
  unfold form464 form463 form1306 form1578 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 135 would falsify these necessary sign disjuncts. -/
theorem conflict135 (x : Fin 35 → ℝ)
    (h0 : form464 x < 0)
    (h1 : 0 < form463 x)
    (h2 : 0 ≤ form1401 x)
    (h3 : form1649 x ≤ 0)
    : False := by
  unfold form464 form463 form1401 form1649 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 136 would falsify these necessary sign disjuncts. -/
theorem conflict136 (x : Fin 35 → ℝ)
    (h0 : 0 < form463 x)
    (h1 : 0 < form129 x)
    (h2 : form1108 x ≤ 0)
    (h3 : form1685 x ≤ 0)
    : False := by
  unfold form463 form129 form1108 form1685 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 137 would falsify these necessary sign disjuncts. -/
theorem conflict137 (x : Fin 35 → ℝ)
    (h0 : 0 < form463 x)
    (h1 : 0 ≤ form1401 x)
    (h2 : form1580 x ≤ 0)
    (h3 : 0 ≤ form1684 x)
    : False := by
  unfold form463 form1401 form1580 form1684 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 138 would falsify these necessary sign disjuncts. -/
theorem conflict138 (x : Fin 35 → ℝ)
    (h0 : 0 < form463 x)
    (h1 : 0 ≤ form1401 x)
    (h2 : form1596 x ≤ 0)
    (h3 : 0 ≤ form1708 x)
    : False := by
  unfold form463 form1401 form1596 form1708 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 139 would falsify these necessary sign disjuncts. -/
theorem conflict139 (x : Fin 35 → ℝ)
    (h0 : 0 < form429 x)
    (h1 : form404 x < 0)
    (h2 : 0 ≤ form1240 x)
    (h3 : 0 ≤ form1704 x)
    : False := by
  unfold form429 form404 form1240 form1704 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 140 would falsify these necessary sign disjuncts. -/
theorem conflict140 (x : Fin 35 → ℝ)
    (h0 : 0 < form429 x)
    (h1 : 0 < form246 x)
    (h2 : 0 ≤ form1066 x)
    (h3 : form1626 x ≤ 0)
    : False := by
  unfold form429 form246 form1066 form1626 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 141 would falsify these necessary sign disjuncts. -/
theorem conflict141 (x : Fin 35 → ℝ)
    (h0 : 0 < form429 x)
    (h1 : form1480 x ≤ 0)
    (h2 : form1542 x ≤ 0)
    (h3 : 0 ≤ form1612 x)
    : False := by
  unfold form429 form1480 form1542 form1612 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 142 would falsify these necessary sign disjuncts. -/
theorem conflict142 (x : Fin 35 → ℝ)
    (h0 : form404 x < 0)
    (h1 : form115 x < 0)
    (h2 : 0 ≤ form1239 x)
    (h3 : 0 ≤ form1527 x)
    : False := by
  unfold form404 form115 form1239 form1527 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 143 would falsify these necessary sign disjuncts. -/
theorem conflict143 (x : Fin 35 → ℝ)
    (h0 : 0 < form267 x)
    (h1 : form1486 x ≤ 0)
    (h2 : form1578 x ≤ 0)
    (h3 : 0 ≤ form1788 x)
    : False := by
  unfold form267 form1486 form1578 form1788 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 144 would falsify these necessary sign disjuncts. -/
theorem conflict144 (x : Fin 35 → ℝ)
    (h0 : 0 < form246 x)
    (h1 : 0 < form179 x)
    (h2 : 0 < form175 x)
    (h3 : form1629 x ≤ 0)
    : False := by
  unfold form246 form179 form175 form1629 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 145 would falsify these necessary sign disjuncts. -/
theorem conflict145 (x : Fin 35 → ℝ)
    (h0 : 0 < form246 x)
    (h1 : 0 ≤ form1066 x)
    (h2 : 0 ≤ form1480 x)
    (h3 : form1551 x ≤ 0)
    : False := by
  unfold form246 form1066 form1480 form1551 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 146 would falsify these necessary sign disjuncts. -/
theorem conflict146 (x : Fin 35 → ℝ)
    (h0 : form132 x < 0)
    (h1 : form62 x < 0)
    (h2 : form1425 x ≤ 0)
    (h3 : 0 ≤ form1612 x)
    : False := by
  unfold form132 form62 form1425 form1612 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 147 would falsify these necessary sign disjuncts. -/
theorem conflict147 (x : Fin 35 → ℝ)
    (h0 : form132 x < 0)
    (h1 : 0 ≤ form1116 x)
    (h2 : form1330 x ≤ 0)
    (h3 : 0 ≤ form1788 x)
    : False := by
  unfold form132 form1116 form1330 form1788 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 148 would falsify these necessary sign disjuncts. -/
theorem conflict148 (x : Fin 35 → ℝ)
    (h0 : 0 < form129 x)
    (h1 : 0 < form41 x)
    (h2 : form1068 x ≤ 0)
    (h3 : form1684 x ≤ 0)
    : False := by
  unfold form129 form41 form1068 form1684 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 149 would falsify these necessary sign disjuncts. -/
theorem conflict149 (x : Fin 35 → ℝ)
    (h0 : 0 < form129 x)
    (h1 : 0 < form41 x)
    (h2 : form1364 x ≤ 0)
    (h3 : 0 ≤ form1425 x)
    : False := by
  unfold form129 form41 form1364 form1425 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 150 would falsify these necessary sign disjuncts. -/
theorem conflict150 (x : Fin 35 → ℝ)
    (h0 : form115 x < 0)
    (h1 : form78 x < 0)
    (h2 : 0 ≤ form1060 x)
    (h3 : form1096 x ≤ 0)
    : False := by
  unfold form115 form78 form1060 form1096 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 151 would falsify these necessary sign disjuncts. -/
theorem conflict151 (x : Fin 35 → ℝ)
    (h0 : 0 < form111 x)
    (h1 : 0 < form39 x)
    (h2 : form1028 x ≤ 0)
    (h3 : form1684 x ≤ 0)
    : False := by
  unfold form111 form39 form1028 form1684 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 152 would falsify these necessary sign disjuncts. -/
theorem conflict152 (x : Fin 35 → ℝ)
    (h0 : 0 < form57 x)
    (h1 : 0 ≤ form1044 x)
    (h2 : 0 ≤ form1462 x)
    (h3 : form1486 x ≤ 0)
    : False := by
  unfold form57 form1044 form1462 form1486 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 153 would falsify these necessary sign disjuncts. -/
theorem conflict153 (x : Fin 35 → ℝ)
    (h0 : 0 < form41 x)
    (h1 : 0 < form39 x)
    (h2 : form1036 x ≤ 0)
    (h3 : 0 ≤ form1108 x)
    : False := by
  unfold form41 form39 form1036 form1108 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 154 would falsify these necessary sign disjuncts. -/
theorem conflict154 (x : Fin 35 → ℝ)
    (h0 : 0 < form36 x)
    (h1 : 0 ≤ form1028 x)
    (h2 : 0 ≤ form1207 x)
    (h3 : form1231 x ≤ 0)
    : False := by
  unfold form36 form1028 form1207 form1231 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 155 would falsify these necessary sign disjuncts. -/
theorem conflict155 (x : Fin 35 → ℝ)
    (h0 : form1733 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form524 x)
    (h3 : form1239 x ≤ 0)
    (h4 : 0 ≤ form1378 x)
    : False := by
  unfold form1733 form719 form524 form1239 form1378 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 156 would falsify these necessary sign disjuncts. -/
theorem conflict156 (x : Fin 35 → ℝ)
    (h0 : 0 < form1732 x)
    (h1 : form1378 x < 0)
    (h2 : 0 < form1096 x)
    (h3 : 0 < form246 x)
    (h4 : 0 < form179 x)
    : False := by
  unfold form1732 form1378 form1096 form246 form179 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 157 would falsify these necessary sign disjuncts. -/
theorem conflict157 (x : Fin 35 → ℝ)
    (h0 : 0 < form1731 x)
    (h1 : form765 x < 0)
    (h2 : 0 < form757 x)
    (h3 : form738 x < 0)
    (h4 : form735 x < 0)
    : False := by
  unfold form1731 form765 form757 form738 form735 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 158 would falsify these necessary sign disjuncts. -/
theorem conflict158 (x : Fin 35 → ℝ)
    (h0 : form1685 x < 0)
    (h1 : 0 < form463 x)
    (h2 : 0 < form129 x)
    (h3 : 0 < form41 x)
    (h4 : form1076 x ≤ 0)
    : False := by
  unfold form1685 form463 form129 form41 form1076 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 159 would falsify these necessary sign disjuncts. -/
theorem conflict159 (x : Fin 35 → ℝ)
    (h0 : form1551 x < 0)
    (h1 : 0 < form1066 x)
    (h2 : 0 < form429 x)
    (h3 : 0 < form246 x)
    (h4 : 0 ≤ form1704 x)
    : False := by
  unfold form1551 form1066 form429 form246 form1704 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 160 would falsify these necessary sign disjuncts. -/
theorem conflict160 (x : Fin 35 → ℝ)
    (h0 : form1551 x < 0)
    (h1 : 0 < form522 x)
    (h2 : 0 < form519 x)
    (h3 : 0 < form463 x)
    (h4 : 0 ≤ form1527 x)
    : False := by
  unfold form1551 form522 form519 form463 form1527 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 161 would falsify these necessary sign disjuncts. -/
theorem conflict161 (x : Fin 35 → ℝ)
    (h0 : form1551 x < 0)
    (h1 : 0 < form429 x)
    (h2 : 0 < form246 x)
    (h3 : 0 ≤ form1066 x)
    (h4 : 0 ≤ form1704 x)
    : False := by
  unfold form1551 form429 form246 form1066 form1704 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 162 would falsify these necessary sign disjuncts. -/
theorem conflict162 (x : Fin 35 → ℝ)
    (h0 : form1534 x < 0)
    (h1 : 0 ≤ form1044 x)
    (h2 : form1108 x ≤ 0)
    (h3 : 0 ≤ form1370 x)
    (h4 : form1578 x ≤ 0)
    : False := by
  unfold form1534 form1044 form1108 form1370 form1578 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 163 would falsify these necessary sign disjuncts. -/
theorem conflict163 (x : Fin 35 → ℝ)
    (h0 : form1504 x < 0)
    (h1 : form1378 x < 0)
    (h2 : 0 < form522 x)
    (h3 : 0 < form463 x)
    (h4 : 0 ≤ form1551 x)
    : False := by
  unfold form1504 form1378 form522 form463 form1551 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 164 would falsify these necessary sign disjuncts. -/
theorem conflict164 (x : Fin 35 → ℝ)
    (h0 : form1504 x < 0)
    (h1 : 0 < form522 x)
    (h2 : 0 < form463 x)
    (h3 : 0 < form429 x)
    (h4 : 0 ≤ form1704 x)
    : False := by
  unfold form1504 form522 form463 form429 form1704 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 165 would falsify these necessary sign disjuncts. -/
theorem conflict165 (x : Fin 35 → ℝ)
    (h0 : form1370 x < 0)
    (h1 : form1044 x ≤ 0)
    (h2 : 0 ≤ form1108 x)
    (h3 : 0 ≤ form1534 x)
    (h4 : 0 ≤ form1578 x)
    : False := by
  unfold form1370 form1044 form1108 form1534 form1578 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 166 would falsify these necessary sign disjuncts. -/
theorem conflict166 (x : Fin 35 → ℝ)
    (h0 : 0 < form1096 x)
    (h1 : 0 < form246 x)
    (h2 : 0 < form179 x)
    (h3 : form1378 x ≤ 0)
    (h4 : 0 ≤ form1732 x)
    : False := by
  unfold form1096 form246 form179 form1378 form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 167 would falsify these necessary sign disjuncts. -/
theorem conflict167 (x : Fin 35 → ℝ)
    (h0 : 0 < form1066 x)
    (h1 : 0 < form429 x)
    (h2 : 0 < form246 x)
    (h3 : form1551 x ≤ 0)
    (h4 : 0 ≤ form1704 x)
    : False := by
  unfold form1066 form429 form246 form1551 form1704 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 168 would falsify these necessary sign disjuncts. -/
theorem conflict168 (x : Fin 35 → ℝ)
    (h0 : 0 < form731 x)
    (h1 : form464 x < 0)
    (h2 : form118 x < 0)
    (h3 : 0 ≤ form1504 x)
    (h4 : form1649 x ≤ 0)
    : False := by
  unfold form731 form464 form118 form1504 form1649 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 169 would falsify these necessary sign disjuncts. -/
theorem conflict169 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form689 x)
    (h2 : 0 < form246 x)
    (h3 : form1693 x ≤ 0)
    (h4 : form1733 x ≤ 0)
    : False := by
  unfold form719 form689 form246 form1693 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 170 would falsify these necessary sign disjuncts. -/
theorem conflict170 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form624 x)
    (h2 : form1191 x ≤ 0)
    (h3 : form1733 x ≤ 0)
    (h4 : 0 ≤ form1786 x)
    : False := by
  unfold form719 form624 form1191 form1733 form1786 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 171 would falsify these necessary sign disjuncts. -/
theorem conflict171 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form524 x)
    (h2 : 0 < form246 x)
    (h3 : 0 ≤ form1066 x)
    (h4 : form1372 x ≤ 0)
    : False := by
  unfold form719 form524 form246 form1066 form1372 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 172 would falsify these necessary sign disjuncts. -/
theorem conflict172 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form524 x)
    (h2 : form80 x < 0)
    (h3 : form1356 x ≤ 0)
    (h4 : 0 ≤ form1452 x)
    : False := by
  unfold form719 form524 form80 form1356 form1452 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 173 would falsify these necessary sign disjuncts. -/
theorem conflict173 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form524 x)
    (h2 : form1239 x ≤ 0)
    (h3 : 0 ≤ form1378 x)
    (h4 : form1733 x ≤ 0)
    : False := by
  unfold form719 form524 form1239 form1378 form1733 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 174 would falsify these necessary sign disjuncts. -/
theorem conflict174 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form524 x)
    (h2 : form1372 x ≤ 0)
    (h3 : form1480 x ≤ 0)
    (h4 : 0 ≤ form1551 x)
    : False := by
  unfold form719 form524 form1372 form1480 form1551 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 175 would falsify these necessary sign disjuncts. -/
theorem conflict175 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : 0 < form370 x)
    (h2 : form115 x < 0)
    (h3 : form1504 x ≤ 0)
    (h4 : 0 ≤ form1527 x)
    : False := by
  unfold form719 form370 form115 form1504 form1527 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 176 would falsify these necessary sign disjuncts. -/
theorem conflict176 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : form307 x < 0)
    (h2 : form196 x < 0)
    (h3 : form1191 x ≤ 0)
    (h4 : 0 ≤ form1812 x)
    : False := by
  unfold form719 form307 form196 form1191 form1812 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 177 would falsify these necessary sign disjuncts. -/
theorem conflict177 (x : Fin 35 → ℝ)
    (h0 : 0 < form719 x)
    (h1 : form115 x < 0)
    (h2 : 0 ≤ form1378 x)
    (h3 : 0 ≤ form1480 x)
    (h4 : form1504 x ≤ 0)
    : False := by
  unfold form719 form115 form1378 form1480 form1504 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 178 would falsify these necessary sign disjuncts. -/
theorem conflict178 (x : Fin 35 → ℝ)
    (h0 : 0 < form689 x)
    (h1 : form78 x < 0)
    (h2 : form62 x < 0)
    (h3 : 0 ≤ form1052 x)
    (h4 : form1124 x ≤ 0)
    : False := by
  unfold form689 form78 form62 form1052 form1124 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 179 would falsify these necessary sign disjuncts. -/
theorem conflict179 (x : Fin 35 → ℝ)
    (h0 : 0 < form524 x)
    (h1 : 0 < form522 x)
    (h2 : 0 < form179 x)
    (h3 : form1044 x ≤ 0)
    (h4 : 0 ≤ form1116 x)
    : False := by
  unfold form524 form522 form179 form1044 form1116 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 180 would falsify these necessary sign disjuncts. -/
theorem conflict180 (x : Fin 35 → ℝ)
    (h0 : 0 < form522 x)
    (h1 : 0 < form519 x)
    (h2 : 0 < form463 x)
    (h3 : 0 ≤ form1527 x)
    (h4 : form1551 x ≤ 0)
    : False := by
  unfold form522 form519 form463 form1527 form1551 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 181 would falsify these necessary sign disjuncts. -/
theorem conflict181 (x : Fin 35 → ℝ)
    (h0 : 0 < form522 x)
    (h1 : 0 < form463 x)
    (h2 : 0 < form429 x)
    (h3 : form1504 x ≤ 0)
    (h4 : 0 ≤ form1704 x)
    : False := by
  unfold form522 form463 form429 form1504 form1704 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 182 would falsify these necessary sign disjuncts. -/
theorem conflict182 (x : Fin 35 → ℝ)
    (h0 : 0 < form522 x)
    (h1 : 0 < form463 x)
    (h2 : 0 ≤ form1480 x)
    (h3 : form1612 x ≤ 0)
    (h4 : 0 ≤ form1716 x)
    : False := by
  unfold form522 form463 form1480 form1612 form1716 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 183 would falsify these necessary sign disjuncts. -/
theorem conflict183 (x : Fin 35 → ℝ)
    (h0 : 0 < form463 x)
    (h1 : form1044 x ≤ 0)
    (h2 : form1425 x ≤ 0)
    (h3 : 0 ≤ form1596 x)
    (h4 : form1685 x ≤ 0)
    : False := by
  unfold form463 form1044 form1425 form1596 form1685 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 184 would falsify these necessary sign disjuncts. -/
theorem conflict184 (x : Fin 35 → ℝ)
    (h0 : 0 < form429 x)
    (h1 : 0 < form246 x)
    (h2 : 0 < form179 x)
    (h3 : 0 < form175 x)
    (h4 : form1382 x ≤ 0)
    : False := by
  unfold form429 form246 form179 form175 form1382 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 185 would falsify these necessary sign disjuncts. -/
theorem conflict185 (x : Fin 35 → ℝ)
    (h0 : 0 < form429 x)
    (h1 : 0 < form246 x)
    (h2 : 0 ≤ form1066 x)
    (h3 : form1551 x ≤ 0)
    (h4 : 0 ≤ form1704 x)
    : False := by
  unfold form429 form246 form1066 form1551 form1704 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 186 would falsify these necessary sign disjuncts. -/
theorem conflict186 (x : Fin 35 → ℝ)
    (h0 : 0 < form429 x)
    (h1 : 0 < form224 x)
    (h2 : 0 < form60 x)
    (h3 : form1028 x ≤ 0)
    (h4 : form1486 x ≤ 0)
    : False := by
  unfold form429 form224 form60 form1028 form1486 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 187 would falsify these necessary sign disjuncts. -/
theorem conflict187 (x : Fin 35 → ℝ)
    (h0 : form404 x < 0)
    (h1 : 0 < form246 x)
    (h2 : 0 ≤ form1066 x)
    (h3 : 0 ≤ form1480 x)
    (h4 : form1732 x ≤ 0)
    : False := by
  unfold form404 form246 form1066 form1480 form1732 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 188 would falsify these necessary sign disjuncts. -/
theorem conflict188 (x : Fin 35 → ℝ)
    (h0 : 0 < form246 x)
    (h1 : 0 < form179 x)
    (h2 : 0 < form175 x)
    (h3 : 0 ≤ form1124 x)
    (h4 : form1378 x ≤ 0)
    : False := by
  unfold form246 form179 form175 form1124 form1378 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 189 would falsify these necessary sign disjuncts. -/
theorem conflict189 (x : Fin 35 → ℝ)
    (h0 : 0 < form129 x)
    (h1 : 0 ≤ form1044 x)
    (h2 : form1108 x ≤ 0)
    (h3 : 0 ≤ form1425 x)
    (h4 : form1596 x ≤ 0)
    : False := by
  unfold form129 form1044 form1108 form1425 form1596 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 190 would falsify these necessary sign disjuncts. -/
theorem conflict190 (x : Fin 35 → ℝ)
    (h0 : 0 < form41 x)
    (h1 : form1068 x ≤ 0)
    (h2 : 0 ≤ form1370 x)
    (h3 : form1486 x ≤ 0)
    (h4 : form1578 x ≤ 0)
    : False := by
  unfold form41 form1068 form1370 form1486 form1578 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 191 would falsify these necessary sign disjuncts. -/
theorem conflict191 (x : Fin 35 → ℝ)
    (h0 : form1734 x < 0)
    (h1 : 0 < form719 x)
    (h2 : form62 x < 0)
    (h3 : 0 < form41 x)
    (h4 : form1191 x ≤ 0)
    (h5 : 0 ≤ form1786 x)
    : False := by
  unfold form1734 form719 form62 form41 form1191 form1786 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 192 would falsify these necessary sign disjuncts. -/
theorem conflict192 (x : Fin 35 → ℝ)
    (h0 : form1734 x < 0)
    (h1 : 0 < form429 x)
    (h2 : form62 x < 0)
    (h3 : 0 < form41 x)
    (h4 : 0 ≤ form1356 x)
    (h5 : form1660 x ≤ 0)
    : False := by
  unfold form1734 form429 form62 form41 form1356 form1660 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 193 would falsify these necessary sign disjuncts. -/
theorem conflict193 (x : Fin 35 → ℝ)
    (h0 : 0 < form1733 x)
    (h1 : 0 < form1440 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form519 x)
    (h5 : form1356 x ≤ 0)
    : False := by
  unfold form1733 form1440 form719 form717 form519 form1356 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 194 would falsify these necessary sign disjuncts. -/
theorem conflict194 (x : Fin 35 → ℝ)
    (h0 : form1733 x < 0)
    (h1 : 0 < form524 x)
    (h2 : 0 < form522 x)
    (h3 : 0 < form463 x)
    (h4 : form404 x < 0)
    (h5 : 0 ≤ form1527 x)
    : False := by
  unfold form1733 form524 form522 form463 form404 form1527 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 195 would falsify these necessary sign disjuncts. -/
theorem conflict195 (x : Fin 35 → ℝ)
    (h0 : 0 < form1732 x)
    (h1 : 0 < form1440 x)
    (h2 : 0 < form719 x)
    (h3 : 0 < form717 x)
    (h4 : 0 < form524 x)
    (h5 : form1356 x ≤ 0)
    : False := by
  unfold form1732 form1440 form719 form717 form524 form1356 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 196 would falsify these necessary sign disjuncts. -/
theorem conflict196 (x : Fin 35 → ℝ)
    (h0 : 0 < form1732 x)
    (h1 : form1378 x < 0)
    (h2 : form1201 x < 0)
    (h3 : 0 < form731 x)
    (h4 : 0 < form522 x)
    (h5 : 0 ≤ form808 x)
    : False := by
  unfold form1732 form1378 form1201 form731 form522 form808 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 2 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 197 would falsify these necessary sign disjuncts. -/
theorem conflict197 (x : Fin 35 → ℝ)
    (h0 : form1725 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form689 x)
    (h3 : 0 < form524 x)
    (h4 : 0 < form246 x)
    (h5 : form62 x < 0)
    : False := by
  unfold form1725 form719 form689 form524 form246 form62 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 198 would falsify these necessary sign disjuncts. -/
theorem conflict198 (x : Fin 35 → ℝ)
    (h0 : form1637 x < 0)
    (h1 : 0 < form719 x)
    (h2 : 0 < form519 x)
    (h3 : 0 < form246 x)
    (h4 : 0 < form179 x)
    (h5 : form115 x < 0)
    : False := by
  unfold form1637 form719 form519 form246 form179 form115 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

/-- Falsifying clause 199 would falsify these necessary sign disjuncts. -/
theorem conflict199 (x : Fin 35 → ℝ)
    (h0 : 0 < form1483 x)
    (h1 : form765 x < 0)
    (h2 : 0 < form757 x)
    (h3 : 0 < form756 x)
    (h4 : form750 x < 0)
    (h5 : form735 x < 0)
    : False := by
  unfold form1483 form765 form757 form756 form750 form735 at *
  have impossible : (0 : ℝ) < 0 := by
    linear_combination 1 * h0 + 1 * h1 + 1 * h2 + 1 * h3 + 1 * h4 + 1 * h5
  exact (lt_irrefl _ impossible)

#print axioms conflict199
end E827Upper.Hard34327199744
