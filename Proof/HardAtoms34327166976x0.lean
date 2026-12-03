module

public import Proof.HardSem34327166976
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace E827Hard.M34327166976
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem atomBridge0 (v : Vars) : (S v 0 0 5 < S v 0 0 4) ↔ sem38 v := by
  change ((v 0 + v 5 + v 5) < (v 0 + v 4 + v 4)) ↔ (0 < (v 4 - v 5))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1 (v : Vars) : (S v 0 1 4 < S v 0 1 3) ↔ sem74 v := by
  change ((v 1 + v 4 + v 10) < (v 1 + v 3 + v 9)) ↔ (0 < (v 3 - v 4 + v 9 - v 10))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge2 (v : Vars) : (S v 0 2 4 < S v 0 2 3) ↔ sem116 v := by
  change ((v 2 + v 4 + v 15) < (v 2 + v 3 + v 14)) ↔ (0 < (v 3 - v 4 + v 14 - v 15))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge3 (v : Vars) : (S v 0 2 5 < S v 0 2 3) ↔ sem118 v := by
  change ((v 2 + v 5 + v 16) < (v 2 + v 3 + v 14)) ↔ (0 < (v 3 - v 5 + v 14 - v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge4 (v : Vars) : (S v 0 2 5 < S v 0 2 4) ↔ sem122 v := by
  change ((v 2 + v 5 + v 16) < (v 2 + v 4 + v 15)) ↔ (0 < (v 4 - v 5 + v 15 - v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge5 (v : Vars) : (S v 0 2 6 < S v 0 2 5) ↔ sem126 v := by
  change ((v 2 + v 6 + v 17) < (v 2 + v 5 + v 16)) ↔ (0 < (v 5 - v 6 + v 16 - v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge6 (v : Vars) : (S v 0 3 4 < S v 0 3 5) ↔ sem157 v := by
  change ((v 3 + v 4 + v 19) < (v 3 + v 5 + v 20)) ↔ ((v 4 - v 5 + v 19 - v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge7 (v : Vars) : (S v 0 3 4 < S v 0 3 6) ↔ sem159 v := by
  change ((v 3 + v 4 + v 19) < (v 3 + v 6 + v 21)) ↔ ((v 4 - v 6 + v 19 - v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge8 (v : Vars) : (S v 0 3 5 < S v 0 3 6) ↔ sem161 v := by
  change ((v 3 + v 5 + v 20) < (v 3 + v 6 + v 21)) ↔ ((v 5 - v 6 + v 20 - v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge9 (v : Vars) : (S v 0 1 4 < S v 0 0 4) ↔ sem164 v := by
  change ((v 1 + v 4 + v 10) < (v 0 + v 4 + v 4)) ↔ (0 < (v 0 - v 1 + v 4 - v 10))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge10 (v : Vars) : (S v 0 4 4 < S v 0 4 5) ↔ sem197 v := by
  change ((v 4 + v 4 + v 22) < (v 4 + v 5 + v 23)) ↔ ((v 4 - v 5 + v 22 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge11 (v : Vars) : (S v 0 5 6 < S v 0 1 5) ↔ sem224 v := by
  change ((v 5 + v 6 + v 26) < (v 1 + v 5 + v 11)) ↔ (0 < (v 1 - v 6 + v 11 - v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge12 (v : Vars) : (S v 0 3 5 < S v 0 4 5) ↔ sem233 v := by
  change ((v 3 + v 5 + v 20) < (v 4 + v 5 + v 23)) ↔ ((v 3 - v 4 + v 20 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge13 (v : Vars) : (S v 0 3 5 < S v 0 5 5) ↔ sem235 v := by
  change ((v 3 + v 5 + v 20) < (v 5 + v 5 + v 25)) ↔ ((v 3 - v 5 + v 20 - v 25) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge14 (v : Vars) : (S v 0 3 6 < S v 0 1 6) ↔ sem258 v := by
  change ((v 3 + v 6 + v 21) < (v 1 + v 6 + v 12)) ↔ (0 < (v 1 - v 3 + v 12 - v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge15 (v : Vars) : (S v 0 5 6 < S v 0 2 6) ↔ sem268 v := by
  change ((v 5 + v 6 + v 26) < (v 2 + v 6 + v 17)) ↔ (0 < (v 2 - v 5 + v 17 - v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge16 (v : Vars) : (S v 0 3 6 < S v 0 4 6) ↔ sem269 v := by
  change ((v 3 + v 6 + v 21) < (v 4 + v 6 + v 24)) ↔ ((v 3 - v 4 + v 21 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge17 (v : Vars) : (S v 1 2 4 < S v 1 2 3) ↔ sem352 v := by
  change ((v 8 + v 10 + v 15) < (v 8 + v 9 + v 14)) ↔ (0 < (v 9 - v 10 + v 14 - v 15))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge18 (v : Vars) : (S v 1 2 6 < S v 1 2 4) ↔ sem360 v := by
  change ((v 8 + v 12 + v 17) < (v 8 + v 10 + v 15)) ↔ (0 < (v 10 - v 12 + v 15 - v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge19 (v : Vars) : (S v 1 2 5 < S v 1 2 6) ↔ sem361 v := by
  change ((v 8 + v 11 + v 16) < (v 8 + v 12 + v 17)) ↔ ((v 11 - v 12 + v 16 - v 17) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge20 (v : Vars) : (S v 1 3 4 < S v 1 3 5) ↔ sem393 v := by
  change ((v 9 + v 10 + v 19) < (v 9 + v 11 + v 20)) ↔ ((v 10 - v 11 + v 19 - v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge21 (v : Vars) : (S v 1 4 5 < S v 1 2 4) ↔ sem426 v := by
  change ((v 10 + v 11 + v 23) < (v 8 + v 10 + v 15)) ↔ (0 < (v 8 - v 11 + v 15 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge22 (v : Vars) : (S v 1 2 5 < S v 1 5 6) ↔ sem461 v := by
  change ((v 8 + v 11 + v 16) < (v 11 + v 12 + v 26)) ↔ ((v 8 - v 12 + v 16 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge23 (v : Vars) : (S v 1 5 6 < S v 0 1 6) ↔ sem484 v := by
  change ((v 11 + v 12 + v 26) < (v 1 + v 6 + v 12)) ↔ (0 < (v 1 + v 6 - v 11 - v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge24 (v : Vars) : (S v 1 4 6 < S v 1 2 6) ↔ sem494 v := by
  change ((v 10 + v 12 + v 24) < (v 8 + v 12 + v 17)) ↔ (0 < (v 8 - v 10 + v 17 - v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge25 (v : Vars) : (S v 1 2 6 < S v 1 5 6) ↔ sem495 v := by
  change ((v 8 + v 12 + v 17) < (v 11 + v 12 + v 26)) ↔ ((v 8 - v 11 + v 17 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge26 (v : Vars) : (S v 2 3 5 < S v 1 3 5) ↔ sem716 v := by
  change ((v 14 + v 16 + v 20) < (v 9 + v 11 + v 20)) ↔ (0 < (v 9 + v 11 - v 14 - v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge27 (v : Vars) : (S v 1 3 6 < S v 0 3 6) ↔ sem742 v := by
  change ((v 9 + v 12 + v 21) < (v 3 + v 6 + v 21)) ↔ (0 < (v 3 + v 6 - v 9 - v 12))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge28 (v : Vars) : (S v 0 4 5 < S v 3 4 5) ↔ sem809 v := by
  change ((v 4 + v 5 + v 23) < (v 19 + v 20 + v 23)) ↔ ((v 4 + v 5 - v 19 - v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge29 (v : Vars) : (S v 2 4 6 < S v 1 4 6) ↔ sem860 v := by
  change ((v 15 + v 17 + v 24) < (v 10 + v 12 + v 24)) ↔ (0 < (v 10 + v 12 - v 15 - v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge30 (v : Vars) : (S v 2 5 6 < S v 0 5 6) ↔ sem932 v := by
  change ((v 16 + v 17 + v 26) < (v 5 + v 6 + v 26)) ↔ (0 < (v 5 + v 6 - v 16 - v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge31 (v : Vars) : (S v 1 5 6 < S v 2 5 6) ↔ sem941 v := by
  change ((v 11 + v 12 + v 26) < (v 16 + v 17 + v 26)) ↔ ((v 11 + v 12 - v 16 - v 17) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge32 (v : Vars) : ((W v 0 2 + W v 1 1) < (W v 0 1 + W v 1 2)) ↔ sem1022 v := by
  change ((v 2 + v 7) < (v 1 + v 8)) ↔ (0 < (v 1 - v 2 - v 7 + v 8))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge33 (v : Vars) : ((W v 0 3 + W v 1 2) < (W v 0 2 + W v 1 3)) ↔ sem1032 v := by
  change ((v 3 + v 8) < (v 2 + v 9)) ↔ (0 < (v 2 - v 3 - v 8 + v 9))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge34 (v : Vars) : ((W v 0 4 + W v 1 3) < (W v 0 3 + W v 1 4)) ↔ sem1040 v := by
  change ((v 4 + v 9) < (v 3 + v 10)) ↔ (0 < (v 3 - v 4 - v 9 + v 10))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge35 (v : Vars) : ((W v 0 5 + W v 1 4) < (W v 0 4 + W v 1 5)) ↔ sem1046 v := by
  change ((v 5 + v 10) < (v 4 + v 11)) ↔ (0 < (v 4 - v 5 - v 10 + v 11))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge36 (v : Vars) : ((W v 1 2 + W v 1 2) < (W v 1 1 + W v 2 2)) ↔ sem1232 v := by
  change ((v 8 + v 8) < (v 7 + v 13)) ↔ (0 < (v 7 - 2 * v 8 + v 13))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge37 (v : Vars) : ((W v 1 3 + W v 2 2) < (W v 1 2 + W v 2 3)) ↔ sem1242 v := by
  change ((v 9 + v 13) < (v 8 + v 14)) ↔ (0 < (v 8 - v 9 - v 13 + v 14))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge38 (v : Vars) : ((W v 1 4 + W v 2 3) < (W v 1 3 + W v 2 4)) ↔ sem1250 v := by
  change ((v 10 + v 14) < (v 9 + v 15)) ↔ (0 < (v 9 - v 10 - v 14 + v 15))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge39 (v : Vars) : ((W v 1 6 + W v 2 5) < (W v 1 5 + W v 2 6)) ↔ sem1260 v := by
  change ((v 12 + v 16) < (v 11 + v 17)) ↔ (0 < (v 11 - v 12 - v 16 + v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge40 (v : Vars) : ((W v 3 4 + W v 3 4) < (W v 3 3 + W v 4 4)) ↔ sem1430 v := by
  change ((v 19 + v 19) < (v 18 + v 22)) ↔ (0 < (v 18 - 2 * v 19 + v 22))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge41 (v : Vars) : ((W v 3 5 + W v 4 4) < (W v 3 4 + W v 4 5)) ↔ sem1436 v := by
  change ((v 20 + v 22) < (v 19 + v 23)) ↔ (0 < (v 19 - v 20 - v 22 + v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge42 (v : Vars) : ((W v 3 6 + W v 4 5) < (W v 3 5 + W v 4 6)) ↔ sem1440 v := by
  change ((v 21 + v 23) < (v 20 + v 24)) ↔ (0 < (v 20 - v 21 - v 23 + v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge43 (v : Vars) : ((W v 4 5 + W v 4 5) < (W v 4 4 + W v 5 5)) ↔ sem1460 v := by
  change ((v 23 + v 23) < (v 22 + v 25)) ↔ (0 < (v 22 - 2 * v 23 + v 25))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge44 (v : Vars) : ((W v 4 6 + W v 5 5) < (W v 4 5 + W v 5 6)) ↔ sem1464 v := by
  change ((v 24 + v 25) < (v 23 + v 26)) ↔ (0 < (v 23 - v 24 - v 25 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge45 (v : Vars) : (L v 1 < L v 2) ↔ sem1473 v := by
  change (v 29 < v 30) ↔ ((v 29 - v 30) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge46 (v : Vars) : (L v 5 < L v 6) ↔ sem1481 v := by
  change (v 33 < v 34) ↔ ((v 33 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge47 (v : Vars) : ((L v 0 + L v 2 + L v 5 + L v 6) < 0) ↔ sem1513 v := by
  change ((v 28 + v 30 + v 33 + v 34) < 0) ↔ ((v 28 + v 30 + v 33 + v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge48 (v : Vars) : (0 < (L v 0 + L v 3 + L v 4 + L v 5)) ↔ sem1516 v := by
  change (0 < (v 28 + v 31 + v 32 + v 33)) ↔ (0 < (v 28 + v 31 + v 32 + v 33))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge49 (v : Vars) : ((L v 1 + L v 2 + L v 4 + L v 6) < 0) ↔ sem1531 v := by
  change ((v 29 + v 30 + v 32 + v 34) < 0) ↔ ((v 29 + v 30 + v 32 + v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge50 (v : Vars) : (0 < (L v 1 + L v 2 + L v 5 + L v 6)) ↔ sem1534 v := by
  change (0 < (v 29 + v 30 + v 33 + v 34)) ↔ (0 < (v 29 + v 30 + v 33 + v 34))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge51 (v : Vars) : (S v 0 4 4 < S v 3 4 4) ↔ sem1649 v := by
  change ((v 4 + v 4 + v 22) < (v 19 + v 19 + v 22)) ↔ ((v 4 - v 19) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge52 (v : Vars) : (0 < (L v 3 + L v 0 + L v 4 + L v 4)) ↔ sem1652 v := by
  change (0 < (v 31 + v 28 + v 32 + v 32)) ↔ (0 < (v 28 + v 31 + 2 * v 32))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge53 (v : Vars) : (S v 1 5 5 < S v 2 5 5) ↔ sem1735 v := by
  change ((v 11 + v 11 + v 25) < (v 16 + v 16 + v 25)) ↔ ((v 11 - v 16) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge54 (v : Vars) : (0 < (L v 2 + L v 1 + L v 5 + L v 5)) ↔ sem1738 v := by
  change (0 < (v 30 + v 29 + v 33 + v 33)) ↔ (0 < (v 29 + v 30 + 2 * v 33))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge55 (v : Vars) : (S v 1 5 5 = S v 2 5 5) ↔ sem5097 v := by
  change ((v 11 + v 11 + v 25) = (v 16 + v 16 + v 25)) ↔ ¬ ((v 11 - v 16) < 0) ∧ ¬ (0 < (v 11 - v 16))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge56 (v : Vars) : ((L v 2 + L v 1 + L v 5 + L v 5) = 0) ↔ sem5098 v := by
  change ((v 30 + v 29 + v 33 + v 33) = 0) ↔ ¬ ((v 29 + v 30 + 2 * v 33) < 0) ∧ ¬ (0 < (v 29 + v 30 + 2 * v 33))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge57 (v : Vars) : (S v 2 4 4 < S v 3 4 4) ↔ sem1869 v := by
  change ((v 15 + v 15 + v 22) < (v 19 + v 19 + v 22)) ↔ ((v 15 - v 19) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge58 (v : Vars) : (0 < (L v 3 + L v 2 + L v 4 + L v 4)) ↔ sem1872 v := by
  change (0 < (v 31 + v 30 + v 32 + v 32)) ↔ (0 < (v 30 + v 31 + 2 * v 32))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge59 (v : Vars) : (S v 1 2 5 < S v 1 5 5) ↔ sem1911 v := by
  change ((v 8 + v 11 + v 16) < (v 11 + v 11 + v 25)) ↔ ((v 8 - v 11 + v 16 - v 25) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge60 (v : Vars) : (0 < (L v 5 + L v 2 + L v 1 + L v 5)) ↔ sem1738 v := by
  change (0 < (v 33 + v 30 + v 29 + v 33)) ↔ (0 < (v 29 + v 30 + 2 * v 33))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge61 (v : Vars) : (S v 1 2 5 = S v 1 5 5) ↔ sem6433 v := by
  change ((v 8 + v 11 + v 16) = (v 11 + v 11 + v 25)) ↔ ¬ ((v 8 - v 11 + v 16 - v 25) < 0) ∧ ¬ (0 < (v 8 - v 11 + v 16 - v 25))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge62 (v : Vars) : ((L v 5 + L v 2 + L v 1 + L v 5) = 0) ↔ sem5098 v := by
  change ((v 33 + v 30 + v 29 + v 33) = 0) ↔ ¬ ((v 29 + v 30 + 2 * v 33) < 0) ∧ ¬ (0 < (v 29 + v 30 + 2 * v 33))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge63 (v : Vars) : (S v 0 3 4 < S v 0 4 4) ↔ sem1953 v := by
  change ((v 3 + v 4 + v 19) < (v 4 + v 4 + v 22)) ↔ ((v 3 - v 4 + v 19 - v 22) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge64 (v : Vars) : (0 < (L v 4 + L v 3 + L v 0 + L v 4)) ↔ sem1652 v := by
  change (0 < (v 32 + v 31 + v 28 + v 32)) ↔ (0 < (v 28 + v 31 + 2 * v 32))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge65 (v : Vars) : (S v 2 3 4 < S v 2 4 4) ↔ sem1963 v := by
  change ((v 14 + v 15 + v 19) < (v 15 + v 15 + v 22)) ↔ ((v 14 - v 15 + v 19 - v 22) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge66 (v : Vars) : (0 < (L v 4 + L v 3 + L v 2 + L v 4)) ↔ sem1872 v := by
  change (0 < (v 32 + v 31 + v 30 + v 32)) ↔ (0 < (v 30 + v 31 + 2 * v 32))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge67 (v : Vars) : (S v 2 2 4 < S v 2 2 5) ↔ sem2027 v := by
  change ((v 13 + v 15 + v 15) < (v 13 + v 16 + v 16)) ↔ ((v 15 - v 16) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge68 (v : Vars) : (0 < (L v 5 + L v 4 + L v 2 + L v 2)) ↔ sem1890 v := by
  change (0 < (v 33 + v 32 + v 30 + v 30)) ↔ (0 < (2 * v 30 + v 32 + v 33))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge69 (v : Vars) : (S v 2 2 4 = S v 2 2 5) ↔ sem7455 v := by
  change ((v 13 + v 15 + v 15) = (v 13 + v 16 + v 16)) ↔ ¬ ((v 15 - v 16) < 0) ∧ ¬ (0 < (v 15 - v 16))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge70 (v : Vars) : ((L v 5 + L v 4 + L v 2 + L v 2) = 0) ↔ sem6265 v := by
  change ((v 33 + v 32 + v 30 + v 30) = 0) ↔ ¬ ((2 * v 30 + v 32 + v 33) < 0) ∧ ¬ (0 < (2 * v 30 + v 32 + v 33))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge71 (v : Vars) : (S v 0 1 4 = S v 0 2 3) ↔ sem7961 v := by
  change ((v 1 + v 4 + v 10) = (v 2 + v 3 + v 14)) ↔ ¬ ((v 1 - v 2 - v 3 + v 4 + v 10 - v 14) < 0) ∧ ¬ (0 < (v 1 - v 2 - v 3 + v 4 + v 10 - v 14))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge72 (v : Vars) : (S v 1 2 3 < S v 1 1 4) ↔ sem2060 v := by
  change ((v 8 + v 9 + v 14) < (v 7 + v 10 + v 10)) ↔ (0 < (v 7 - v 8 - v 9 + 2 * v 10 - v 14))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge73 (v : Vars) : (S v 2 2 3 < S v 1 2 4) ↔ sem2062 v := by
  change ((v 13 + v 14 + v 14) < (v 8 + v 10 + v 15)) ↔ (0 < (v 8 + v 10 - v 13 - 2 * v 14 + v 15))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge74 (v : Vars) : (S v 2 3 3 < S v 1 3 4) ↔ sem2064 v := by
  change ((v 14 + v 14 + v 18) < (v 9 + v 10 + v 19)) ↔ (0 < (v 9 + v 10 - 2 * v 14 - v 18 + v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge75 (v : Vars) : (S v 2 3 4 < S v 1 4 4) ↔ sem2066 v := by
  change ((v 14 + v 15 + v 19) < (v 10 + v 10 + v 22)) ↔ (0 < (2 * v 10 - v 14 - v 15 - v 19 + v 22))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge76 (v : Vars) : (S v 2 3 5 < S v 1 4 5) ↔ sem2068 v := by
  change ((v 14 + v 16 + v 20) < (v 10 + v 11 + v 23)) ↔ (0 < (v 10 + v 11 - v 14 - v 16 - v 20 + v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge77 (v : Vars) : (S v 2 3 6 < S v 1 4 6) ↔ sem2070 v := by
  change ((v 14 + v 17 + v 21) < (v 10 + v 12 + v 24)) ↔ (0 < (v 10 + v 12 - v 14 - v 17 - v 21 + v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge78 (v : Vars) : ((L v 2 + L v 3) < (L v 1 + L v 4)) ↔ sem2072 v := by
  change ((v 30 + v 31) < (v 29 + v 32)) ↔ (0 < (v 29 - v 30 - v 31 + v 32))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge79 (v : Vars) : (S v 0 1 4 = S v 1 2 3) ↔ sem7963 v := by
  change ((v 1 + v 4 + v 10) = (v 8 + v 9 + v 14)) ↔ ¬ ((v 1 + v 4 - v 8 - v 9 + v 10 - v 14) < 0) ∧ ¬ (0 < (v 1 + v 4 - v 8 - v 9 + v 10 - v 14))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge80 (v : Vars) : (S v 0 0 4 < S v 0 2 3) ↔ sem2075 v := by
  change ((v 0 + v 4 + v 4) < (v 2 + v 3 + v 14)) ↔ ((v 0 - v 2 - v 3 + 2 * v 4 - v 14) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge81 (v : Vars) : (S v 2 2 3 < S v 0 2 4) ↔ sem2078 v := by
  change ((v 13 + v 14 + v 14) < (v 2 + v 4 + v 15)) ↔ (0 < (v 2 + v 4 - v 13 - 2 * v 14 + v 15))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge82 (v : Vars) : (S v 2 3 3 < S v 0 3 4) ↔ sem2080 v := by
  change ((v 14 + v 14 + v 18) < (v 3 + v 4 + v 19)) ↔ (0 < (v 3 + v 4 - 2 * v 14 - v 18 + v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge83 (v : Vars) : (S v 2 3 4 < S v 0 4 4) ↔ sem2082 v := by
  change ((v 14 + v 15 + v 19) < (v 4 + v 4 + v 22)) ↔ (0 < (2 * v 4 - v 14 - v 15 - v 19 + v 22))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge84 (v : Vars) : (S v 2 3 5 < S v 0 4 5) ↔ sem2084 v := by
  change ((v 14 + v 16 + v 20) < (v 4 + v 5 + v 23)) ↔ (0 < (v 4 + v 5 - v 14 - v 16 - v 20 + v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge85 (v : Vars) : (S v 2 3 6 < S v 0 4 6) ↔ sem2086 v := by
  change ((v 14 + v 17 + v 21) < (v 4 + v 6 + v 24)) ↔ (0 < (v 4 + v 6 - v 14 - v 17 - v 21 + v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge86 (v : Vars) : ((L v 2 + L v 3) < (L v 0 + L v 4)) ↔ sem2088 v := by
  change ((v 30 + v 31) < (v 28 + v 32)) ↔ (0 < (v 28 - v 30 - v 31 + v 32))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge87 (v : Vars) : (S v 0 2 4 = S v 1 2 3) ↔ sem7965 v := by
  change ((v 2 + v 4 + v 15) = (v 8 + v 9 + v 14)) ↔ ¬ ((v 2 + v 4 - v 8 - v 9 - v 14 + v 15) < 0) ∧ ¬ (0 < (v 2 + v 4 - v 8 - v 9 - v 14 + v 15))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge88 (v : Vars) : (S v 0 0 4 < S v 0 1 3) ↔ sem2091 v := by
  change ((v 0 + v 4 + v 4) < (v 1 + v 3 + v 9)) ↔ ((v 0 - v 1 - v 3 + 2 * v 4 - v 9) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge89 (v : Vars) : (S v 0 1 4 < S v 1 1 3) ↔ sem2093 v := by
  change ((v 1 + v 4 + v 10) < (v 7 + v 9 + v 9)) ↔ ((v 1 + v 4 - v 7 - 2 * v 9 + v 10) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge90 (v : Vars) : (S v 1 3 3 < S v 0 3 4) ↔ sem2096 v := by
  change ((v 9 + v 9 + v 18) < (v 3 + v 4 + v 19)) ↔ (0 < (v 3 + v 4 - 2 * v 9 - v 18 + v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge91 (v : Vars) : (S v 1 3 4 < S v 0 4 4) ↔ sem2098 v := by
  change ((v 9 + v 10 + v 19) < (v 4 + v 4 + v 22)) ↔ (0 < (2 * v 4 - v 9 - v 10 - v 19 + v 22))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge92 (v : Vars) : (S v 1 3 5 < S v 0 4 5) ↔ sem2100 v := by
  change ((v 9 + v 11 + v 20) < (v 4 + v 5 + v 23)) ↔ (0 < (v 4 + v 5 - v 9 - v 11 - v 20 + v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge93 (v : Vars) : (S v 1 3 6 < S v 0 4 6) ↔ sem2102 v := by
  change ((v 9 + v 12 + v 21) < (v 4 + v 6 + v 24)) ↔ (0 < (v 4 + v 6 - v 9 - v 12 - v 21 + v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge94 (v : Vars) : ((L v 1 + L v 3) < (L v 0 + L v 4)) ↔ sem2104 v := by
  change ((v 29 + v 31) < (v 28 + v 32)) ↔ (0 < (v 28 - v 29 - v 31 + v 32))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge95 (v : Vars) : (S v 0 3 4 = S v 1 2 3) ↔ sem7967 v := by
  change ((v 3 + v 4 + v 19) = (v 8 + v 9 + v 14)) ↔ ¬ ((v 3 + v 4 - v 8 - v 9 - v 14 + v 19) < 0) ∧ ¬ (0 < (v 3 + v 4 - v 8 - v 9 - v 14 + v 19))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge96 (v : Vars) : (S v 0 0 4 < S v 0 1 2) ↔ sem2107 v := by
  change ((v 0 + v 4 + v 4) < (v 1 + v 2 + v 8)) ↔ ((v 0 - v 1 - v 2 + 2 * v 4 - v 8) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge97 (v : Vars) : (S v 0 1 4 < S v 1 1 2) ↔ sem2109 v := by
  change ((v 1 + v 4 + v 10) < (v 7 + v 8 + v 8)) ↔ ((v 1 + v 4 - v 7 - 2 * v 8 + v 10) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge98 (v : Vars) : (S v 0 2 4 < S v 1 2 2) ↔ sem2111 v := by
  change ((v 2 + v 4 + v 15) < (v 8 + v 8 + v 13)) ↔ ((v 2 + v 4 - 2 * v 8 - v 13 + v 15) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge99 (v : Vars) : (S v 1 2 4 < S v 0 4 4) ↔ sem2114 v := by
  change ((v 8 + v 10 + v 15) < (v 4 + v 4 + v 22)) ↔ (0 < (2 * v 4 - v 8 - v 10 - v 15 + v 22))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge100 (v : Vars) : (S v 1 2 5 < S v 0 4 5) ↔ sem2116 v := by
  change ((v 8 + v 11 + v 16) < (v 4 + v 5 + v 23)) ↔ (0 < (v 4 + v 5 - v 8 - v 11 - v 16 + v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge101 (v : Vars) : (S v 1 2 6 < S v 0 4 6) ↔ sem2118 v := by
  change ((v 8 + v 12 + v 17) < (v 4 + v 6 + v 24)) ↔ (0 < (v 4 + v 6 - v 8 - v 12 - v 17 + v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge102 (v : Vars) : ((L v 1 + L v 2) < (L v 0 + L v 4)) ↔ sem2120 v := by
  change ((v 29 + v 30) < (v 28 + v 32)) ↔ (0 < (v 28 - v 29 - v 30 + v 32))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge103 (v : Vars) : (S v 0 3 4 = S v 1 2 4) ↔ sem7969 v := by
  change ((v 3 + v 4 + v 19) = (v 8 + v 10 + v 15)) ↔ ¬ ((v 3 + v 4 - v 8 - v 10 - v 15 + v 19) < 0) ∧ ¬ (0 < (v 3 + v 4 - v 8 - v 10 - v 15 + v 19))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge104 (v : Vars) : (S v 0 0 3 < S v 0 1 2) ↔ sem2123 v := by
  change ((v 0 + v 3 + v 3) < (v 1 + v 2 + v 8)) ↔ ((v 0 - v 1 - v 2 + 2 * v 3 - v 8) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge105 (v : Vars) : (S v 0 1 3 < S v 1 1 2) ↔ sem2125 v := by
  change ((v 1 + v 3 + v 9) < (v 7 + v 8 + v 8)) ↔ ((v 1 + v 3 - v 7 - 2 * v 8 + v 9) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge106 (v : Vars) : (S v 0 2 3 < S v 1 2 2) ↔ sem2127 v := by
  change ((v 2 + v 3 + v 14) < (v 8 + v 8 + v 13)) ↔ ((v 2 + v 3 - 2 * v 8 - v 13 + v 14) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge107 (v : Vars) : (S v 0 3 3 < S v 1 2 3) ↔ sem2129 v := by
  change ((v 3 + v 3 + v 18) < (v 8 + v 9 + v 14)) ↔ ((2 * v 3 - v 8 - v 9 - v 14 + v 18) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge108 (v : Vars) : (S v 1 2 5 < S v 0 3 5) ↔ sem2132 v := by
  change ((v 8 + v 11 + v 16) < (v 3 + v 5 + v 20)) ↔ (0 < (v 3 + v 5 - v 8 - v 11 - v 16 + v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge109 (v : Vars) : (S v 1 2 6 < S v 0 3 6) ↔ sem2134 v := by
  change ((v 8 + v 12 + v 17) < (v 3 + v 6 + v 21)) ↔ (0 < (v 3 + v 6 - v 8 - v 12 - v 17 + v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge110 (v : Vars) : ((L v 1 + L v 2) < (L v 0 + L v 3)) ↔ sem2136 v := by
  change ((v 29 + v 30) < (v 28 + v 31)) ↔ (0 < (v 28 - v 29 - v 30 + v 31))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge111 (v : Vars) : (S v 0 1 5 = S v 0 2 3) ↔ sem7972 v := by
  change ((v 1 + v 5 + v 11) = (v 2 + v 3 + v 14)) ↔ ¬ ((v 1 - v 2 - v 3 + v 5 + v 11 - v 14) < 0) ∧ ¬ (0 < (v 1 - v 2 - v 3 + v 5 + v 11 - v 14))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge112 (v : Vars) : (S v 1 2 3 < S v 1 1 5) ↔ sem2140 v := by
  change ((v 8 + v 9 + v 14) < (v 7 + v 11 + v 11)) ↔ (0 < (v 7 - v 8 - v 9 + 2 * v 11 - v 14))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge113 (v : Vars) : (S v 2 2 3 < S v 1 2 5) ↔ sem2142 v := by
  change ((v 13 + v 14 + v 14) < (v 8 + v 11 + v 16)) ↔ (0 < (v 8 + v 11 - v 13 - 2 * v 14 + v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge114 (v : Vars) : (S v 2 3 3 < S v 1 3 5) ↔ sem2144 v := by
  change ((v 14 + v 14 + v 18) < (v 9 + v 11 + v 20)) ↔ (0 < (v 9 + v 11 - 2 * v 14 - v 18 + v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge115 (v : Vars) : (S v 2 3 4 < S v 1 4 5) ↔ sem2146 v := by
  change ((v 14 + v 15 + v 19) < (v 10 + v 11 + v 23)) ↔ (0 < (v 10 + v 11 - v 14 - v 15 - v 19 + v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge116 (v : Vars) : (S v 2 3 5 < S v 1 5 5) ↔ sem2148 v := by
  change ((v 14 + v 16 + v 20) < (v 11 + v 11 + v 25)) ↔ (0 < (2 * v 11 - v 14 - v 16 - v 20 + v 25))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge117 (v : Vars) : (S v 2 3 6 < S v 1 5 6) ↔ sem2150 v := by
  change ((v 14 + v 17 + v 21) < (v 11 + v 12 + v 26)) ↔ (0 < (v 11 + v 12 - v 14 - v 17 - v 21 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge118 (v : Vars) : ((L v 2 + L v 3) < (L v 1 + L v 5)) ↔ sem2152 v := by
  change ((v 30 + v 31) < (v 29 + v 33)) ↔ (0 < (v 29 - v 30 - v 31 + v 33))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge119 (v : Vars) : (S v 0 1 5 = S v 1 2 3) ↔ sem7974 v := by
  change ((v 1 + v 5 + v 11) = (v 8 + v 9 + v 14)) ↔ ¬ ((v 1 + v 5 - v 8 - v 9 + v 11 - v 14) < 0) ∧ ¬ (0 < (v 1 + v 5 - v 8 - v 9 + v 11 - v 14))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
end E827Hard.M34327166976
