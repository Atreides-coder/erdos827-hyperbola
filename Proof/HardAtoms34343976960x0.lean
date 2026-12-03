module

public import Proof.HardSem34343976960
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace E827Hard.M34343976960
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem atomBridge0 (v : Vars) : (S v 0 1 6 < S v 0 1 5) ↔ sem84 v := by
  change ((v 1 + v 6 + v 12) < (v 1 + v 5 + v 11)) ↔ (0 < (v 5 - v 6 + v 11 - v 12))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1 (v : Vars) : (S v 0 2 6 < S v 0 2 4) ↔ sem124 v := by
  change ((v 2 + v 6 + v 17) < (v 2 + v 4 + v 15)) ↔ (0 < (v 4 - v 6 + v 15 - v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge2 (v : Vars) : (S v 0 2 5 < S v 0 2 6) ↔ sem125 v := by
  change ((v 2 + v 5 + v 16) < (v 2 + v 6 + v 17)) ↔ ((v 5 - v 6 + v 16 - v 17) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge3 (v : Vars) : (S v 0 3 4 < S v 0 3 5) ↔ sem157 v := by
  change ((v 3 + v 4 + v 19) < (v 3 + v 5 + v 20)) ↔ ((v 4 - v 5 + v 19 - v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge4 (v : Vars) : (S v 0 4 4 < S v 0 4 5) ↔ sem197 v := by
  change ((v 4 + v 4 + v 22) < (v 4 + v 5 + v 23)) ↔ ((v 4 - v 5 + v 22 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge5 (v : Vars) : (S v 0 2 5 < S v 0 5 6) ↔ sem229 v := by
  change ((v 2 + v 5 + v 16) < (v 5 + v 6 + v 26)) ↔ ((v 2 - v 6 + v 16 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge6 (v : Vars) : (S v 0 3 5 < S v 0 4 5) ↔ sem231 v := by
  change ((v 3 + v 5 + v 20) < (v 4 + v 5 + v 23)) ↔ ((v 3 - v 4 + v 20 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge7 (v : Vars) : (S v 0 5 6 < S v 0 1 6) ↔ sem260 v := by
  change ((v 5 + v 6 + v 26) < (v 1 + v 6 + v 12)) ↔ (0 < (v 1 - v 5 + v 12 - v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge8 (v : Vars) : (S v 0 4 6 < S v 0 2 6) ↔ sem264 v := by
  change ((v 4 + v 6 + v 24) < (v 2 + v 6 + v 17)) ↔ (0 < (v 2 - v 4 + v 17 - v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge9 (v : Vars) : (S v 0 2 6 < S v 0 5 6) ↔ sem265 v := by
  change ((v 2 + v 6 + v 17) < (v 5 + v 6 + v 26)) ↔ ((v 2 - v 5 + v 17 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge10 (v : Vars) : (S v 1 2 6 < S v 1 2 3) ↔ sem354 v := by
  change ((v 8 + v 12 + v 17) < (v 8 + v 9 + v 14)) ↔ (0 < (v 9 - v 12 + v 14 - v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge11 (v : Vars) : (S v 1 2 5 < S v 1 2 4) ↔ sem356 v := by
  change ((v 8 + v 11 + v 16) < (v 8 + v 10 + v 15)) ↔ (0 < (v 10 - v 11 + v 15 - v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge12 (v : Vars) : (S v 1 2 4 < S v 1 2 6) ↔ sem357 v := by
  change ((v 8 + v 10 + v 15) < (v 8 + v 12 + v 17)) ↔ ((v 10 - v 12 + v 15 - v 17) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge13 (v : Vars) : (S v 1 4 5 < S v 1 2 5) ↔ sem456 v := by
  change ((v 10 + v 11 + v 23) < (v 8 + v 11 + v 16)) ↔ (0 < (v 8 - v 10 + v 16 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge14 (v : Vars) : (S v 1 2 6 < S v 1 4 6) ↔ sem487 v := by
  change ((v 8 + v 12 + v 17) < (v 10 + v 12 + v 24)) ↔ ((v 8 - v 10 + v 17 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge15 (v : Vars) : (S v 2 3 6 < S v 1 3 6) ↔ sem752 v := by
  change ((v 14 + v 17 + v 21) < (v 9 + v 12 + v 21)) ↔ (0 < (v 9 + v 12 - v 14 - v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge16 (v : Vars) : (S v 0 4 5 < S v 3 4 5) ↔ sem809 v := by
  change ((v 4 + v 5 + v 23) < (v 19 + v 20 + v 23)) ↔ ((v 4 + v 5 - v 19 - v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge17 (v : Vars) : (S v 2 4 5 < S v 1 4 5) ↔ sem818 v := by
  change ((v 15 + v 16 + v 23) < (v 10 + v 11 + v 23)) ↔ (0 < (v 10 + v 11 - v 15 - v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge18 (v : Vars) : (S v 2 4 6 < S v 0 4 6) ↔ sem850 v := by
  change ((v 15 + v 17 + v 24) < (v 4 + v 6 + v 24)) ↔ (0 < (v 4 + v 6 - v 15 - v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge19 (v : Vars) : (S v 1 4 6 < S v 2 4 6) ↔ sem859 v := by
  change ((v 10 + v 12 + v 24) < (v 15 + v 17 + v 24)) ↔ ((v 10 + v 12 - v 15 - v 17) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge20 (v : Vars) : (S v 1 5 6 < S v 0 5 6) ↔ sem928 v := by
  change ((v 11 + v 12 + v 26) < (v 5 + v 6 + v 26)) ↔ (0 < (v 5 + v 6 - v 11 - v 12))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge21 (v : Vars) : (S v 0 5 6 < S v 2 5 6) ↔ sem929 v := by
  change ((v 5 + v 6 + v 26) < (v 16 + v 17 + v 26)) ↔ ((v 5 + v 6 - v 16 - v 17) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge22 (v : Vars) : ((W v 0 1 + W v 0 1) < (W v 0 0 + W v 1 1)) ↔ sem1010 v := by
  change ((v 1 + v 1) < (v 0 + v 7)) ↔ (0 < (v 0 - 2 * v 1 + v 7))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge23 (v : Vars) : ((W v 0 2 + W v 1 1) < (W v 0 1 + W v 1 2)) ↔ sem1022 v := by
  change ((v 2 + v 7) < (v 1 + v 8)) ↔ (0 < (v 1 - v 2 - v 7 + v 8))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge24 (v : Vars) : ((W v 0 4 + W v 1 3) < (W v 0 3 + W v 1 4)) ↔ sem1040 v := by
  change ((v 4 + v 9) < (v 3 + v 10)) ↔ (0 < (v 3 - v 4 - v 9 + v 10))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge25 (v : Vars) : ((W v 0 5 + W v 1 4) < (W v 0 4 + W v 1 5)) ↔ sem1046 v := by
  change ((v 5 + v 10) < (v 4 + v 11)) ↔ (0 < (v 4 - v 5 - v 10 + v 11))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge26 (v : Vars) : ((W v 1 2 + W v 1 2) < (W v 1 1 + W v 2 2)) ↔ sem1232 v := by
  change ((v 8 + v 8) < (v 7 + v 13)) ↔ (0 < (v 7 - 2 * v 8 + v 13))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge27 (v : Vars) : ((W v 1 3 + W v 2 2) < (W v 1 2 + W v 2 3)) ↔ sem1242 v := by
  change ((v 9 + v 13) < (v 8 + v 14)) ↔ (0 < (v 8 - v 9 - v 13 + v 14))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge28 (v : Vars) : ((W v 3 5 + W v 4 4) < (W v 3 4 + W v 4 5)) ↔ sem1436 v := by
  change ((v 20 + v 22) < (v 19 + v 23)) ↔ (0 < (v 19 - v 20 - v 22 + v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge29 (v : Vars) : ((W v 4 5 + W v 4 5) < (W v 4 4 + W v 5 5)) ↔ sem1460 v := by
  change ((v 23 + v 23) < (v 22 + v 25)) ↔ (0 < (v 22 - 2 * v 23 + v 25))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge30 (v : Vars) : ((W v 4 6 + W v 5 5) < (W v 4 5 + W v 5 6)) ↔ sem1464 v := by
  change ((v 24 + v 25) < (v 23 + v 26)) ↔ (0 < (v 23 - v 24 - v 25 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge31 (v : Vars) : ((W v 5 6 + W v 5 6) < (W v 5 5 + W v 6 6)) ↔ sem1470 v := by
  change ((v 26 + v 26) < (v 25 + v 27)) ↔ (0 < (v 25 - 2 * v 26 + v 27))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge32 (v : Vars) : ((L v 0 + L v 1 + L v 5 + L v 6) < 0) ↔ sem1501 v := by
  change ((v 28 + v 29 + v 33 + v 34) < 0) ↔ ((v 28 + v 29 + v 33 + v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge33 (v : Vars) : ((L v 0 + L v 2 + L v 4 + L v 6) < 0) ↔ sem1511 v := by
  change ((v 28 + v 30 + v 32 + v 34) < 0) ↔ ((v 28 + v 30 + v 32 + v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge34 (v : Vars) : (0 < (L v 0 + L v 2 + L v 5 + L v 6)) ↔ sem1514 v := by
  change (0 < (v 28 + v 30 + v 33 + v 34)) ↔ (0 < (v 28 + v 30 + v 33 + v 34))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge35 (v : Vars) : (0 < (L v 0 + L v 3 + L v 4 + L v 5)) ↔ sem1516 v := by
  change (0 < (v 28 + v 31 + v 32 + v 33)) ↔ (0 < (v 28 + v 31 + v 32 + v 33))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge36 (v : Vars) : ((L v 1 + L v 2 + L v 3 + L v 6) < 0) ↔ sem1527 v := by
  change ((v 29 + v 30 + v 31 + v 34) < 0) ↔ ((v 29 + v 30 + v 31 + v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge37 (v : Vars) : (0 < (L v 1 + L v 2 + L v 4 + L v 6)) ↔ sem1532 v := by
  change (0 < (v 29 + v 30 + v 32 + v 34)) ↔ (0 < (v 29 + v 30 + v 32 + v 34))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge38 (v : Vars) : (S v 0 6 6 < S v 1 6 6) ↔ sem1587 v := by
  change ((v 6 + v 6 + v 27) < (v 12 + v 12 + v 27)) ↔ ((v 6 - v 12) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge39 (v : Vars) : (0 < (L v 1 + L v 0 + L v 6 + L v 6)) ↔ sem1590 v := by
  change (0 < (v 29 + v 28 + v 34 + v 34)) ↔ (0 < (v 28 + v 29 + 2 * v 34))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge40 (v : Vars) : (S v 0 1 6 < S v 1 6 6) ↔ sem1703 v := by
  change ((v 1 + v 6 + v 12) < (v 12 + v 12 + v 27)) ↔ ((v 1 + v 6 - v 12 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge41 (v : Vars) : (0 < (L v 6 + L v 0 + L v 1 + L v 6)) ↔ sem1590 v := by
  change (0 < (v 34 + v 28 + v 29 + v 34)) ↔ (0 < (v 28 + v 29 + 2 * v 34))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge42 (v : Vars) : (S v 2 2 4 < S v 2 3 4) ↔ sem1845 v := by
  change ((v 13 + v 15 + v 15) < (v 14 + v 15 + v 19)) ↔ ((v 13 - v 14 + v 15 - v 19) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge43 (v : Vars) : (0 < (L v 3 + L v 2 + L v 2 + L v 4)) ↔ sem1848 v := by
  change (0 < (v 31 + v 30 + v 30 + v 32)) ↔ (0 < (2 * v 30 + v 31 + v 32))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge44 (v : Vars) : (S v 2 2 4 = S v 2 3 4) ↔ sem6078 v := by
  change ((v 13 + v 15 + v 15) = (v 14 + v 15 + v 19)) ↔ ¬ ((v 13 - v 14 + v 15 - v 19) < 0) ∧ ¬ (0 < (v 13 - v 14 + v 15 - v 19))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge45 (v : Vars) : ((L v 3 + L v 2 + L v 2 + L v 4) = 0) ↔ sem6079 v := by
  change ((v 31 + v 30 + v 30 + v 32) = 0) ↔ ¬ ((2 * v 30 + v 31 + v 32) < 0) ∧ ¬ (0 < (2 * v 30 + v 31 + v 32))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge46 (v : Vars) : (S v 2 2 3 < S v 2 2 4) ↔ sem1959 v := by
  change ((v 13 + v 14 + v 14) < (v 13 + v 15 + v 15)) ↔ ((v 14 - v 15) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge47 (v : Vars) : (0 < (L v 4 + L v 3 + L v 2 + L v 2)) ↔ sem1848 v := by
  change (0 < (v 32 + v 31 + v 30 + v 30)) ↔ (0 < (2 * v 30 + v 31 + v 32))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge48 (v : Vars) : (S v 2 2 3 = S v 2 2 4) ↔ sem6880 v := by
  change ((v 13 + v 14 + v 14) = (v 13 + v 15 + v 15)) ↔ ¬ ((v 14 - v 15) < 0) ∧ ¬ (0 < (v 14 - v 15))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge49 (v : Vars) : ((L v 4 + L v 3 + L v 2 + L v 2) = 0) ↔ sem6079 v := by
  change ((v 32 + v 31 + v 30 + v 30) = 0) ↔ ¬ ((2 * v 30 + v 31 + v 32) < 0) ∧ ¬ (0 < (2 * v 30 + v 31 + v 32))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge50 (v : Vars) : (S v 0 1 5 = S v 0 2 4) ↔ sem8026 v := by
  change ((v 1 + v 5 + v 11) = (v 2 + v 4 + v 15)) ↔ ¬ ((v 1 - v 2 - v 4 + v 5 + v 11 - v 15) < 0) ∧ ¬ (0 < (v 1 - v 2 - v 4 + v 5 + v 11 - v 15))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge51 (v : Vars) : (S v 1 2 4 < S v 1 1 5) ↔ sem2268 v := by
  change ((v 8 + v 10 + v 15) < (v 7 + v 11 + v 11)) ↔ (0 < (v 7 - v 8 - v 10 + 2 * v 11 - v 15))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge52 (v : Vars) : (S v 2 2 4 < S v 1 2 5) ↔ sem2270 v := by
  change ((v 13 + v 15 + v 15) < (v 8 + v 11 + v 16)) ↔ (0 < (v 8 + v 11 - v 13 - 2 * v 15 + v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge53 (v : Vars) : (S v 2 3 4 < S v 1 3 5) ↔ sem2272 v := by
  change ((v 14 + v 15 + v 19) < (v 9 + v 11 + v 20)) ↔ (0 < (v 9 + v 11 - v 14 - v 15 - v 19 + v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge54 (v : Vars) : (S v 2 4 4 < S v 1 4 5) ↔ sem2274 v := by
  change ((v 15 + v 15 + v 22) < (v 10 + v 11 + v 23)) ↔ (0 < (v 10 + v 11 - 2 * v 15 - v 22 + v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge55 (v : Vars) : (S v 2 4 5 < S v 1 5 5) ↔ sem2276 v := by
  change ((v 15 + v 16 + v 23) < (v 11 + v 11 + v 25)) ↔ (0 < (2 * v 11 - v 15 - v 16 - v 23 + v 25))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge56 (v : Vars) : (S v 2 4 6 < S v 1 5 6) ↔ sem2278 v := by
  change ((v 15 + v 17 + v 24) < (v 11 + v 12 + v 26)) ↔ (0 < (v 11 + v 12 - v 15 - v 17 - v 24 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge57 (v : Vars) : ((L v 2 + L v 4) < (L v 1 + L v 5)) ↔ sem2280 v := by
  change ((v 30 + v 32) < (v 29 + v 33)) ↔ (0 < (v 29 - v 30 - v 32 + v 33))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge58 (v : Vars) : (S v 0 1 5 = S v 1 2 4) ↔ sem8028 v := by
  change ((v 1 + v 5 + v 11) = (v 8 + v 10 + v 15)) ↔ ¬ ((v 1 + v 5 - v 8 - v 10 + v 11 - v 15) < 0) ∧ ¬ (0 < (v 1 + v 5 - v 8 - v 10 + v 11 - v 15))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge59 (v : Vars) : (S v 0 0 5 < S v 0 2 4) ↔ sem2283 v := by
  change ((v 0 + v 5 + v 5) < (v 2 + v 4 + v 15)) ↔ ((v 0 - v 2 - v 4 + 2 * v 5 - v 15) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge60 (v : Vars) : (S v 2 2 4 < S v 0 2 5) ↔ sem2286 v := by
  change ((v 13 + v 15 + v 15) < (v 2 + v 5 + v 16)) ↔ (0 < (v 2 + v 5 - v 13 - 2 * v 15 + v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge61 (v : Vars) : (S v 2 3 4 < S v 0 3 5) ↔ sem2288 v := by
  change ((v 14 + v 15 + v 19) < (v 3 + v 5 + v 20)) ↔ (0 < (v 3 + v 5 - v 14 - v 15 - v 19 + v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge62 (v : Vars) : (S v 2 4 4 < S v 0 4 5) ↔ sem2290 v := by
  change ((v 15 + v 15 + v 22) < (v 4 + v 5 + v 23)) ↔ (0 < (v 4 + v 5 - 2 * v 15 - v 22 + v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge63 (v : Vars) : (S v 2 4 5 < S v 0 5 5) ↔ sem2292 v := by
  change ((v 15 + v 16 + v 23) < (v 5 + v 5 + v 25)) ↔ (0 < (2 * v 5 - v 15 - v 16 - v 23 + v 25))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge64 (v : Vars) : (S v 2 4 6 < S v 0 5 6) ↔ sem2294 v := by
  change ((v 15 + v 17 + v 24) < (v 5 + v 6 + v 26)) ↔ (0 < (v 5 + v 6 - v 15 - v 17 - v 24 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge65 (v : Vars) : ((L v 2 + L v 4) < (L v 0 + L v 5)) ↔ sem2296 v := by
  change ((v 30 + v 32) < (v 28 + v 33)) ↔ (0 < (v 28 - v 30 - v 32 + v 33))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge66 (v : Vars) : (S v 0 2 5 = S v 1 2 4) ↔ sem8030 v := by
  change ((v 2 + v 5 + v 16) = (v 8 + v 10 + v 15)) ↔ ¬ ((v 2 + v 5 - v 8 - v 10 - v 15 + v 16) < 0) ∧ ¬ (0 < (v 2 + v 5 - v 8 - v 10 - v 15 + v 16))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge67 (v : Vars) : (S v 0 0 5 < S v 0 1 4) ↔ sem2299 v := by
  change ((v 0 + v 5 + v 5) < (v 1 + v 4 + v 10)) ↔ ((v 0 - v 1 - v 4 + 2 * v 5 - v 10) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge68 (v : Vars) : (S v 0 1 5 < S v 1 1 4) ↔ sem2301 v := by
  change ((v 1 + v 5 + v 11) < (v 7 + v 10 + v 10)) ↔ ((v 1 + v 5 - v 7 - 2 * v 10 + v 11) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge69 (v : Vars) : (S v 1 3 4 < S v 0 3 5) ↔ sem2304 v := by
  change ((v 9 + v 10 + v 19) < (v 3 + v 5 + v 20)) ↔ (0 < (v 3 + v 5 - v 9 - v 10 - v 19 + v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge70 (v : Vars) : (S v 1 4 4 < S v 0 4 5) ↔ sem2306 v := by
  change ((v 10 + v 10 + v 22) < (v 4 + v 5 + v 23)) ↔ (0 < (v 4 + v 5 - 2 * v 10 - v 22 + v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge71 (v : Vars) : (S v 1 4 5 < S v 0 5 5) ↔ sem2308 v := by
  change ((v 10 + v 11 + v 23) < (v 5 + v 5 + v 25)) ↔ (0 < (2 * v 5 - v 10 - v 11 - v 23 + v 25))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge72 (v : Vars) : (S v 1 4 6 < S v 0 5 6) ↔ sem2310 v := by
  change ((v 10 + v 12 + v 24) < (v 5 + v 6 + v 26)) ↔ (0 < (v 5 + v 6 - v 10 - v 12 - v 24 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge73 (v : Vars) : ((L v 1 + L v 4) < (L v 0 + L v 5)) ↔ sem2312 v := by
  change ((v 29 + v 32) < (v 28 + v 33)) ↔ (0 < (v 28 - v 29 - v 32 + v 33))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge74 (v : Vars) : (S v 0 4 5 = S v 1 2 4) ↔ sem8032 v := by
  change ((v 4 + v 5 + v 23) = (v 8 + v 10 + v 15)) ↔ ¬ ((v 4 + v 5 - v 8 - v 10 - v 15 + v 23) < 0) ∧ ¬ (0 < (v 4 + v 5 - v 8 - v 10 - v 15 + v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge75 (v : Vars) : (S v 0 0 5 < S v 0 1 2) ↔ sem2187 v := by
  change ((v 0 + v 5 + v 5) < (v 1 + v 2 + v 8)) ↔ ((v 0 - v 1 - v 2 + 2 * v 5 - v 8) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge76 (v : Vars) : (S v 0 1 5 < S v 1 1 2) ↔ sem2189 v := by
  change ((v 1 + v 5 + v 11) < (v 7 + v 8 + v 8)) ↔ ((v 1 + v 5 - v 7 - 2 * v 8 + v 11) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge77 (v : Vars) : (S v 0 2 5 < S v 1 2 2) ↔ sem2191 v := by
  change ((v 2 + v 5 + v 16) < (v 8 + v 8 + v 13)) ↔ ((v 2 + v 5 - 2 * v 8 - v 13 + v 16) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge78 (v : Vars) : (S v 0 3 5 < S v 1 2 3) ↔ sem2185 v := by
  change ((v 3 + v 5 + v 20) < (v 8 + v 9 + v 14)) ↔ ((v 3 + v 5 - v 8 - v 9 - v 14 + v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge79 (v : Vars) : (S v 1 2 5 < S v 0 5 5) ↔ sem2196 v := by
  change ((v 8 + v 11 + v 16) < (v 5 + v 5 + v 25)) ↔ (0 < (2 * v 5 - v 8 - v 11 - v 16 + v 25))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge80 (v : Vars) : (S v 1 2 6 < S v 0 5 6) ↔ sem2198 v := by
  change ((v 8 + v 12 + v 17) < (v 5 + v 6 + v 26)) ↔ (0 < (v 5 + v 6 - v 8 - v 12 - v 17 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge81 (v : Vars) : ((L v 1 + L v 2) < (L v 0 + L v 5)) ↔ sem2200 v := by
  change ((v 29 + v 30) < (v 28 + v 33)) ↔ (0 < (v 28 - v 29 - v 30 + v 33))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge82 (v : Vars) : (S v 0 4 5 = S v 1 2 5) ↔ sem8034 v := by
  change ((v 4 + v 5 + v 23) = (v 8 + v 11 + v 16)) ↔ ¬ ((v 4 + v 5 - v 8 - v 11 - v 16 + v 23) < 0) ∧ ¬ (0 < (v 4 + v 5 - v 8 - v 11 - v 16 + v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge83 (v : Vars) : (S v 0 0 4 < S v 0 1 2) ↔ sem2107 v := by
  change ((v 0 + v 4 + v 4) < (v 1 + v 2 + v 8)) ↔ ((v 0 - v 1 - v 2 + 2 * v 4 - v 8) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge84 (v : Vars) : (S v 0 1 4 < S v 1 1 2) ↔ sem2109 v := by
  change ((v 1 + v 4 + v 10) < (v 7 + v 8 + v 8)) ↔ ((v 1 + v 4 - v 7 - 2 * v 8 + v 10) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge85 (v : Vars) : (S v 0 2 4 < S v 1 2 2) ↔ sem2111 v := by
  change ((v 2 + v 4 + v 15) < (v 8 + v 8 + v 13)) ↔ ((v 2 + v 4 - 2 * v 8 - v 13 + v 15) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge86 (v : Vars) : (S v 0 3 4 < S v 1 2 3) ↔ sem2105 v := by
  change ((v 3 + v 4 + v 19) < (v 8 + v 9 + v 14)) ↔ ((v 3 + v 4 - v 8 - v 9 - v 14 + v 19) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge87 (v : Vars) : (S v 0 4 4 < S v 1 2 4) ↔ sem2113 v := by
  change ((v 4 + v 4 + v 22) < (v 8 + v 10 + v 15)) ↔ ((2 * v 4 - v 8 - v 10 - v 15 + v 22) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge88 (v : Vars) : (S v 1 2 6 < S v 0 4 6) ↔ sem2118 v := by
  change ((v 8 + v 12 + v 17) < (v 4 + v 6 + v 24)) ↔ (0 < (v 4 + v 6 - v 8 - v 12 - v 17 + v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge89 (v : Vars) : ((L v 1 + L v 2) < (L v 0 + L v 4)) ↔ sem2120 v := by
  change ((v 29 + v 30) < (v 28 + v 32)) ↔ (0 < (v 28 - v 29 - v 30 + v 32))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge90 (v : Vars) : (S v 0 1 2 = S v 0 4 6) ↔ sem8037 v := by
  change ((v 1 + v 2 + v 8) = (v 4 + v 6 + v 24)) ↔ ¬ ((v 1 + v 2 - v 4 - v 6 + v 8 - v 24) < 0) ∧ ¬ (0 < (v 1 + v 2 - v 4 - v 6 + v 8 - v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge91 (v : Vars) : (S v 1 1 2 < S v 1 4 6) ↔ sem2315 v := by
  change ((v 7 + v 8 + v 8) < (v 10 + v 12 + v 24)) ↔ ((v 7 + 2 * v 8 - v 10 - v 12 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge92 (v : Vars) : (S v 1 2 2 < S v 2 4 6) ↔ sem2317 v := by
  change ((v 8 + v 8 + v 13) < (v 15 + v 17 + v 24)) ↔ ((2 * v 8 + v 13 - v 15 - v 17 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge93 (v : Vars) : (S v 1 2 3 < S v 3 4 6) ↔ sem2319 v := by
  change ((v 8 + v 9 + v 14) < (v 19 + v 21 + v 24)) ↔ ((v 8 + v 9 + v 14 - v 19 - v 21 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge94 (v : Vars) : (S v 1 2 4 < S v 4 4 6) ↔ sem2321 v := by
  change ((v 8 + v 10 + v 15) < (v 22 + v 24 + v 24)) ↔ ((v 8 + v 10 + v 15 - v 22 - 2 * v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge95 (v : Vars) : (S v 1 2 5 < S v 4 5 6) ↔ sem2323 v := by
  change ((v 8 + v 11 + v 16) < (v 23 + v 24 + v 26)) ↔ ((v 8 + v 11 + v 16 - v 23 - v 24 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge96 (v : Vars) : (S v 1 2 6 < S v 4 6 6) ↔ sem2325 v := by
  change ((v 8 + v 12 + v 17) < (v 24 + v 24 + v 27)) ↔ ((v 8 + v 12 + v 17 - 2 * v 24 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge97 (v : Vars) : ((L v 1 + L v 2) < (L v 4 + L v 6)) ↔ sem2327 v := by
  change ((v 29 + v 30) < (v 32 + v 34)) ↔ ((v 29 + v 30 - v 32 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge98 (v : Vars) : (S v 0 1 4 = S v 0 2 6) ↔ sem8039 v := by
  change ((v 1 + v 4 + v 10) = (v 2 + v 6 + v 17)) ↔ ¬ ((v 1 - v 2 + v 4 - v 6 + v 10 - v 17) < 0) ∧ ¬ (0 < (v 1 - v 2 + v 4 - v 6 + v 10 - v 17))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge99 (v : Vars) : (S v 1 1 4 < S v 1 2 6) ↔ sem2331 v := by
  change ((v 7 + v 10 + v 10) < (v 8 + v 12 + v 17)) ↔ ((v 7 - v 8 + 2 * v 10 - v 12 - v 17) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge100 (v : Vars) : (S v 1 2 4 < S v 2 2 6) ↔ sem2333 v := by
  change ((v 8 + v 10 + v 15) < (v 13 + v 17 + v 17)) ↔ ((v 8 + v 10 - v 13 + v 15 - 2 * v 17) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge101 (v : Vars) : (S v 1 3 4 < S v 2 3 6) ↔ sem2335 v := by
  change ((v 9 + v 10 + v 19) < (v 14 + v 17 + v 21)) ↔ ((v 9 + v 10 - v 14 - v 17 + v 19 - v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge102 (v : Vars) : (S v 1 4 4 < S v 2 4 6) ↔ sem2337 v := by
  change ((v 10 + v 10 + v 22) < (v 15 + v 17 + v 24)) ↔ ((2 * v 10 - v 15 - v 17 + v 22 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge103 (v : Vars) : (S v 1 4 5 < S v 2 5 6) ↔ sem2339 v := by
  change ((v 10 + v 11 + v 23) < (v 16 + v 17 + v 26)) ↔ ((v 10 + v 11 - v 16 - v 17 + v 23 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge104 (v : Vars) : (S v 1 4 6 < S v 2 6 6) ↔ sem2341 v := by
  change ((v 10 + v 12 + v 24) < (v 17 + v 17 + v 27)) ↔ ((v 10 + v 12 - 2 * v 17 + v 24 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge105 (v : Vars) : ((L v 1 + L v 4) < (L v 2 + L v 6)) ↔ sem2343 v := by
  change ((v 29 + v 32) < (v 30 + v 34)) ↔ ((v 29 - v 30 + v 32 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge106 (v : Vars) : (S v 0 1 6 = S v 0 2 4) ↔ sem8041 v := by
  change ((v 1 + v 6 + v 12) = (v 2 + v 4 + v 15)) ↔ ¬ ((v 1 - v 2 - v 4 + v 6 + v 12 - v 15) < 0) ∧ ¬ (0 < (v 1 - v 2 - v 4 + v 6 + v 12 - v 15))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge107 (v : Vars) : (S v 1 1 6 < S v 1 2 4) ↔ sem2347 v := by
  change ((v 7 + v 12 + v 12) < (v 8 + v 10 + v 15)) ↔ ((v 7 - v 8 - v 10 + 2 * v 12 - v 15) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge108 (v : Vars) : (S v 1 2 6 < S v 2 2 4) ↔ sem2349 v := by
  change ((v 8 + v 12 + v 17) < (v 13 + v 15 + v 15)) ↔ ((v 8 + v 12 - v 13 - 2 * v 15 + v 17) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge109 (v : Vars) : (S v 1 3 6 < S v 2 3 4) ↔ sem2351 v := by
  change ((v 9 + v 12 + v 21) < (v 14 + v 15 + v 19)) ↔ ((v 9 + v 12 - v 14 - v 15 - v 19 + v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge110 (v : Vars) : (S v 1 4 6 < S v 2 4 4) ↔ sem2353 v := by
  change ((v 10 + v 12 + v 24) < (v 15 + v 15 + v 22)) ↔ ((v 10 + v 12 - 2 * v 15 - v 22 + v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge111 (v : Vars) : (S v 1 5 6 < S v 2 4 5) ↔ sem2355 v := by
  change ((v 11 + v 12 + v 26) < (v 15 + v 16 + v 23)) ↔ ((v 11 + v 12 - v 15 - v 16 - v 23 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge112 (v : Vars) : (S v 1 6 6 < S v 2 4 6) ↔ sem2357 v := by
  change ((v 12 + v 12 + v 27) < (v 15 + v 17 + v 24)) ↔ ((2 * v 12 - v 15 - v 17 - v 24 + v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge113 (v : Vars) : ((L v 1 + L v 6) < (L v 2 + L v 4)) ↔ sem2359 v := by
  change ((v 29 + v 34) < (v 30 + v 32)) ↔ ((v 29 - v 30 - v 32 + v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge114 (v : Vars) : (S v 1 2 4 < S v 1 1 6) ↔ sem2348 v := by
  change ((v 8 + v 10 + v 15) < (v 7 + v 12 + v 12)) ↔ (0 < (v 7 - v 8 - v 10 + 2 * v 12 - v 15))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge115 (v : Vars) : (S v 2 2 4 < S v 1 2 6) ↔ sem2350 v := by
  change ((v 13 + v 15 + v 15) < (v 8 + v 12 + v 17)) ↔ (0 < (v 8 + v 12 - v 13 - 2 * v 15 + v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge116 (v : Vars) : (S v 2 3 4 < S v 1 3 6) ↔ sem2352 v := by
  change ((v 14 + v 15 + v 19) < (v 9 + v 12 + v 21)) ↔ (0 < (v 9 + v 12 - v 14 - v 15 - v 19 + v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge117 (v : Vars) : (S v 2 4 4 < S v 1 4 6) ↔ sem2354 v := by
  change ((v 15 + v 15 + v 22) < (v 10 + v 12 + v 24)) ↔ (0 < (v 10 + v 12 - 2 * v 15 - v 22 + v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge118 (v : Vars) : (S v 2 4 5 < S v 1 5 6) ↔ sem2356 v := by
  change ((v 15 + v 16 + v 23) < (v 11 + v 12 + v 26)) ↔ (0 < (v 11 + v 12 - v 15 - v 16 - v 23 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge119 (v : Vars) : (S v 2 4 6 < S v 1 6 6) ↔ sem2358 v := by
  change ((v 15 + v 17 + v 24) < (v 12 + v 12 + v 27)) ↔ (0 < (2 * v 12 - v 15 - v 17 - v 24 + v 27))
  constructor <;> intro h <;> linarith only [h]
end E827Hard.M34343976960
