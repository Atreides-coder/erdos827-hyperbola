module

public import Proof.HardSem34352390144
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace E827Hard.M34352390144
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem atomBridge0 (v : Vars) : (S v 0 0 1 < S v 0 0 0) ↔ sem2 v := by
  change ((v 0 + v 1 + v 1) < (v 0 + v 0 + v 0)) ↔ (0 < (v 0 - v 1))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1 (v : Vars) : (S v 0 0 2 < S v 0 0 1) ↔ sem14 v := by
  change ((v 0 + v 2 + v 2) < (v 0 + v 1 + v 1)) ↔ (0 < (v 1 - v 2))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge2 (v : Vars) : (S v 0 0 5 < S v 0 0 4) ↔ sem38 v := by
  change ((v 0 + v 5 + v 5) < (v 0 + v 4 + v 4)) ↔ (0 < (v 4 - v 5))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge3 (v : Vars) : (S v 0 0 6 < S v 0 0 4) ↔ sem40 v := by
  change ((v 0 + v 6 + v 6) < (v 0 + v 4 + v 4)) ↔ (0 < (v 4 - v 6))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge4 (v : Vars) : (S v 0 0 6 < S v 0 0 5) ↔ sem42 v := by
  change ((v 0 + v 6 + v 6) < (v 0 + v 5 + v 5)) ↔ (0 < (v 5 - v 6))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge5 (v : Vars) : (S v 0 1 4 < S v 0 1 3) ↔ sem74 v := by
  change ((v 1 + v 4 + v 10) < (v 1 + v 3 + v 9)) ↔ (0 < (v 3 - v 4 + v 9 - v 10))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge6 (v : Vars) : (S v 0 1 5 < S v 0 1 4) ↔ sem80 v := by
  change ((v 1 + v 5 + v 11) < (v 1 + v 4 + v 10)) ↔ (0 < (v 4 - v 5 + v 10 - v 11))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge7 (v : Vars) : (S v 0 1 6 < S v 0 1 4) ↔ sem82 v := by
  change ((v 1 + v 6 + v 12) < (v 1 + v 4 + v 10)) ↔ (0 < (v 4 - v 6 + v 10 - v 12))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge8 (v : Vars) : (S v 0 1 6 < S v 0 1 5) ↔ sem84 v := by
  change ((v 1 + v 6 + v 12) < (v 1 + v 5 + v 11)) ↔ (0 < (v 5 - v 6 + v 11 - v 12))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge9 (v : Vars) : (S v 0 2 3 < S v 0 2 2) ↔ sem108 v := by
  change ((v 2 + v 3 + v 14) < (v 2 + v 2 + v 13)) ↔ (0 < (v 2 - v 3 + v 13 - v 14))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge10 (v : Vars) : (S v 0 2 6 < S v 0 2 3) ↔ sem120 v := by
  change ((v 2 + v 6 + v 17) < (v 2 + v 3 + v 14)) ↔ (0 < (v 3 - v 6 + v 14 - v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge11 (v : Vars) : (S v 0 2 4 < S v 0 2 5) ↔ sem121 v := by
  change ((v 2 + v 4 + v 15) < (v 2 + v 5 + v 16)) ↔ ((v 4 - v 5 + v 15 - v 16) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge12 (v : Vars) : (S v 0 2 4 < S v 0 2 6) ↔ sem123 v := by
  change ((v 2 + v 4 + v 15) < (v 2 + v 6 + v 17)) ↔ ((v 4 - v 6 + v 15 - v 17) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge13 (v : Vars) : (S v 0 2 5 < S v 0 2 6) ↔ sem125 v := by
  change ((v 2 + v 5 + v 16) < (v 2 + v 6 + v 17)) ↔ ((v 5 - v 6 + v 16 - v 17) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge14 (v : Vars) : (S v 0 3 4 < S v 0 3 5) ↔ sem157 v := by
  change ((v 3 + v 4 + v 19) < (v 3 + v 5 + v 20)) ↔ ((v 4 - v 5 + v 19 - v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge15 (v : Vars) : (S v 0 3 5 < S v 0 3 6) ↔ sem161 v := by
  change ((v 3 + v 5 + v 20) < (v 3 + v 6 + v 21)) ↔ ((v 5 - v 6 + v 20 - v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge16 (v : Vars) : (S v 0 4 5 < S v 0 1 4) ↔ sem182 v := by
  change ((v 4 + v 5 + v 23) < (v 1 + v 4 + v 10)) ↔ (0 < (v 1 - v 5 + v 10 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge17 (v : Vars) : (S v 0 3 4 < S v 0 2 4) ↔ sem186 v := by
  change ((v 3 + v 4 + v 19) < (v 2 + v 4 + v 15)) ↔ (0 < (v 2 - v 3 + v 15 - v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge18 (v : Vars) : (S v 0 2 4 < S v 0 4 5) ↔ sem187 v := by
  change ((v 2 + v 4 + v 15) < (v 4 + v 5 + v 23)) ↔ ((v 2 - v 5 + v 15 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge19 (v : Vars) : (S v 0 4 4 < S v 0 4 5) ↔ sem195 v := by
  change ((v 4 + v 4 + v 22) < (v 4 + v 5 + v 23)) ↔ ((v 4 - v 5 + v 22 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge20 (v : Vars) : (S v 0 4 5 < S v 0 4 6) ↔ sem199 v := by
  change ((v 4 + v 5 + v 23) < (v 4 + v 6 + v 24)) ↔ ((v 5 - v 6 + v 23 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge21 (v : Vars) : (S v 0 1 5 < S v 0 0 5) ↔ sem202 v := by
  change ((v 1 + v 5 + v 11) < (v 0 + v 5 + v 5)) ↔ (0 < (v 0 - v 1 + v 5 - v 11))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge22 (v : Vars) : (S v 0 5 6 < S v 0 1 5) ↔ sem222 v := by
  change ((v 5 + v 6 + v 26) < (v 1 + v 5 + v 11)) ↔ (0 < (v 1 - v 6 + v 11 - v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge23 (v : Vars) : (S v 0 3 5 < S v 0 2 5) ↔ sem224 v := by
  change ((v 3 + v 5 + v 20) < (v 2 + v 5 + v 16)) ↔ (0 < (v 2 - v 3 + v 16 - v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge24 (v : Vars) : (S v 0 2 5 < S v 0 4 5) ↔ sem225 v := by
  change ((v 2 + v 5 + v 16) < (v 4 + v 5 + v 23)) ↔ ((v 2 - v 4 + v 16 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge25 (v : Vars) : (S v 0 1 6 < S v 0 0 6) ↔ sem244 v := by
  change ((v 1 + v 6 + v 12) < (v 0 + v 6 + v 6)) ↔ (0 < (v 0 - v 1 + v 6 - v 12))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge26 (v : Vars) : (S v 0 2 6 < S v 0 1 6) ↔ sem254 v := by
  change ((v 2 + v 6 + v 17) < (v 1 + v 6 + v 12)) ↔ (0 < (v 1 - v 2 + v 12 - v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge27 (v : Vars) : (S v 0 5 6 < S v 0 1 6) ↔ sem260 v := by
  change ((v 5 + v 6 + v 26) < (v 1 + v 6 + v 12)) ↔ (0 < (v 1 - v 5 + v 12 - v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge28 (v : Vars) : (S v 0 3 6 < S v 0 2 6) ↔ sem262 v := by
  change ((v 3 + v 6 + v 21) < (v 2 + v 6 + v 17)) ↔ (0 < (v 2 - v 3 + v 17 - v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge29 (v : Vars) : (S v 1 2 3 < S v 1 2 2) ↔ sem340 v := by
  change ((v 8 + v 9 + v 14) < (v 8 + v 8 + v 13)) ↔ (0 < (v 8 - v 9 + v 13 - v 14))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge30 (v : Vars) : (S v 1 2 5 < S v 1 2 3) ↔ sem350 v := by
  change ((v 8 + v 11 + v 16) < (v 8 + v 9 + v 14)) ↔ (0 < (v 9 - v 11 + v 14 - v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge31 (v : Vars) : (S v 1 2 6 < S v 1 2 3) ↔ sem352 v := by
  change ((v 8 + v 12 + v 17) < (v 8 + v 9 + v 14)) ↔ (0 < (v 9 - v 12 + v 14 - v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge32 (v : Vars) : (S v 1 2 4 < S v 1 2 5) ↔ sem353 v := by
  change ((v 8 + v 10 + v 15) < (v 8 + v 11 + v 16)) ↔ ((v 10 - v 11 + v 15 - v 16) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge33 (v : Vars) : (S v 1 3 5 < S v 1 3 6) ↔ sem393 v := by
  change ((v 9 + v 11 + v 20) < (v 9 + v 12 + v 21)) ↔ ((v 11 - v 12 + v 20 - v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge34 (v : Vars) : (S v 1 3 4 < S v 1 2 4) ↔ sem412 v := by
  change ((v 9 + v 10 + v 19) < (v 8 + v 10 + v 15)) ↔ (0 < (v 8 - v 9 + v 15 - v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge35 (v : Vars) : (S v 1 3 5 < S v 1 2 5) ↔ sem444 v := by
  change ((v 9 + v 11 + v 20) < (v 8 + v 11 + v 16)) ↔ (0 < (v 8 - v 9 + v 16 - v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge36 (v : Vars) : (S v 1 5 6 < S v 0 1 6) ↔ sem472 v := by
  change ((v 11 + v 12 + v 26) < (v 1 + v 6 + v 12)) ↔ (0 < (v 1 + v 6 - v 11 - v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge37 (v : Vars) : (S v 1 2 6 < S v 1 1 6) ↔ sem474 v := by
  change ((v 8 + v 12 + v 17) < (v 7 + v 12 + v 12)) ↔ (0 < (v 7 - v 8 + v 12 - v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge38 (v : Vars) : (S v 1 3 6 < S v 1 2 6) ↔ sem478 v := by
  change ((v 9 + v 12 + v 21) < (v 8 + v 12 + v 17)) ↔ (0 < (v 8 - v 9 + v 17 - v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge39 (v : Vars) : (S v 2 2 2 < S v 0 2 2) ↔ sem500 v := by
  change ((v 13 + v 13 + v 13) < (v 2 + v 2 + v 13)) ↔ (0 < (v 2 - v 13))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge40 (v : Vars) : (S v 1 2 4 < S v 0 2 4) ↔ sem554 v := by
  change ((v 8 + v 10 + v 15) < (v 2 + v 4 + v 15)) ↔ (0 < (v 2 + v 4 - v 8 - v 10))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge41 (v : Vars) : (S v 0 2 4 < S v 2 4 5) ↔ sem559 v := by
  change ((v 2 + v 4 + v 15) < (v 15 + v 16 + v 23)) ↔ ((v 2 + v 4 - v 16 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge42 (v : Vars) : (S v 2 2 5 < S v 0 2 5) ↔ sem588 v := by
  change ((v 13 + v 16 + v 16) < (v 2 + v 5 + v 16)) ↔ (0 < (v 2 + v 5 - v 13 - v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge43 (v : Vars) : (S v 0 2 5 < S v 2 4 5) ↔ sem591 v := by
  change ((v 2 + v 5 + v 16) < (v 15 + v 16 + v 23)) ↔ ((v 2 + v 5 - v 15 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge44 (v : Vars) : (S v 2 2 6 < S v 1 2 6) ↔ sem638 v := by
  change ((v 13 + v 17 + v 17) < (v 8 + v 12 + v 17)) ↔ (0 < (v 8 + v 12 - v 13 - v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge45 (v : Vars) : (S v 2 3 6 < S v 1 2 6) ↔ sem640 v := by
  change ((v 14 + v 17 + v 21) < (v 8 + v 12 + v 17)) ↔ (0 < (v 8 + v 12 - v 14 - v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge46 (v : Vars) : (S v 2 3 5 < S v 1 3 5) ↔ sem716 v := by
  change ((v 14 + v 16 + v 20) < (v 9 + v 11 + v 20)) ↔ (0 < (v 9 + v 11 - v 14 - v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge47 (v : Vars) : (S v 2 3 6 < S v 1 3 6) ↔ sem752 v := by
  change ((v 14 + v 17 + v 21) < (v 9 + v 12 + v 21)) ↔ (0 < (v 9 + v 12 - v 14 - v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge48 (v : Vars) : (S v 0 4 5 < S v 2 4 5) ↔ sem803 v := by
  change ((v 4 + v 5 + v 23) < (v 15 + v 16 + v 23)) ↔ ((v 4 + v 5 - v 15 - v 16) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge49 (v : Vars) : (S v 0 4 5 < S v 3 4 5) ↔ sem805 v := by
  change ((v 4 + v 5 + v 23) < (v 19 + v 20 + v 23)) ↔ ((v 4 + v 5 - v 19 - v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge50 (v : Vars) : (S v 2 4 5 < S v 3 4 5) ↔ sem823 v := by
  change ((v 15 + v 16 + v 23) < (v 19 + v 20 + v 23)) ↔ ((v 15 + v 16 - v 19 - v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge51 (v : Vars) : (S v 1 4 6 < S v 0 4 6) ↔ sem844 v := by
  change ((v 10 + v 12 + v 24) < (v 4 + v 6 + v 24)) ↔ (0 < (v 4 + v 6 - v 10 - v 12))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge52 (v : Vars) : (S v 1 5 6 < S v 0 5 6) ↔ sem928 v := by
  change ((v 11 + v 12 + v 26) < (v 5 + v 6 + v 26)) ↔ (0 < (v 5 + v 6 - v 11 - v 12))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge53 (v : Vars) : ((W v 0 1 + W v 0 1) < (W v 0 0 + W v 1 1)) ↔ sem1010 v := by
  change ((v 1 + v 1) < (v 0 + v 7)) ↔ (0 < (v 0 - 2 * v 1 + v 7))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge54 (v : Vars) : ((W v 0 2 + W v 1 1) < (W v 0 1 + W v 1 2)) ↔ sem1022 v := by
  change ((v 2 + v 7) < (v 1 + v 8)) ↔ (0 < (v 1 - v 2 - v 7 + v 8))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge55 (v : Vars) : ((W v 0 3 + W v 1 2) < (W v 0 2 + W v 1 3)) ↔ sem1032 v := by
  change ((v 3 + v 8) < (v 2 + v 9)) ↔ (0 < (v 2 - v 3 - v 8 + v 9))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge56 (v : Vars) : ((W v 0 4 + W v 1 3) < (W v 0 3 + W v 1 4)) ↔ sem1040 v := by
  change ((v 4 + v 9) < (v 3 + v 10)) ↔ (0 < (v 3 - v 4 - v 9 + v 10))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge57 (v : Vars) : ((W v 0 5 + W v 1 4) < (W v 0 4 + W v 1 5)) ↔ sem1046 v := by
  change ((v 5 + v 10) < (v 4 + v 11)) ↔ (0 < (v 4 - v 5 - v 10 + v 11))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge58 (v : Vars) : ((W v 0 6 + W v 1 5) < (W v 0 5 + W v 1 6)) ↔ sem1050 v := by
  change ((v 6 + v 11) < (v 5 + v 12)) ↔ (0 < (v 5 - v 6 - v 11 + v 12))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge59 (v : Vars) : ((W v 1 2 + W v 1 2) < (W v 1 1 + W v 2 2)) ↔ sem1232 v := by
  change ((v 8 + v 8) < (v 7 + v 13)) ↔ (0 < (v 7 - 2 * v 8 + v 13))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge60 (v : Vars) : ((W v 1 3 + W v 2 2) < (W v 1 2 + W v 2 3)) ↔ sem1242 v := by
  change ((v 9 + v 13) < (v 8 + v 14)) ↔ (0 < (v 8 - v 9 - v 13 + v 14))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge61 (v : Vars) : ((W v 2 3 + W v 2 3) < (W v 2 2 + W v 3 3)) ↔ sem1362 v := by
  change ((v 14 + v 14) < (v 13 + v 18)) ↔ (0 < (v 13 - 2 * v 14 + v 18))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge62 (v : Vars) : ((W v 2 4 + W v 3 3) < (W v 2 3 + W v 3 4)) ↔ sem1370 v := by
  change ((v 15 + v 18) < (v 14 + v 19)) ↔ (0 < (v 14 - v 15 - v 18 + v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge63 (v : Vars) : ((W v 2 5 + W v 3 4) < (W v 2 4 + W v 3 5)) ↔ sem1376 v := by
  change ((v 16 + v 19) < (v 15 + v 20)) ↔ (0 < (v 15 - v 16 - v 19 + v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge64 (v : Vars) : ((W v 2 6 + W v 3 5) < (W v 2 5 + W v 3 6)) ↔ sem1380 v := by
  change ((v 17 + v 20) < (v 16 + v 21)) ↔ (0 < (v 16 - v 17 - v 20 + v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge65 (v : Vars) : ((W v 3 5 + W v 4 4) < (W v 3 4 + W v 4 5)) ↔ sem1436 v := by
  change ((v 20 + v 22) < (v 19 + v 23)) ↔ (0 < (v 19 - v 20 - v 22 + v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge66 (v : Vars) : ((W v 3 6 + W v 4 5) < (W v 3 5 + W v 4 6)) ↔ sem1440 v := by
  change ((v 21 + v 23) < (v 20 + v 24)) ↔ (0 < (v 20 - v 21 - v 23 + v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge67 (v : Vars) : ((W v 4 5 + W v 4 5) < (W v 4 4 + W v 5 5)) ↔ sem1460 v := by
  change ((v 23 + v 23) < (v 22 + v 25)) ↔ (0 < (v 22 - 2 * v 23 + v 25))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge68 (v : Vars) : ((W v 4 6 + W v 5 5) < (W v 4 5 + W v 5 6)) ↔ sem1464 v := by
  change ((v 24 + v 25) < (v 23 + v 26)) ↔ (0 < (v 23 - v 24 - v 25 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge69 (v : Vars) : ((W v 5 6 + W v 5 6) < (W v 5 5 + W v 6 6)) ↔ sem1470 v := by
  change ((v 26 + v 26) < (v 25 + v 27)) ↔ (0 < (v 25 - 2 * v 26 + v 27))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge70 (v : Vars) : (L v 0 < L v 1) ↔ sem1471 v := by
  change (v 28 < v 29) ↔ ((v 28 - v 29) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge71 (v : Vars) : (L v 2 < L v 3) ↔ sem1475 v := by
  change (v 30 < v 31) ↔ ((v 30 - v 31) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge72 (v : Vars) : (L v 4 < L v 5) ↔ sem1479 v := by
  change (v 32 < v 33) ↔ ((v 32 - v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge73 (v : Vars) : (L v 5 < L v 6) ↔ sem1481 v := by
  change (v 33 < v 34) ↔ ((v 33 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge74 (v : Vars) : ((L v 0 + L v 1 + L v 5 + L v 6) < 0) ↔ sem1501 v := by
  change ((v 28 + v 29 + v 33 + v 34) < 0) ↔ ((v 28 + v 29 + v 33 + v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge75 (v : Vars) : (0 < (L v 0 + L v 2 + L v 4 + L v 5)) ↔ sem1510 v := by
  change (0 < (v 28 + v 30 + v 32 + v 33)) ↔ (0 < (v 28 + v 30 + v 32 + v 33))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge76 (v : Vars) : ((L v 1 + L v 2 + L v 3 + L v 6) < 0) ↔ sem1527 v := by
  change ((v 29 + v 30 + v 31 + v 34) < 0) ↔ ((v 29 + v 30 + v 31 + v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge77 (v : Vars) : (S v 0 4 4 < S v 2 4 4) ↔ sem1615 v := by
  change ((v 4 + v 4 + v 22) < (v 15 + v 15 + v 22)) ↔ ((v 4 - v 15) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge78 (v : Vars) : (0 < (L v 2 + L v 0 + L v 4 + L v 4)) ↔ sem1618 v := by
  change (0 < (v 30 + v 28 + v 32 + v 32)) ↔ (0 < (v 28 + v 30 + 2 * v 32))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge79 (v : Vars) : (S v 1 4 4 < S v 2 4 4) ↔ sem1733 v := by
  change ((v 10 + v 10 + v 22) < (v 15 + v 15 + v 22)) ↔ ((v 10 - v 15) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge80 (v : Vars) : (0 < (L v 2 + L v 1 + L v 4 + L v 4)) ↔ sem1736 v := by
  change (0 < (v 30 + v 29 + v 32 + v 32)) ↔ (0 < (v 29 + v 30 + 2 * v 32))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge81 (v : Vars) : (S v 1 3 5 < S v 3 3 5) ↔ sem1759 v := by
  change ((v 9 + v 11 + v 20) < (v 18 + v 20 + v 20)) ↔ ((v 9 + v 11 - v 18 - v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge82 (v : Vars) : (0 < (L v 3 + L v 1 + L v 3 + L v 5)) ↔ sem1762 v := by
  change (0 < (v 31 + v 29 + v 31 + v 33)) ↔ (0 < (v 29 + 2 * v 31 + v 33))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge83 (v : Vars) : (S v 1 1 5 < S v 1 4 5) ↔ sem1781 v := by
  change ((v 7 + v 11 + v 11) < (v 10 + v 11 + v 23)) ↔ ((v 7 - v 10 + v 11 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge84 (v : Vars) : (0 < (L v 4 + L v 1 + L v 1 + L v 5)) ↔ sem1784 v := by
  change (0 < (v 32 + v 29 + v 29 + v 33)) ↔ (0 < (2 * v 29 + v 32 + v 33))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge85 (v : Vars) : (S v 1 1 5 = S v 1 4 5) ↔ sem5411 v := by
  change ((v 7 + v 11 + v 11) = (v 10 + v 11 + v 23)) ↔ ¬ ((v 7 - v 10 + v 11 - v 23) < 0) ∧ ¬ (0 < (v 7 - v 10 + v 11 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge86 (v : Vars) : ((L v 4 + L v 1 + L v 1 + L v 5) = 0) ↔ sem5412 v := by
  change ((v 32 + v 29 + v 29 + v 33) = 0) ↔ ¬ ((2 * v 29 + v 32 + v 33) < 0) ∧ ¬ (0 < (2 * v 29 + v 32 + v 33))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge87 (v : Vars) : (S v 1 1 6 < S v 1 4 6) ↔ sem1785 v := by
  change ((v 7 + v 12 + v 12) < (v 10 + v 12 + v 24)) ↔ ((v 7 - v 10 + v 12 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge88 (v : Vars) : (0 < (L v 4 + L v 1 + L v 1 + L v 6)) ↔ sem1788 v := by
  change (0 < (v 32 + v 29 + v 29 + v 34)) ↔ (0 < (2 * v 29 + v 32 + v 34))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge89 (v : Vars) : (S v 1 1 6 < S v 1 5 6) ↔ sem1815 v := by
  change ((v 7 + v 12 + v 12) < (v 11 + v 12 + v 26)) ↔ ((v 7 - v 11 + v 12 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge90 (v : Vars) : (0 < (L v 5 + L v 1 + L v 1 + L v 6)) ↔ sem1818 v := by
  change (0 < (v 33 + v 29 + v 29 + v 34)) ↔ (0 < (2 * v 29 + v 33 + v 34))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge91 (v : Vars) : (S v 2 4 4 < S v 3 4 4) ↔ sem1879 v := by
  change ((v 15 + v 15 + v 22) < (v 19 + v 19 + v 22)) ↔ ((v 15 - v 19) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge92 (v : Vars) : (0 < (L v 3 + L v 2 + L v 4 + L v 4)) ↔ sem1882 v := by
  change (0 < (v 31 + v 30 + v 32 + v 32)) ↔ (0 < (v 30 + v 31 + 2 * v 32))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge93 (v : Vars) : (S v 0 2 4 < S v 0 4 4) ↔ sem1887 v := by
  change ((v 2 + v 4 + v 15) < (v 4 + v 4 + v 22)) ↔ ((v 2 - v 4 + v 15 - v 22) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge94 (v : Vars) : (0 < (L v 4 + L v 2 + L v 0 + L v 4)) ↔ sem1618 v := by
  change (0 < (v 32 + v 30 + v 28 + v 32)) ↔ (0 < (v 28 + v 30 + 2 * v 32))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge95 (v : Vars) : (S v 1 2 4 < S v 1 4 4) ↔ sem1889 v := by
  change ((v 8 + v 10 + v 15) < (v 10 + v 10 + v 22)) ↔ ((v 8 - v 10 + v 15 - v 22) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge96 (v : Vars) : (0 < (L v 4 + L v 2 + L v 1 + L v 4)) ↔ sem1736 v := by
  change (0 < (v 32 + v 30 + v 29 + v 32)) ↔ (0 < (v 29 + v 30 + 2 * v 32))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge97 (v : Vars) : (S v 2 2 4 < S v 2 4 4) ↔ sem1897 v := by
  change ((v 13 + v 15 + v 15) < (v 15 + v 15 + v 22)) ↔ ((v 13 - v 22) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge98 (v : Vars) : (0 < (L v 4 + L v 2 + L v 2 + L v 4)) ↔ sem1900 v := by
  change (0 < (v 32 + v 30 + v 30 + v 32)) ↔ (0 < (v 30 + v 32))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge99 (v : Vars) : (S v 1 3 3 < S v 1 3 5) ↔ sem1991 v := by
  change ((v 9 + v 9 + v 18) < (v 9 + v 11 + v 20)) ↔ ((v 9 - v 11 + v 18 - v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge100 (v : Vars) : (0 < (L v 5 + L v 3 + L v 1 + L v 3)) ↔ sem1762 v := by
  change (0 < (v 33 + v 31 + v 29 + v 31)) ↔ (0 < (v 29 + 2 * v 31 + v 33))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge101 (v : Vars) : (S v 1 1 4 < S v 1 1 5) ↔ sem2027 v := by
  change ((v 7 + v 10 + v 10) < (v 7 + v 11 + v 11)) ↔ ((v 10 - v 11) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge102 (v : Vars) : (0 < (L v 5 + L v 4 + L v 1 + L v 1)) ↔ sem1784 v := by
  change (0 < (v 33 + v 32 + v 29 + v 29)) ↔ (0 < (2 * v 29 + v 32 + v 33))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge103 (v : Vars) : (S v 1 1 4 = S v 1 1 5) ↔ sem7413 v := by
  change ((v 7 + v 10 + v 10) = (v 7 + v 11 + v 11)) ↔ ¬ ((v 10 - v 11) < 0) ∧ ¬ (0 < (v 10 - v 11))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge104 (v : Vars) : ((L v 5 + L v 4 + L v 1 + L v 1) = 0) ↔ sem5412 v := by
  change ((v 33 + v 32 + v 29 + v 29) = 0) ↔ ¬ ((2 * v 29 + v 32 + v 33) < 0) ∧ ¬ (0 < (2 * v 29 + v 32 + v 33))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge105 (v : Vars) : (S v 1 1 4 < S v 1 1 6) ↔ sem2041 v := by
  change ((v 7 + v 10 + v 10) < (v 7 + v 12 + v 12)) ↔ ((v 10 - v 12) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge106 (v : Vars) : (0 < (L v 6 + L v 4 + L v 1 + L v 1)) ↔ sem1788 v := by
  change (0 < (v 34 + v 32 + v 29 + v 29)) ↔ (0 < (2 * v 29 + v 32 + v 34))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge107 (v : Vars) : (S v 1 1 5 < S v 1 1 6) ↔ sem2049 v := by
  change ((v 7 + v 11 + v 11) < (v 7 + v 12 + v 12)) ↔ ((v 11 - v 12) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge108 (v : Vars) : (0 < (L v 6 + L v 5 + L v 1 + L v 1)) ↔ sem1818 v := by
  change (0 < (v 34 + v 33 + v 29 + v 29)) ↔ (0 < (2 * v 29 + v 33 + v 34))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge109 (v : Vars) : (S v 0 1 4 = S v 0 2 3) ↔ sem7961 v := by
  change ((v 1 + v 4 + v 10) = (v 2 + v 3 + v 14)) ↔ ¬ ((v 1 - v 2 - v 3 + v 4 + v 10 - v 14) < 0) ∧ ¬ (0 < (v 1 - v 2 - v 3 + v 4 + v 10 - v 14))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge110 (v : Vars) : (S v 1 2 3 < S v 1 1 4) ↔ sem2060 v := by
  change ((v 8 + v 9 + v 14) < (v 7 + v 10 + v 10)) ↔ (0 < (v 7 - v 8 - v 9 + 2 * v 10 - v 14))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge111 (v : Vars) : (S v 2 2 3 < S v 1 2 4) ↔ sem2062 v := by
  change ((v 13 + v 14 + v 14) < (v 8 + v 10 + v 15)) ↔ (0 < (v 8 + v 10 - v 13 - 2 * v 14 + v 15))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge112 (v : Vars) : (S v 2 3 3 < S v 1 3 4) ↔ sem2064 v := by
  change ((v 14 + v 14 + v 18) < (v 9 + v 10 + v 19)) ↔ (0 < (v 9 + v 10 - 2 * v 14 - v 18 + v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge113 (v : Vars) : (S v 2 3 4 < S v 1 4 4) ↔ sem2066 v := by
  change ((v 14 + v 15 + v 19) < (v 10 + v 10 + v 22)) ↔ (0 < (2 * v 10 - v 14 - v 15 - v 19 + v 22))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge114 (v : Vars) : (S v 2 3 5 < S v 1 4 5) ↔ sem2068 v := by
  change ((v 14 + v 16 + v 20) < (v 10 + v 11 + v 23)) ↔ (0 < (v 10 + v 11 - v 14 - v 16 - v 20 + v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge115 (v : Vars) : (S v 2 3 6 < S v 1 4 6) ↔ sem2070 v := by
  change ((v 14 + v 17 + v 21) < (v 10 + v 12 + v 24)) ↔ (0 < (v 10 + v 12 - v 14 - v 17 - v 21 + v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge116 (v : Vars) : ((L v 2 + L v 3) < (L v 1 + L v 4)) ↔ sem2072 v := by
  change ((v 30 + v 31) < (v 29 + v 32)) ↔ (0 < (v 29 - v 30 - v 31 + v 32))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge117 (v : Vars) : (S v 0 1 4 = S v 1 2 3) ↔ sem7963 v := by
  change ((v 1 + v 4 + v 10) = (v 8 + v 9 + v 14)) ↔ ¬ ((v 1 + v 4 - v 8 - v 9 + v 10 - v 14) < 0) ∧ ¬ (0 < (v 1 + v 4 - v 8 - v 9 + v 10 - v 14))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge118 (v : Vars) : (S v 0 0 4 < S v 0 2 3) ↔ sem2075 v := by
  change ((v 0 + v 4 + v 4) < (v 2 + v 3 + v 14)) ↔ ((v 0 - v 2 - v 3 + 2 * v 4 - v 14) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge119 (v : Vars) : (S v 2 2 3 < S v 0 2 4) ↔ sem2078 v := by
  change ((v 13 + v 14 + v 14) < (v 2 + v 4 + v 15)) ↔ (0 < (v 2 + v 4 - v 13 - 2 * v 14 + v 15))
  constructor <;> intro h <;> linarith only [h]
end E827Hard.M34352390144
