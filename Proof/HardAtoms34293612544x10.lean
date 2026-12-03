module

public import Proof.HardSem34293612544
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace E827Hard.M34293612544
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem atomBridge1200 (v : Vars) : ((L v 1 + L v 5) < (L v 2 + L v 6)) ↔ sem3575 v := by
  change ((v 29 + v 33) < (v 30 + v 34)) ↔ ((v 29 - v 30 + v 33 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1201 (v : Vars) : (S v 1 3 6 = S v 2 3 5) ↔ sem8352 v := by
  change ((v 9 + v 12 + v 21) = (v 14 + v 16 + v 20)) ↔ ¬ ((v 9 + v 12 - v 14 - v 16 - v 20 + v 21) < 0) ∧ ¬ (0 < (v 9 + v 12 - v 14 - v 16 - v 20 + v 21))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1202 (v : Vars) : (S v 0 2 5 < S v 0 1 6) ↔ sem2362 v := by
  change ((v 2 + v 5 + v 16) < (v 1 + v 6 + v 12)) ↔ (0 < (v 1 - v 2 - v 5 + v 6 + v 12 - v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1203 (v : Vars) : (S v 1 2 5 < S v 1 1 6) ↔ sem2364 v := by
  change ((v 8 + v 11 + v 16) < (v 7 + v 12 + v 12)) ↔ (0 < (v 7 - v 8 - v 11 + 2 * v 12 - v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1204 (v : Vars) : (S v 2 2 5 < S v 1 2 6) ↔ sem2366 v := by
  change ((v 13 + v 16 + v 16) < (v 8 + v 12 + v 17)) ↔ (0 < (v 8 + v 12 - v 13 - 2 * v 16 + v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1205 (v : Vars) : (S v 1 4 6 < S v 2 4 5) ↔ sem2369 v := by
  change ((v 10 + v 12 + v 24) < (v 15 + v 16 + v 23)) ↔ ((v 10 + v 12 - v 15 - v 16 - v 23 + v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1206 (v : Vars) : (S v 1 5 6 < S v 2 5 5) ↔ sem2371 v := by
  change ((v 11 + v 12 + v 26) < (v 16 + v 16 + v 25)) ↔ ((v 11 + v 12 - 2 * v 16 - v 25 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1207 (v : Vars) : (S v 1 6 6 < S v 2 5 6) ↔ sem2373 v := by
  change ((v 12 + v 12 + v 27) < (v 16 + v 17 + v 26)) ↔ ((2 * v 12 - v 16 - v 17 - v 26 + v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1208 (v : Vars) : ((L v 1 + L v 6) < (L v 2 + L v 5)) ↔ sem2375 v := by
  change ((v 29 + v 34) < (v 30 + v 33)) ↔ ((v 29 - v 30 - v 33 + v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1209 (v : Vars) : (S v 0 1 6 < S v 0 2 5) ↔ sem2361 v := by
  change ((v 1 + v 6 + v 12) < (v 2 + v 5 + v 16)) ↔ ((v 1 - v 2 - v 5 + v 6 + v 12 - v 16) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1210 (v : Vars) : (S v 1 1 6 < S v 1 2 5) ↔ sem2363 v := by
  change ((v 7 + v 12 + v 12) < (v 8 + v 11 + v 16)) ↔ ((v 7 - v 8 - v 11 + 2 * v 12 - v 16) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1211 (v : Vars) : (S v 1 2 6 < S v 2 2 5) ↔ sem2365 v := by
  change ((v 8 + v 12 + v 17) < (v 13 + v 16 + v 16)) ↔ ((v 8 + v 12 - v 13 - 2 * v 16 + v 17) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1212 (v : Vars) : (S v 2 4 5 < S v 1 4 6) ↔ sem2370 v := by
  change ((v 15 + v 16 + v 23) < (v 10 + v 12 + v 24)) ↔ (0 < (v 10 + v 12 - v 15 - v 16 - v 23 + v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1213 (v : Vars) : (S v 2 5 5 < S v 1 5 6) ↔ sem2372 v := by
  change ((v 16 + v 16 + v 25) < (v 11 + v 12 + v 26)) ↔ (0 < (v 11 + v 12 - 2 * v 16 - v 25 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1214 (v : Vars) : (S v 2 5 6 < S v 1 6 6) ↔ sem2374 v := by
  change ((v 16 + v 17 + v 26) < (v 12 + v 12 + v 27)) ↔ (0 < (2 * v 12 - v 16 - v 17 - v 26 + v 27))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1215 (v : Vars) : ((L v 2 + L v 5) < (L v 1 + L v 6)) ↔ sem2376 v := by
  change ((v 30 + v 33) < (v 29 + v 34)) ↔ (0 < (v 29 - v 30 - v 33 + v 34))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1216 (v : Vars) : (S v 1 2 5 = S v 3 5 6) ↔ sem8355 v := by
  change ((v 8 + v 11 + v 16) = (v 20 + v 21 + v 26)) ↔ ¬ ((v 8 + v 11 + v 16 - v 20 - v 21 - v 26) < 0) ∧ ¬ (0 < (v 8 + v 11 + v 16 - v 20 - v 21 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1217 (v : Vars) : (S v 3 4 6 < S v 1 2 4) ↔ sem3514 v := by
  change ((v 19 + v 21 + v 24) < (v 8 + v 10 + v 15)) ↔ (0 < (v 8 + v 10 + v 15 - v 19 - v 21 - v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1218 (v : Vars) : (S v 1 3 5 = S v 2 5 6) ↔ sem8357 v := by
  change ((v 9 + v 11 + v 20) = (v 16 + v 17 + v 26)) ↔ ¬ ((v 9 + v 11 - v 16 - v 17 + v 20 - v 26) < 0) ∧ ¬ (0 < (v 9 + v 11 - v 16 - v 17 + v 20 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1219 (v : Vars) : (S v 2 4 6 < S v 1 3 4) ↔ sem3530 v := by
  change ((v 15 + v 17 + v 24) < (v 9 + v 10 + v 19)) ↔ (0 < (v 9 + v 10 - v 15 - v 17 + v 19 - v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1220 (v : Vars) : (S v 1 5 6 = S v 2 3 5) ↔ sem8359 v := by
  change ((v 11 + v 12 + v 26) = (v 14 + v 16 + v 20)) ↔ ¬ ((v 11 + v 12 - v 14 - v 16 - v 20 + v 26) < 0) ∧ ¬ (0 < (v 11 + v 12 - v 14 - v 16 - v 20 + v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1221 (v : Vars) : (S v 2 3 4 < S v 1 4 6) ↔ sem2210 v := by
  change ((v 14 + v 15 + v 19) < (v 10 + v 12 + v 24)) ↔ (0 < (v 10 + v 12 - v 14 - v 15 - v 19 + v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1222 (v : Vars) : (S v 1 4 6 < S v 2 3 4) ↔ sem2209 v := by
  change ((v 10 + v 12 + v 24) < (v 14 + v 15 + v 19)) ↔ ((v 10 + v 12 - v 14 - v 15 - v 19 + v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1223 (v : Vars) : (S v 1 2 6 = S v 3 5 6) ↔ sem8362 v := by
  change ((v 8 + v 12 + v 17) = (v 20 + v 21 + v 26)) ↔ ¬ ((v 8 + v 12 + v 17 - v 20 - v 21 - v 26) < 0) ∧ ¬ (0 < (v 8 + v 12 + v 17 - v 20 - v 21 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1224 (v : Vars) : (S v 3 4 5 < S v 1 2 4) ↔ sem3418 v := by
  change ((v 19 + v 20 + v 23) < (v 8 + v 10 + v 15)) ↔ (0 < (v 8 + v 10 + v 15 - v 19 - v 20 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1225 (v : Vars) : (S v 3 5 5 < S v 1 2 5) ↔ sem3428 v := by
  change ((v 20 + v 20 + v 25) < (v 8 + v 11 + v 16)) ↔ (0 < (v 8 + v 11 + v 16 - 2 * v 20 - v 25))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1226 (v : Vars) : (S v 1 3 6 = S v 2 5 6) ↔ sem8364 v := by
  change ((v 9 + v 12 + v 21) = (v 16 + v 17 + v 26)) ↔ ¬ ((v 9 + v 12 - v 16 - v 17 + v 21 - v 26) < 0) ∧ ¬ (0 < (v 9 + v 12 - v 16 - v 17 + v 21 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1227 (v : Vars) : (S v 2 4 5 < S v 1 3 4) ↔ sem3434 v := by
  change ((v 15 + v 16 + v 23) < (v 9 + v 10 + v 19)) ↔ (0 < (v 9 + v 10 - v 15 - v 16 + v 19 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1228 (v : Vars) : (S v 2 5 5 < S v 1 3 5) ↔ sem3444 v := by
  change ((v 16 + v 16 + v 25) < (v 9 + v 11 + v 20)) ↔ (0 < (v 9 + v 11 - 2 * v 16 + v 20 - v 25))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1229 (v : Vars) : (S v 1 5 6 = S v 2 3 6) ↔ sem8366 v := by
  change ((v 11 + v 12 + v 26) = (v 14 + v 17 + v 21)) ↔ ¬ ((v 11 + v 12 - v 14 - v 17 - v 21 + v 26) < 0) ∧ ¬ (0 < (v 11 + v 12 - v 14 - v 17 - v 21 + v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1230 (v : Vars) : (S v 2 3 4 < S v 1 4 5) ↔ sem2146 v := by
  change ((v 14 + v 15 + v 19) < (v 10 + v 11 + v 23)) ↔ (0 < (v 10 + v 11 - v 14 - v 15 - v 19 + v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1231 (v : Vars) : (S v 1 4 5 < S v 2 3 4) ↔ sem2145 v := by
  change ((v 10 + v 11 + v 23) < (v 14 + v 15 + v 19)) ↔ ((v 10 + v 11 - v 14 - v 15 - v 19 + v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1232 (v : Vars) : (S v 1 2 4 = S v 1 5 6) ↔ sem8370 v := by
  change ((v 8 + v 10 + v 15) = (v 11 + v 12 + v 26)) ↔ ¬ ((v 8 + v 10 - v 11 - v 12 + v 15 - v 26) < 0) ∧ ¬ (0 < (v 8 + v 10 - v 11 - v 12 + v 15 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1233 (v : Vars) : (S v 0 5 6 < S v 0 2 4) ↔ sem3322 v := by
  change ((v 5 + v 6 + v 26) < (v 2 + v 4 + v 15)) ↔ (0 < (v 2 + v 4 - v 5 - v 6 + v 15 - v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1234 (v : Vars) : (S v 1 2 5 = S v 1 4 6) ↔ sem8372 v := by
  change ((v 8 + v 11 + v 16) = (v 10 + v 12 + v 24)) ↔ ¬ ((v 8 - v 10 + v 11 - v 12 + v 16 - v 24) < 0) ∧ ¬ (0 < (v 8 - v 10 + v 11 - v 12 + v 16 - v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1235 (v : Vars) : (S v 0 4 6 < S v 0 2 5) ↔ sem3338 v := by
  change ((v 4 + v 6 + v 24) < (v 2 + v 5 + v 16)) ↔ (0 < (v 2 - v 4 + v 5 - v 6 + v 16 - v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1236 (v : Vars) : (S v 1 2 6 = S v 1 4 5) ↔ sem8374 v := by
  change ((v 8 + v 12 + v 17) = (v 10 + v 11 + v 23)) ↔ ¬ ((v 8 - v 10 - v 11 + v 12 + v 17 - v 23) < 0) ∧ ¬ (0 < (v 8 - v 10 - v 11 + v 12 + v 17 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1237 (v : Vars) : (S v 0 4 5 < S v 0 2 6) ↔ sem3354 v := by
  change ((v 4 + v 5 + v 23) < (v 2 + v 6 + v 17)) ↔ (0 < (v 2 - v 4 - v 5 + v 6 + v 17 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1238 (v : Vars) : (S v 0 2 6 < S v 0 4 5) ↔ sem3353 v := by
  change ((v 2 + v 6 + v 17) < (v 4 + v 5 + v 23)) ↔ ((v 2 - v 4 - v 5 + v 6 + v 17 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1239 (v : Vars) : (S v 1 2 4 = S v 2 5 6) ↔ sem8377 v := by
  change ((v 8 + v 10 + v 15) = (v 16 + v 17 + v 26)) ↔ ¬ ((v 8 + v 10 + v 15 - v 16 - v 17 - v 26) < 0) ∧ ¬ (0 < (v 8 + v 10 + v 15 - v 16 - v 17 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1240 (v : Vars) : (S v 0 5 6 < S v 0 1 4) ↔ sem2890 v := by
  change ((v 5 + v 6 + v 26) < (v 1 + v 4 + v 10)) ↔ (0 < (v 1 + v 4 - v 5 - v 6 + v 10 - v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1241 (v : Vars) : (S v 1 5 6 < S v 1 1 4) ↔ sem2892 v := by
  change ((v 11 + v 12 + v 26) < (v 7 + v 10 + v 10)) ↔ (0 < (v 7 + 2 * v 10 - v 11 - v 12 - v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1242 (v : Vars) : (S v 1 2 5 = S v 2 4 6) ↔ sem8379 v := by
  change ((v 8 + v 11 + v 16) = (v 15 + v 17 + v 24)) ↔ ¬ ((v 8 + v 11 - v 15 + v 16 - v 17 - v 24) < 0) ∧ ¬ (0 < (v 8 + v 11 - v 15 + v 16 - v 17 - v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1243 (v : Vars) : (S v 0 4 6 < S v 0 1 5) ↔ sem2906 v := by
  change ((v 4 + v 6 + v 24) < (v 1 + v 5 + v 11)) ↔ (0 < (v 1 - v 4 + v 5 - v 6 + v 11 - v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1244 (v : Vars) : (S v 1 4 6 < S v 1 1 5) ↔ sem2908 v := by
  change ((v 10 + v 12 + v 24) < (v 7 + v 11 + v 11)) ↔ (0 < (v 7 - v 10 + 2 * v 11 - v 12 - v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1245 (v : Vars) : (S v 1 2 6 = S v 2 4 5) ↔ sem8381 v := by
  change ((v 8 + v 12 + v 17) = (v 15 + v 16 + v 23)) ↔ ¬ ((v 8 + v 12 - v 15 - v 16 + v 17 - v 23) < 0) ∧ ¬ (0 < (v 8 + v 12 - v 15 - v 16 + v 17 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1246 (v : Vars) : (S v 0 4 5 < S v 0 1 6) ↔ sem2922 v := by
  change ((v 4 + v 5 + v 23) < (v 1 + v 6 + v 12)) ↔ (0 < (v 1 - v 4 - v 5 + v 6 + v 12 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1247 (v : Vars) : (S v 0 1 6 < S v 0 4 5) ↔ sem2921 v := by
  change ((v 1 + v 6 + v 12) < (v 4 + v 5 + v 23)) ↔ ((v 1 - v 4 - v 5 + v 6 + v 12 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1248 (v : Vars) : (S v 1 2 4 = S v 4 5 6) ↔ sem8384 v := by
  change ((v 8 + v 10 + v 15) = (v 23 + v 24 + v 26)) ↔ ¬ ((v 8 + v 10 + v 15 - v 23 - v 24 - v 26) < 0) ∧ ¬ (0 < (v 8 + v 10 + v 15 - v 23 - v 24 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1249 (v : Vars) : (S v 3 5 6 < S v 1 2 3) ↔ sem3546 v := by
  change ((v 20 + v 21 + v 26) < (v 8 + v 9 + v 14)) ↔ (0 < (v 8 + v 9 + v 14 - v 20 - v 21 - v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1250 (v : Vars) : (S v 1 4 5 = S v 2 4 6) ↔ sem8386 v := by
  change ((v 10 + v 11 + v 23) = (v 15 + v 17 + v 24)) ↔ ¬ ((v 10 + v 11 - v 15 - v 17 + v 23 - v 24) < 0) ∧ ¬ (0 < (v 10 + v 11 - v 15 - v 17 + v 23 - v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1251 (v : Vars) : (S v 2 3 6 < S v 1 3 5) ↔ sem3562 v := by
  change ((v 14 + v 17 + v 21) < (v 9 + v 11 + v 20)) ↔ (0 < (v 9 + v 11 - v 14 - v 17 + v 20 - v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1252 (v : Vars) : (S v 1 4 6 = S v 2 4 5) ↔ sem8388 v := by
  change ((v 10 + v 12 + v 24) = (v 15 + v 16 + v 23)) ↔ ¬ ((v 10 + v 12 - v 15 - v 16 - v 23 + v 24) < 0) ∧ ¬ (0 < (v 10 + v 12 - v 15 - v 16 - v 23 + v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1253 (v : Vars) : (S v 2 3 5 < S v 1 3 6) ↔ sem2368 v := by
  change ((v 14 + v 16 + v 20) < (v 9 + v 12 + v 21)) ↔ (0 < (v 9 + v 12 - v 14 - v 16 - v 20 + v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1254 (v : Vars) : (S v 1 3 6 < S v 2 3 5) ↔ sem2367 v := by
  change ((v 9 + v 12 + v 21) < (v 14 + v 16 + v 20)) ↔ ((v 9 + v 12 - v 14 - v 16 - v 20 + v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1255 (v : Vars) : (S v 1 2 5 = S v 4 5 6) ↔ sem8391 v := by
  change ((v 8 + v 11 + v 16) = (v 23 + v 24 + v 26)) ↔ ¬ ((v 8 + v 11 + v 16 - v 23 - v 24 - v 26) < 0) ∧ ¬ (0 < (v 8 + v 11 + v 16 - v 23 - v 24 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1256 (v : Vars) : (S v 3 4 6 < S v 1 2 3) ↔ sem3482 v := by
  change ((v 19 + v 21 + v 24) < (v 8 + v 9 + v 14)) ↔ (0 < (v 8 + v 9 + v 14 - v 19 - v 21 - v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1257 (v : Vars) : (S v 4 4 6 < S v 1 2 4) ↔ sem3490 v := by
  change ((v 22 + v 24 + v 24) < (v 8 + v 10 + v 15)) ↔ (0 < (v 8 + v 10 + v 15 - v 22 - 2 * v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1258 (v : Vars) : (S v 1 4 5 = S v 2 5 6) ↔ sem8393 v := by
  change ((v 10 + v 11 + v 23) = (v 16 + v 17 + v 26)) ↔ ¬ ((v 10 + v 11 - v 16 - v 17 + v 23 - v 26) < 0) ∧ ¬ (0 < (v 10 + v 11 - v 16 - v 17 + v 23 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1259 (v : Vars) : (S v 2 3 6 < S v 1 3 4) ↔ sem3498 v := by
  change ((v 14 + v 17 + v 21) < (v 9 + v 10 + v 19)) ↔ (0 < (v 9 + v 10 - v 14 - v 17 + v 19 - v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1260 (v : Vars) : (S v 2 4 6 < S v 1 4 4) ↔ sem3506 v := by
  change ((v 15 + v 17 + v 24) < (v 10 + v 10 + v 22)) ↔ (0 < (2 * v 10 - v 15 - v 17 + v 22 - v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1261 (v : Vars) : (S v 1 5 6 = S v 2 4 5) ↔ sem8395 v := by
  change ((v 11 + v 12 + v 26) = (v 15 + v 16 + v 23)) ↔ ¬ ((v 11 + v 12 - v 15 - v 16 - v 23 + v 26) < 0) ∧ ¬ (0 < (v 11 + v 12 - v 15 - v 16 - v 23 + v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1262 (v : Vars) : (S v 2 3 4 < S v 1 3 6) ↔ sem2320 v := by
  change ((v 14 + v 15 + v 19) < (v 9 + v 12 + v 21)) ↔ (0 < (v 9 + v 12 - v 14 - v 15 - v 19 + v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1263 (v : Vars) : (S v 1 3 6 < S v 2 3 4) ↔ sem2319 v := by
  change ((v 9 + v 12 + v 21) < (v 14 + v 15 + v 19)) ↔ ((v 9 + v 12 - v 14 - v 15 - v 19 + v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1264 (v : Vars) : (S v 1 2 6 = S v 4 5 6) ↔ sem8398 v := by
  change ((v 8 + v 12 + v 17) = (v 23 + v 24 + v 26)) ↔ ¬ ((v 8 + v 12 + v 17 - v 23 - v 24 - v 26) < 0) ∧ ¬ (0 < (v 8 + v 12 + v 17 - v 23 - v 24 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1265 (v : Vars) : (S v 3 4 5 < S v 1 2 3) ↔ sem3386 v := by
  change ((v 19 + v 20 + v 23) < (v 8 + v 9 + v 14)) ↔ (0 < (v 8 + v 9 + v 14 - v 19 - v 20 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1266 (v : Vars) : (S v 4 4 5 < S v 1 2 4) ↔ sem3394 v := by
  change ((v 22 + v 23 + v 23) < (v 8 + v 10 + v 15)) ↔ (0 < (v 8 + v 10 + v 15 - v 22 - 2 * v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1267 (v : Vars) : (S v 4 5 5 < S v 1 2 5) ↔ sem3396 v := by
  change ((v 23 + v 23 + v 25) < (v 8 + v 11 + v 16)) ↔ (0 < (v 8 + v 11 + v 16 - 2 * v 23 - v 25))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1268 (v : Vars) : (S v 1 4 6 = S v 2 5 6) ↔ sem8400 v := by
  change ((v 10 + v 12 + v 24) = (v 16 + v 17 + v 26)) ↔ ¬ ((v 10 + v 12 - v 16 - v 17 + v 24 - v 26) < 0) ∧ ¬ (0 < (v 10 + v 12 - v 16 - v 17 + v 24 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1269 (v : Vars) : (S v 2 3 5 < S v 1 3 4) ↔ sem3402 v := by
  change ((v 14 + v 16 + v 20) < (v 9 + v 10 + v 19)) ↔ (0 < (v 9 + v 10 - v 14 - v 16 + v 19 - v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1270 (v : Vars) : (S v 2 4 5 < S v 1 4 4) ↔ sem3410 v := by
  change ((v 15 + v 16 + v 23) < (v 10 + v 10 + v 22)) ↔ (0 < (2 * v 10 - v 15 - v 16 + v 22 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1271 (v : Vars) : (S v 2 5 5 < S v 1 4 5) ↔ sem3412 v := by
  change ((v 16 + v 16 + v 25) < (v 10 + v 11 + v 23)) ↔ (0 < (v 10 + v 11 - 2 * v 16 + v 23 - v 25))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1272 (v : Vars) : (S v 1 5 6 = S v 2 4 6) ↔ sem8402 v := by
  change ((v 11 + v 12 + v 26) = (v 15 + v 17 + v 24)) ↔ ¬ ((v 11 + v 12 - v 15 - v 17 - v 24 + v 26) < 0) ∧ ¬ (0 < (v 11 + v 12 - v 15 - v 17 - v 24 + v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1273 (v : Vars) : (S v 1 3 5 < S v 2 3 4) ↔ sem2271 v := by
  change ((v 9 + v 11 + v 20) < (v 14 + v 15 + v 19)) ↔ ((v 9 + v 11 - v 14 - v 15 - v 19 + v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1274 (v : Vars) : (S v 1 3 6 = S v 1 4 5) ↔ sem8406 v := by
  change ((v 9 + v 12 + v 21) = (v 10 + v 11 + v 23)) ↔ ¬ ((v 9 - v 10 - v 11 + v 12 + v 21 - v 23) < 0) ∧ ¬ (0 < (v 9 - v 10 - v 11 + v 12 + v 21 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1275 (v : Vars) : (S v 0 4 5 < S v 0 3 6) ↔ sem3370 v := by
  change ((v 4 + v 5 + v 23) < (v 3 + v 6 + v 21)) ↔ (0 < (v 3 - v 4 - v 5 + v 6 + v 21 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1276 (v : Vars) : (S v 1 3 6 = S v 3 4 5) ↔ sem8408 v := by
  change ((v 9 + v 12 + v 21) = (v 19 + v 20 + v 23)) ↔ ¬ ((v 9 + v 12 - v 19 - v 20 + v 21 - v 23) < 0) ∧ ¬ (0 < (v 9 + v 12 - v 19 - v 20 + v 21 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1277 (v : Vars) : (S v 1 4 6 = S v 3 4 5) ↔ sem8410 v := by
  change ((v 10 + v 12 + v 24) = (v 19 + v 20 + v 23)) ↔ ¬ ((v 10 + v 12 - v 19 - v 20 - v 23 + v 24) < 0) ∧ ¬ (0 < (v 10 + v 12 - v 19 - v 20 - v 23 + v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1278 (v : Vars) : (S v 2 3 5 < S v 1 2 6) ↔ sem2798 v := by
  change ((v 14 + v 16 + v 20) < (v 8 + v 12 + v 17)) ↔ (0 < (v 8 + v 12 - v 14 - v 16 + v 17 - v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1279 (v : Vars) : (S v 1 5 6 = S v 3 4 5) ↔ sem8412 v := by
  change ((v 11 + v 12 + v 26) = (v 19 + v 20 + v 23)) ↔ ¬ ((v 11 + v 12 - v 19 - v 20 - v 23 + v 26) < 0) ∧ ¬ (0 < (v 11 + v 12 - v 19 - v 20 - v 23 + v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1280 (v : Vars) : (S v 1 5 6 = S v 3 4 6) ↔ sem8414 v := by
  change ((v 11 + v 12 + v 26) = (v 19 + v 21 + v 24)) ↔ ¬ ((v 11 + v 12 - v 19 - v 21 - v 24 + v 26) < 0) ∧ ¬ (0 < (v 11 + v 12 - v 19 - v 21 - v 24 + v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1281 (v : Vars) : (S v 2 3 6 = S v 2 4 5) ↔ sem8417 v := by
  change ((v 14 + v 17 + v 21) = (v 15 + v 16 + v 23)) ↔ ¬ ((v 14 - v 15 - v 16 + v 17 + v 21 - v 23) < 0) ∧ ¬ (0 < (v 14 - v 15 - v 16 + v 17 + v 21 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1282 (v : Vars) : (S v 1 4 5 < S v 1 3 6) ↔ sem3372 v := by
  change ((v 10 + v 11 + v 23) < (v 9 + v 12 + v 21)) ↔ (0 < (v 9 - v 10 - v 11 + v 12 + v 21 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1283 (v : Vars) : (S v 2 3 6 = S v 3 4 5) ↔ sem8419 v := by
  change ((v 14 + v 17 + v 21) = (v 19 + v 20 + v 23)) ↔ ¬ ((v 14 + v 17 - v 19 - v 20 + v 21 - v 23) < 0) ∧ ¬ (0 < (v 14 + v 17 - v 19 - v 20 + v 21 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1284 (v : Vars) : (S v 2 4 6 = S v 3 4 5) ↔ sem8421 v := by
  change ((v 15 + v 17 + v 24) = (v 19 + v 20 + v 23)) ↔ ¬ ((v 15 + v 17 - v 19 - v 20 - v 23 + v 24) < 0) ∧ ¬ (0 < (v 15 + v 17 - v 19 - v 20 - v 23 + v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1285 (v : Vars) : (S v 2 5 6 = S v 3 4 5) ↔ sem8423 v := by
  change ((v 16 + v 17 + v 26) = (v 19 + v 20 + v 23)) ↔ ¬ ((v 16 + v 17 - v 19 - v 20 - v 23 + v 26) < 0) ∧ ¬ (0 < (v 16 + v 17 - v 19 - v 20 - v 23 + v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1286 (v : Vars) : (S v 2 5 6 = S v 3 4 6) ↔ sem8425 v := by
  change ((v 16 + v 17 + v 26) = (v 19 + v 21 + v 24)) ↔ ¬ ((v 16 + v 17 - v 19 - v 21 - v 24 + v 26) < 0) ∧ ¬ (0 < (v 16 + v 17 - v 19 - v 21 - v 24 + v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
end E827Hard.M34293612544
