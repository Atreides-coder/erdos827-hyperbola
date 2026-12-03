module

public import Proof.E827UpperOrderGlobalRUPTypes

@[expose] public section

/-! Unit propagation, reconstructed from the LRAT hints. -/
namespace E827Upper.Ordinary.RUP
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option linter.unusedVariables false

private theorem r3384 (P : Nat → Prop)
    (c3008 : C3008 P)
    (c1023 : C1023 P)
    : C3384 P := by
  intro arg0 arg1
  have u0 : P 32 := Classical.byContradiction fun opp => c3008 opp
  exact c1023 arg0 u0 arg1

private theorem r3385 (P : Nat → Prop)
    (c3003 : C3003 P)
    (c1026 : C1026 P)
    : C3385 P := by
  intro arg0 arg1
  have u0 : P 28 := Classical.byContradiction fun opp => c3003 opp
  exact c1026 arg0 u0 arg1

private theorem r3387 (P : Nat → Prop)
    (c3000 : C3000 P)
    (c1029 : C1029 P)
    : C3387 P := by
  intro arg0 arg1
  have u0 : P 25 := Classical.byContradiction fun opp => c3000 opp
  exact c1029 arg0 u0 arg1

private theorem r3390 (P : Nat → Prop)
    (c3000 : C3000 P)
    (c1033 : C1033 P)
    : C3390 P := by
  intro arg0 arg1
  have u0 : P 25 := Classical.byContradiction fun opp => c3000 opp
  exact c1033 arg0 u0 arg1

private theorem r3391 (P : Nat → Prop)
    (c3000 : C3000 P)
    (c1034 : C1034 P)
    : C3391 P := by
  intro arg0 arg1
  have u0 : P 25 := Classical.byContradiction fun opp => c3000 opp
  exact c1034 arg0 u0 arg1

private theorem r3394 (P : Nat → Prop)
    (c3003 : C3003 P)
    (c1047 : C1047 P)
    : C3394 P := by
  intro arg0 arg1
  have u0 : P 28 := Classical.byContradiction fun opp => c3003 opp
  exact c1047 arg0 u0 arg1

private theorem r3395 (P : Nat → Prop)
    (c3000 : C3000 P)
    (c1059 : C1059 P)
    : C3395 P := by
  intro arg0 arg1
  have u0 : P 25 := Classical.byContradiction fun opp => c3000 opp
  exact c1059 arg0 u0 arg1

private theorem r3396 (P : Nat → Prop)
    (c3000 : C3000 P)
    (c1069 : C1069 P)
    : C3396 P := by
  intro arg0 arg1
  have u0 : P 25 := Classical.byContradiction fun opp => c3000 opp
  exact c1069 arg0 u0 arg1

private theorem r3397 (P : Nat → Prop)
    (c3009 : C3009 P)
    (c1089 : C1089 P)
    : C3397 P := by
  intro arg0 arg1
  have u0 : P 29 := Classical.byContradiction fun opp => c3009 opp
  exact c1089 arg0 arg1 u0

private theorem r3403 (P : Nat → Prop)
    (c3001 : C3001 P)
    (c1228 : C1228 P)
    : C3403 P := by
  intro arg0 arg1
  have u0 : P 18 := Classical.byContradiction fun opp => c3001 opp
  exact c1228 arg0 u0 arg1

private theorem r3408 (P : Nat → Prop)
    (c3001 : C3001 P)
    (c1243 : C1243 P)
    : C3408 P := by
  intro arg0 arg1
  have u0 : P 18 := Classical.byContradiction fun opp => c3001 opp
  exact c1243 arg0 u0 arg1

private theorem r3410 (P : Nat → Prop)
    (c3001 : C3001 P)
    (c1245 : C1245 P)
    : C3410 P := by
  intro arg0 arg1
  have u0 : P 18 := Classical.byContradiction fun opp => c3001 opp
  exact c1245 arg0 u0 arg1

private theorem r3411 (P : Nat → Prop)
    (c3001 : C3001 P)
    (c1251 : C1251 P)
    : C3411 P := by
  intro arg0 arg1
  have u0 : P 18 := Classical.byContradiction fun opp => c3001 opp
  exact c1251 arg0 u0 arg1

private theorem r3413 (P : Nat → Prop)
    (c3001 : C3001 P)
    (c1263 : C1263 P)
    : C3413 P := by
  intro arg0 arg1
  have u0 : P 18 := Classical.byContradiction fun opp => c3001 opp
  exact c1263 arg0 u0 arg1

private theorem r3414 (P : Nat → Prop)
    (c3001 : C3001 P)
    (c1264 : C1264 P)
    : C3414 P := by
  intro arg0 arg1
  have u0 : P 18 := Classical.byContradiction fun opp => c3001 opp
  exact c1264 arg0 u0 arg1

private theorem r3415 (P : Nat → Prop)
    (c2944 : C2944 P)
    (c1268 : C1268 P)
    : C3415 P := by
  intro arg0 arg1
  have u0 : P 34 := Classical.byContradiction fun opp => c2944 opp
  exact c1268 arg0 u0 arg1

private theorem r3419 (P : Nat → Prop)
    (c2944 : C2944 P)
    (c1282 : C1282 P)
    : C3419 P := by
  intro arg0 arg1
  have u0 : P 34 := Classical.byContradiction fun opp => c2944 opp
  exact c1282 arg0 u0 arg1

private theorem r3422 (P : Nat → Prop)
    (c2944 : C2944 P)
    (c1290 : C1290 P)
    : C3422 P := by
  intro arg0 arg1
  have u0 : P 34 := Classical.byContradiction fun opp => c2944 opp
  exact c1290 arg0 u0 arg1

private theorem r3424 (P : Nat → Prop)
    (c2999 : C2999 P)
    (c1293 : C1293 P)
    : C3424 P := by
  intro arg0 arg1
  have u0 : P 15 := Classical.byContradiction fun opp => c2999 opp
  exact c1293 arg0 arg1 u0

private theorem r3425 (P : Nat → Prop)
    (c3001 : C3001 P)
    (c1298 : C1298 P)
    : C3425 P := by
  intro arg0 arg1
  have u0 : P 18 := Classical.byContradiction fun opp => c3001 opp
  exact c1298 arg0 arg1 u0

private theorem r3426 (P : Nat → Prop)
    (c3001 : C3001 P)
    (c1303 : C1303 P)
    : C3426 P := by
  intro arg0 arg1
  have u0 : P 18 := Classical.byContradiction fun opp => c3001 opp
  exact c1303 arg0 arg1 u0

private theorem r3427 (P : Nat → Prop)
    (c2944 : C2944 P)
    (c1304 : C1304 P)
    : C3427 P := by
  intro arg0 arg1
  have u0 : P 34 := Classical.byContradiction fun opp => c2944 opp
  exact c1304 arg0 u0 arg1

private theorem r3430 (P : Nat → Prop)
    (c3001 : C3001 P)
    (c1313 : C1313 P)
    : C3430 P := by
  intro arg0 arg1
  have u0 : P 18 := Classical.byContradiction fun opp => c3001 opp
  exact c1313 arg0 u0 arg1

private theorem r3431 (P : Nat → Prop)
    (c3001 : C3001 P)
    (c1327 : C1327 P)
    : C3431 P := by
  intro arg0 arg1
  have u0 : P 18 := Classical.byContradiction fun opp => c3001 opp
  exact c1327 arg0 u0 arg1

private theorem r3432 (P : Nat → Prop)
    (c2999 : C2999 P)
    (c1333 : C1333 P)
    : C3432 P := by
  intro arg0 arg1
  have u0 : P 15 := Classical.byContradiction fun opp => c2999 opp
  exact c1333 arg0 arg1 u0

private theorem r3436 (P : Nat → Prop)
    (c2943 : C2943 P)
    (c1352 : C1352 P)
    : C3436 P := by
  intro arg0 arg1
  have u0 : P 33 := Classical.byContradiction fun opp => c2943 opp
  exact c1352 arg0 u0 arg1

private theorem r3437 (P : Nat → Prop)
    (c2999 : C2999 P)
    (c1353 : C1353 P)
    : C3437 P := by
  intro arg0 arg1
  have u0 : P 15 := Classical.byContradiction fun opp => c2999 opp
  exact c1353 arg0 u0 arg1

private theorem r3438 (P : Nat → Prop)
    (c2999 : C2999 P)
    (c1359 : C1359 P)
    : C3438 P := by
  intro arg0 arg1
  have u0 : P 15 := Classical.byContradiction fun opp => c2999 opp
  exact c1359 arg0 u0 arg1

private theorem r3439 (P : Nat → Prop)
    (c2999 : C2999 P)
    (c1366 : C1366 P)
    : C3439 P := by
  intro arg0 arg1
  have u0 : P 15 := Classical.byContradiction fun opp => c2999 opp
  exact c1366 arg0 u0 arg1

private theorem r3440 (P : Nat → Prop)
    (c2999 : C2999 P)
    (c1367 : C1367 P)
    : C3440 P := by
  intro arg0 arg1
  have u0 : P 15 := Classical.byContradiction fun opp => c2999 opp
  exact c1367 arg0 u0 arg1

private theorem r3441 (P : Nat → Prop)
    (c2943 : C2943 P)
    (c1372 : C1372 P)
    : C3441 P := by
  intro arg0 arg1
  have u0 : P 33 := Classical.byContradiction fun opp => c2943 opp
  exact c1372 arg0 u0 arg1

private theorem r3442 (P : Nat → Prop)
    (c3005 : C3005 P)
    (c1373 : C1373 P)
    : C3442 P := by
  intro arg0 arg1
  have u0 : P 19 := Classical.byContradiction fun opp => c3005 opp
  exact c1373 arg0 u0 arg1

theorem deriveD10 (P : Nat → Prop)
    (hB22 : B22 P)
    (hB23 : B23 P)
    (hB24 : B24 P)
    (hB27 : B27 P)
    (hB28 : B28 P)
    (hB29 : B29 P)
    (hB30 : B30 P)
    (hD1 : D1 P)
    (hD2 : D2 P)
    (hD3 : D3 P)
    : D10 P := by
  have c3384 := r3384 P hD3.c3008 hB22.c1023
  have c3385 := r3385 P hD2.c3003 hB22.c1026
  have c3387 := r3387 P hD2.c3000 hB22.c1029
  have c3390 := r3390 P hD2.c3000 hB22.c1033
  have c3391 := r3391 P hD2.c3000 hB22.c1034
  have c3394 := r3394 P hD2.c3003 hB23.c1047
  have c3395 := r3395 P hD2.c3000 hB23.c1059
  have c3396 := r3396 P hD2.c3000 hB23.c1069
  have c3397 := r3397 P hD3.c3009 hB24.c1089
  have c3403 := r3403 P hD2.c3001 hB27.c1228
  have c3408 := r3408 P hD2.c3001 hB27.c1243
  have c3410 := r3410 P hD2.c3001 hB27.c1245
  have c3411 := r3411 P hD2.c3001 hB27.c1251
  have c3413 := r3413 P hD2.c3001 hB28.c1263
  have c3414 := r3414 P hD2.c3001 hB28.c1264
  have c3415 := r3415 P hD1.c2944 hB28.c1268
  have c3419 := r3419 P hD1.c2944 hB28.c1282
  have c3422 := r3422 P hD1.c2944 hB28.c1290
  have c3424 := r3424 P hD2.c2999 hB28.c1293
  have c3425 := r3425 P hD2.c3001 hB28.c1298
  have c3426 := r3426 P hD2.c3001 hB28.c1303
  have c3427 := r3427 P hD1.c2944 hB28.c1304
  have c3430 := r3430 P hD2.c3001 hB29.c1313
  have c3431 := r3431 P hD2.c3001 hB29.c1327
  have c3432 := r3432 P hD2.c2999 hB29.c1333
  have c3436 := r3436 P hD1.c2943 hB30.c1352
  have c3437 := r3437 P hD2.c2999 hB30.c1353
  have c3438 := r3438 P hD2.c2999 hB30.c1359
  have c3439 := r3439 P hD2.c2999 hB30.c1366
  have c3440 := r3440 P hD2.c2999 hB30.c1367
  have c3441 := r3441 P hD1.c2943 hB30.c1372
  have c3442 := r3442 P hD3.c3005 hB30.c1373
  exact ⟨c3384, c3385, c3387, c3390, c3391, c3394, c3395, c3396, c3397, c3403, c3408, c3410, c3411, c3413, c3414, c3415, c3419, c3422, c3424, c3425, c3426, c3427, c3430, c3431, c3432, c3436, c3437, c3438, c3439, c3440, c3441, c3442⟩
end E827Upper.Ordinary.RUP
