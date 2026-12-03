module

public import Proof.E827UpperOrderGlobalRUPTypes

@[expose] public section

/-! Unit propagation, reconstructed from the LRAT hints. -/
namespace E827Upper.Ordinary.RUP
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option linter.unusedVariables false

private theorem r3443 (P : Nat → Prop)
    (c3005 : C3005 P)
    (c1377 : C1377 P)
    : C3443 P := by
  intro arg0 arg1
  have u0 : P 19 := Classical.byContradiction fun opp => c3005 opp
  exact c1377 arg0 arg1 u0

private theorem r3445 (P : Nat → Prop)
    (c2943 : C2943 P)
    (c1384 : C1384 P)
    : C3445 P := by
  intro arg0 arg1
  have u0 : P 33 := Classical.byContradiction fun opp => c2943 opp
  exact c1384 arg0 u0 arg1

private theorem r3446 (P : Nat → Prop)
    (c3005 : C3005 P)
    (c1385 : C1385 P)
    : C3446 P := by
  intro arg0 arg1
  have u0 : P 19 := Classical.byContradiction fun opp => c3005 opp
  exact c1385 arg0 u0 arg1

private theorem r3447 (P : Nat → Prop)
    (c3005 : C3005 P)
    (c1390 : C1390 P)
    : C3447 P := by
  intro arg0 arg1
  have u0 : P 19 := Classical.byContradiction fun opp => c3005 opp
  exact c1390 arg0 u0 arg1

private theorem r3448 (P : Nat → Prop)
    (c2943 : C2943 P)
    (c1393 : C1393 P)
    : C3448 P := by
  intro arg0 arg1
  have u0 : P 33 := Classical.byContradiction fun opp => c2943 opp
  exact c1393 arg0 u0 arg1

private theorem r3449 (P : Nat → Prop)
    (c2999 : C2999 P)
    (c1394 : C1394 P)
    : C3449 P := by
  intro arg0 arg1
  have u0 : P 15 := Classical.byContradiction fun opp => c2999 opp
  exact c1394 arg0 u0 arg1

private theorem r3452 (P : Nat → Prop)
    (c2943 : C2943 P)
    (c1406 : C1406 P)
    : C3452 P := by
  intro arg0 arg1
  have u0 : P 33 := Classical.byContradiction fun opp => c2943 opp
  exact c1406 arg0 u0 arg1

private theorem r3453 (P : Nat → Prop)
    (c2999 : C2999 P)
    (c1407 : C1407 P)
    : C3453 P := by
  intro arg0 arg1
  have u0 : P 15 := Classical.byContradiction fun opp => c2999 opp
  exact c1407 arg0 u0 arg1

private theorem r3454 (P : Nat → Prop)
    (c2999 : C2999 P)
    (c1412 : C1412 P)
    : C3454 P := by
  intro arg0 arg1
  have u0 : P 15 := Classical.byContradiction fun opp => c2999 opp
  exact c1412 arg0 u0 arg1

private theorem r3455 (P : Nat → Prop)
    (c2999 : C2999 P)
    (c1416 : C1416 P)
    : C3455 P := by
  intro arg0 arg1
  have u0 : P 15 := Classical.byContradiction fun opp => c2999 opp
  exact c1416 arg0 u0 arg1

private theorem r3457 (P : Nat → Prop)
    (c2999 : C2999 P)
    (c1425 : C1425 P)
    : C3457 P := by
  intro arg0 arg1
  have u0 : P 15 := Classical.byContradiction fun opp => c2999 opp
  exact c1425 arg0 u0 arg1

private theorem r3458 (P : Nat → Prop)
    (c2999 : C2999 P)
    (c1430 : C1430 P)
    : C3458 P := by
  intro arg0 arg1
  have u0 : P 15 := Classical.byContradiction fun opp => c2999 opp
  exact c1430 arg0 u0 arg1

private theorem r3459 (P : Nat → Prop)
    (c3005 : C3005 P)
    (c1432 : C1432 P)
    : C3459 P := by
  intro arg0 arg1
  have u0 : P 19 := Classical.byContradiction fun opp => c3005 opp
  exact c1432 arg0 arg1 u0

private theorem r3460 (P : Nat → Prop)
    (c3005 : C3005 P)
    (c1434 : C1434 P)
    : C3460 P := by
  intro arg0 arg1
  have u0 : P 19 := Classical.byContradiction fun opp => c3005 opp
  exact c1434 arg0 arg1 u0

private theorem r3461 (P : Nat → Prop)
    (c3008 : C3008 P)
    (c1438 : C1438 P)
    : C3461 P := by
  intro arg0 arg1
  have u0 : P 32 := Classical.byContradiction fun opp => c3008 opp
  exact c1438 arg0 u0 arg1

private theorem r3462 (P : Nat → Prop)
    (c3001 : C3001 P)
    (c1440 : C1440 P)
    : C3462 P := by
  intro arg0 arg1
  have u0 : P 18 := Classical.byContradiction fun opp => c3001 opp
  exact c1440 arg0 u0 arg1

private theorem r3463 (P : Nat → Prop)
    (c2999 : C2999 P)
    (c1443 : C1443 P)
    : C3463 P := by
  intro arg0 arg1
  have u0 : P 15 := Classical.byContradiction fun opp => c2999 opp
  exact c1443 arg0 u0 arg1

private theorem r3464 (P : Nat → Prop)
    (c3005 : C3005 P)
    (c1444 : C1444 P)
    : C3464 P := by
  intro arg0 arg1
  have u0 : P 19 := Classical.byContradiction fun opp => c3005 opp
  exact c1444 arg0 arg1 u0

private theorem r3466 (P : Nat → Prop)
    (c2999 : C2999 P)
    (c1448 : C1448 P)
    : C3466 P := by
  intro arg0 arg1
  have u0 : P 15 := Classical.byContradiction fun opp => c2999 opp
  exact c1448 arg0 u0 arg1

private theorem r3469 (P : Nat → Prop)
    (c3001 : C3001 P)
    (c1458 : C1458 P)
    : C3469 P := by
  intro arg0 arg1
  have u0 : P 18 := Classical.byContradiction fun opp => c3001 opp
  exact c1458 arg0 u0 arg1

private theorem r3473 (P : Nat → Prop)
    (c2999 : C2999 P)
    (c1469 : C1469 P)
    : C3473 P := by
  intro arg0 arg1
  have u0 : P 15 := Classical.byContradiction fun opp => c2999 opp
  exact c1469 arg0 u0 arg1

private theorem r3475 (P : Nat → Prop)
    (c2999 : C2999 P)
    (c1481 : C1481 P)
    : C3475 P := by
  intro arg0 arg1
  have u0 : P 15 := Classical.byContradiction fun opp => c2999 opp
  exact c1481 arg0 u0 arg1

private theorem r3476 (P : Nat → Prop)
    (c3005 : C3005 P)
    (c1492 : C1492 P)
    : C3476 P := by
  intro arg0 arg1
  have u0 : P 19 := Classical.byContradiction fun opp => c3005 opp
  exact c1492 arg0 arg1 u0

private theorem r3481 (P : Nat → Prop)
    (c2999 : C2999 P)
    (c1544 : C1544 P)
    : C3481 P := by
  intro arg0 arg1
  have u0 : P 15 := Classical.byContradiction fun opp => c2999 opp
  exact c1544 arg0 arg1 u0

private theorem r3482 (P : Nat → Prop)
    (c3008 : C3008 P)
    (c1561 : C1561 P)
    : C3482 P := by
  intro arg0 arg1
  have u0 : P 32 := Classical.byContradiction fun opp => c3008 opp
  exact c1561 arg0 u0 arg1

private theorem r3496 (P : Nat → Prop)
    (c3005 : C3005 P)
    (c1689 : C1689 P)
    : C3496 P := by
  intro arg0 arg1
  have u0 : P 19 := Classical.byContradiction fun opp => c3005 opp
  exact c1689 arg0 u0 arg1

private theorem r3504 (P : Nat → Prop)
    (c3005 : C3005 P)
    (c1702 : C1702 P)
    : C3504 P := by
  intro arg0 arg1
  have u0 : P 19 := Classical.byContradiction fun opp => c3005 opp
  exact c1702 arg0 u0 arg1

private theorem r3552 (P : Nat → Prop)
    (c3005 : C3005 P)
    (c1839 : C1839 P)
    : C3552 P := by
  intro arg0 arg1
  have u0 : P 19 := Classical.byContradiction fun opp => c3005 opp
  exact c1839 arg0 arg1 u0

private theorem r3553 (P : Nat → Prop)
    (c3005 : C3005 P)
    (c1840 : C1840 P)
    : C3553 P := by
  intro arg0 arg1
  have u0 : P 19 := Classical.byContradiction fun opp => c3005 opp
  exact c1840 arg0 arg1 u0

private theorem r3556 (P : Nat → Prop)
    (c3009 : C3009 P)
    (c1850 : C1850 P)
    : C3556 P := by
  intro arg0 arg1
  have u0 : P 29 := Classical.byContradiction fun opp => c3009 opp
  exact c1850 arg0 arg1 u0

private theorem r3561 (P : Nat → Prop)
    (c2944 : C2944 P)
    (c1874 : C1874 P)
    : C3561 P := by
  intro arg0 arg1
  have u0 : P 34 := Classical.byContradiction fun opp => c2944 opp
  exact c1874 arg0 arg1 u0

private theorem r3569 (P : Nat → Prop)
    (c2999 : C2999 P)
    (c1993 : C1993 P)
    : C3569 P := by
  intro arg0 arg1
  have u0 : P 15 := Classical.byContradiction fun opp => c2999 opp
  exact c1993 arg0 u0 arg1

theorem deriveD11 (P : Nat → Prop)
    (hB30 : B30 P)
    (hB31 : B31 P)
    (hB32 : B32 P)
    (hB33 : B33 P)
    (hB34 : B34 P)
    (hB37 : B37 P)
    (hB40 : B40 P)
    (hB41 : B41 P)
    (hB44 : B44 P)
    (hD1 : D1 P)
    (hD2 : D2 P)
    (hD3 : D3 P)
    : D11 P := by
  have c3443 := r3443 P hD3.c3005 hB30.c1377
  have c3445 := r3445 P hD1.c2943 hB30.c1384
  have c3446 := r3446 P hD3.c3005 hB30.c1385
  have c3447 := r3447 P hD3.c3005 hB30.c1390
  have c3448 := r3448 P hD1.c2943 hB30.c1393
  have c3449 := r3449 P hD2.c2999 hB30.c1394
  have c3452 := r3452 P hD1.c2943 hB31.c1406
  have c3453 := r3453 P hD2.c2999 hB31.c1407
  have c3454 := r3454 P hD2.c2999 hB31.c1412
  have c3455 := r3455 P hD2.c2999 hB31.c1416
  have c3457 := r3457 P hD2.c2999 hB31.c1425
  have c3458 := r3458 P hD2.c2999 hB31.c1430
  have c3459 := r3459 P hD3.c3005 hB31.c1432
  have c3460 := r3460 P hD3.c3005 hB31.c1434
  have c3461 := r3461 P hD3.c3008 hB31.c1438
  have c3462 := r3462 P hD2.c3001 hB31.c1440
  have c3463 := r3463 P hD2.c2999 hB32.c1443
  have c3464 := r3464 P hD3.c3005 hB32.c1444
  have c3466 := r3466 P hD2.c2999 hB32.c1448
  have c3469 := r3469 P hD2.c3001 hB32.c1458
  have c3473 := r3473 P hD2.c2999 hB32.c1469
  have c3475 := r3475 P hD2.c2999 hB32.c1481
  have c3476 := r3476 P hD3.c3005 hB33.c1492
  have c3481 := r3481 P hD2.c2999 hB34.c1544
  have c3482 := r3482 P hD3.c3008 hB34.c1561
  have c3496 := r3496 P hD3.c3005 hB37.c1689
  have c3504 := r3504 P hD3.c3005 hB37.c1702
  have c3552 := r3552 P hD3.c3005 hB40.c1839
  have c3553 := r3553 P hD3.c3005 hB40.c1840
  have c3556 := r3556 P hD3.c3009 hB41.c1850
  have c3561 := r3561 P hD1.c2944 hB41.c1874
  have c3569 := r3569 P hD2.c2999 hB44.c1993
  exact ⟨c3443, c3445, c3446, c3447, c3448, c3449, c3452, c3453, c3454, c3455, c3457, c3458, c3459, c3460, c3461, c3462, c3463, c3464, c3466, c3469, c3473, c3475, c3476, c3481, c3482, c3496, c3504, c3552, c3553, c3556, c3561, c3569⟩
end E827Upper.Ordinary.RUP
