module

public import Proof.E827UpperOrderGlobalRUPTypes

@[expose] public section

/-! Unit propagation, reconstructed from the LRAT hints. -/
namespace E827Upper.Ordinary.RUP
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option linter.unusedVariables false

private theorem r3801 (P : Nat → Prop)
    (c3798 : C3798 P)
    (c2 : C2 P)
    : C3801 P := by
  intro arg0
  have u0 : ¬ P 4 := fun opp => c3798 opp
  exact c2 arg0 u0

private theorem r3802 (P : Nat → Prop)
    (c3798 : C3798 P)
    (c3801 : C3801 P)
    (c2383 : C2383 P)
    : C3802 P := by
  intro arg0
  have u0 : ¬ P 4 := fun opp => c3798 opp
  have u1 : ¬ P 1 := fun opp => c3801 opp
  exact c2383 arg0 u1 u0

private theorem r3803 (P : Nat → Prop)
    (c3798 : C3798 P)
    (c3801 : C3801 P)
    (c2391 : C2391 P)
    : C3803 P := by
  intro arg0
  have u0 : ¬ P 4 := fun opp => c3798 opp
  have u1 : ¬ P 1 := fun opp => c3801 opp
  exact c2391 arg0 u1 u0

private theorem r3804 (P : Nat → Prop)
    (c3801 : C3801 P)
    (c1 : C1 P)
    : C3804 P := by
  intro arg0
  have u0 : ¬ P 1 := fun opp => c3801 opp
  exact c1 arg0 u0

private theorem r3805 (P : Nat → Prop)
    (c3801 : C3801 P)
    (c3797 : C3797 P)
    (c2357 : C2357 P)
    : C3805 P := by
  intro arg0
  have u0 : ¬ P 1 := fun opp => c3801 opp
  have u1 : ¬ P 10 := fun opp => c3797 opp
  exact c2357 arg0 u0 u1

private theorem r3806 (P : Nat → Prop)
    (c3801 : C3801 P)
    (c3797 : C3797 P)
    (c2375 : C2375 P)
    : C3806 P := by
  intro arg0
  have u0 : ¬ P 1 := fun opp => c3801 opp
  have u1 : ¬ P 10 := fun opp => c3797 opp
  exact c2375 arg0 u0 u1

private theorem r3807 (P : Nat → Prop)
    (c3804 : C3804 P)
    (c3797 : C3797 P)
    (c2367 : C2367 P)
    : C3807 P := by
  intro arg0
  have u0 : ¬ P 0 := fun opp => c3804 opp
  have u1 : ¬ P 10 := fun opp => c3797 opp
  exact c2367 arg0 u0 u1

private theorem r3808 (P : Nat → Prop)
    (c3804 : C3804 P)
    (c3797 : C3797 P)
    (c2377 : C2377 P)
    : C3808 P := by
  intro arg0
  have u0 : ¬ P 0 := fun opp => c3804 opp
  have u1 : ¬ P 10 := fun opp => c3797 opp
  exact c2377 arg0 u0 u1

private theorem r3809 (P : Nat → Prop)
    (c3804 : C3804 P)
    (c3798 : C3798 P)
    (c2385 : C2385 P)
    : C3809 P := by
  intro arg0
  have u0 : ¬ P 0 := fun opp => c3804 opp
  have u1 : ¬ P 4 := fun opp => c3798 opp
  exact c2385 arg0 u0 u1

private theorem r3810 (P : Nat → Prop)
    (c3804 : C3804 P)
    (c3798 : C3798 P)
    (c2393 : C2393 P)
    : C3810 P := by
  intro arg0
  have u0 : ¬ P 0 := fun opp => c3804 opp
  have u1 : ¬ P 4 := fun opp => c3798 opp
  exact c2393 arg0 u0 u1

private theorem r3811 (P : Nat → Prop)
    (c3797 : C3797 P)
    (c773 : C773 P)
    (c774 : C774 P)
    (c1488 : C1488 P)
    (c27 : C27 P)
    (c1491 : C1491 P)
    (c1642 : C1642 P)
    (c1668 : C1668 P)
    (c1599 : C1599 P)
    (c1590 : C1590 P)
    (c1596 : C1596 P)
    (c1597 : C1597 P)
    (c1583 : C1583 P)
    (c1619 : C1619 P)
    (c1606 : C1606 P)
    (c1616 : C1616 P)
    (c1617 : C1617 P)
    (c1627 : C1627 P)
    (c1640 : C1640 P)
    (c1650 : C1650 P)
    (c1666 : C1666 P)
    (c1581 : C1581 P)
    (c371 : C371 P)
    : C3811 P := by
  intro arg0 arg1 arg2 arg3
  have u0 : ¬ P 10 := fun opp => c3797 opp
  have u1 : ¬ P 254 := fun opp => c773 arg0 opp
  have u2 : ¬ P 253 := fun opp => c774 arg0 opp
  have u3 : P 13 := Classical.byContradiction fun opp => c1488 arg0 arg2 opp
  have u4 : P 16 := Classical.byContradiction fun opp => c27 u3 opp
  have u5 : P 11 := Classical.byContradiction fun opp => c1491 arg0 u3 opp
  have u6 : ¬ P 239 := fun opp => c1642 opp u3 u5
  have u7 : ¬ P 235 := fun opp => c1668 opp u3 u5
  have u8 : ¬ P 247 := fun opp => c1599 opp u4 u3
  have u9 : ¬ P 250 := fun opp => c1590 opp u3 u0
  have u10 : ¬ P 249 := fun opp => c1596 opp u3 u0
  have u11 : ¬ P 248 := fun opp => c1597 opp u3 u0
  have u12 : ¬ P 251 := fun opp => c1583 opp u4 u5
  have u13 : ¬ P 243 := fun opp => c1619 opp u4 u5
  have u14 : ¬ P 246 := fun opp => c1606 opp u5 u0
  have u15 : ¬ P 245 := fun opp => c1616 opp u5 u0
  have u16 : ¬ P 244 := fun opp => c1617 opp u5 u0
  have u17 : ¬ P 242 := fun opp => c1627 opp u5 u0
  have u18 : ¬ P 240 := fun opp => c1640 opp u5 u0
  have u19 : ¬ P 238 := fun opp => c1650 opp u5 u0
  have u20 : ¬ P 236 := fun opp => c1666 opp u5 u0
  have u21 : ¬ P 252 := fun opp => c1581 opp arg2 u5
  exact c371 u7 u20 arg3 u19 u6 u18 arg1 u17 u13 u16 u15 u14 u8 u11 u10 u9 u12 u21 u2 u1

private theorem r3813 (P : Nat → Prop)
    (c3475 : C3475 P)
    (c3473 : C3473 P)
    (c3469 : C3469 P)
    (c3462 : C3462 P)
    (c3461 : C3461 P)
    (c3464 : C3464 P)
    (c3460 : C3460 P)
    (c3459 : C3459 P)
    (c3463 : C3463 P)
    (c3466 : C3466 P)
    (c1453 : C1453 P)
    (c1455 : C1455 P)
    (c1456 : C1456 P)
    (c1462 : C1462 P)
    (c1466 : C1466 P)
    (c1467 : C1467 P)
    (c1473 : C1473 P)
    (c1478 : C1478 P)
    (c1479 : C1479 P)
    (c3233 : C3233 P)
    : C3813 P := by
  intro arg0 arg1 arg2
  have u0 : ¬ P 275 := fun opp => c3475 opp arg1
  have u1 : ¬ P 279 := fun opp => c3473 opp arg1
  have u2 : ¬ P 283 := fun opp => c3469 opp arg1
  have u3 : ¬ P 291 := fun opp => c3462 opp arg1
  have u4 : ¬ P 292 := fun opp => c3461 opp arg1
  have u5 : ¬ P 289 := fun opp => c3464 opp arg2
  have u6 : ¬ P 293 := fun opp => c3460 opp arg2
  have u7 : ¬ P 294 := fun opp => c3459 opp arg2
  have u8 : ¬ P 290 := fun opp => c3463 opp arg0
  have u9 : ¬ P 288 := fun opp => c3466 opp arg0
  have u10 : ¬ P 286 := fun opp => c1453 opp arg1 arg0
  have u11 : ¬ P 285 := fun opp => c1455 opp arg1 arg0
  have u12 : ¬ P 284 := fun opp => c1456 opp arg1 arg0
  have u13 : ¬ P 282 := fun opp => c1462 opp arg1 arg0
  have u14 : ¬ P 281 := fun opp => c1466 opp arg1 arg0
  have u15 : ¬ P 280 := fun opp => c1467 opp arg1 arg0
  have u16 : ¬ P 278 := fun opp => c1473 opp arg1 arg0
  have u17 : ¬ P 277 := fun opp => c1478 opp arg1 arg0
  have u18 : ¬ P 276 := fun opp => c1479 opp arg1 arg0
  exact c3233 u5 u17 u8 u11 u1 u15 u0 u18 u13 u14 u16 u4 u3 u2 u6 u12 u10 u9 u7

private theorem r3814 (P : Nat → Prop)
    (c3797 : C3797 P)
    (c3476 : C3476 P)
    (c776 : C776 P)
    (c775 : C775 P)
    (c22 : C22 P)
    (c1640 : C1640 P)
    (c1666 : C1666 P)
    (c27 : C27 P)
    (c1668 : C1668 P)
    (c1642 : C1642 P)
    (c1627 : C1627 P)
    (c1590 : C1590 P)
    (c1606 : C1606 P)
    (c1619 : C1619 P)
    (c1617 : C1617 P)
    (c1599 : C1599 P)
    (c1597 : C1597 P)
    (c1583 : C1583 P)
    (c1581 : C1581 P)
    (c1650 : C1650 P)
    (c371 : C371 P)
    (c1616 : C1616 P)
    : C3814 P := by
  intro arg0 arg1 arg2 arg3 arg4
  have u0 : ¬ P 10 := fun opp => c3797 opp
  have u1 : ¬ P 249 := fun opp => c3476 arg1 opp
  have u2 : ¬ P 253 := fun opp => c776 arg1 opp
  have u3 : ¬ P 254 := fun opp => c775 arg1 opp
  have u4 : P 13 := Classical.byContradiction fun opp => c22 arg0 opp
  have u5 : ¬ P 240 := fun opp => c1640 opp arg0 u0
  have u6 : ¬ P 236 := fun opp => c1666 opp arg0 u0
  have u7 : P 16 := Classical.byContradiction fun opp => c27 u4 opp
  have u8 : ¬ P 235 := fun opp => c1668 opp u4 arg0
  have u9 : ¬ P 239 := fun opp => c1642 opp u4 arg0
  have u10 : ¬ P 242 := fun opp => c1627 opp arg0 u0
  have u11 : ¬ P 250 := fun opp => c1590 opp u4 u0
  have u12 : ¬ P 246 := fun opp => c1606 opp arg0 u0
  have u13 : ¬ P 243 := fun opp => c1619 opp u7 arg0
  have u14 : ¬ P 244 := fun opp => c1617 opp arg0 u0
  have u15 : ¬ P 247 := fun opp => c1599 opp u7 u4
  have u16 : ¬ P 248 := fun opp => c1597 opp u4 u0
  have u17 : ¬ P 251 := fun opp => c1583 opp u7 arg0
  have u18 : ¬ P 252 := fun opp => c1581 opp arg3 arg0
  have u19 : ¬ P 238 := fun opp => c1650 opp arg0 u0
  have u20 : P 245 := Classical.byContradiction fun opp => c371 u8 u6 arg4 u19 u9 u5 arg2 u10 u13 u14 opp u12 u15 u16 u1 u11 u17 u18 u2 u3
  exact c1616 u20 arg0 u0

private theorem r3816 (P : Nat → Prop)
    (c3797 : C3797 P)
    (c3798 : C3798 P)
    (c3801 : C3801 P)
    (c3804 : C3804 P)
    (c43 : C43 P)
    (c11 : C11 P)
    (c5 : C5 P)
    (c16 : C16 P)
    (c30 : C30 P)
    (c29 : C29 P)
    (c17 : C17 P)
    (c50 : C50 P)
    (c57 : C57 P)
    (c51 : C51 P)
    (c27 : C27 P)
    (c3032 : C3032 P)
    : C3816 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5 arg6 arg7 arg8 arg9
  have u0 : ¬ P 10 := fun opp => c3797 opp
  have u1 : ¬ P 4 := fun opp => c3798 opp
  have u2 : ¬ P 1 := fun opp => c3801 opp
  have u3 : ¬ P 0 := fun opp => c3804 opp
  have u4 : ¬ P 21 := fun opp => c43 opp arg1
  have u5 : ¬ P 5 := fun opp => c11 opp arg6
  have u6 : ¬ P 2 := fun opp => c5 opp arg7
  have u7 : P 14 := Classical.byContradiction fun opp => c16 arg8 opp
  have u8 : P 17 := Classical.byContradiction fun opp => c30 u7 opp
  have u9 : P 24 := Classical.byContradiction fun opp => c29 u7 opp
  have u10 : P 9 := Classical.byContradiction fun opp => c17 arg8 opp
  have u11 : P 30 := Classical.byContradiction fun opp => c50 arg9 opp
  have u12 : P 31 := Classical.byContradiction fun opp => c57 u11 opp
  have u13 : P 27 := Classical.byContradiction fun opp => c51 arg9 opp
  have u14 : P 16 := Classical.byContradiction fun opp => c27 arg0 opp
  exact c3032 arg0 u14 u3 u2 u6 arg7 u1 u5 arg8 u10 u0 arg3 arg2 arg6 u7 u12 u8 arg5 u4 arg1 arg4 u9 arg9 u13 u11

private theorem r3822 (P : Nat → Prop)
    (c3797 : C3797 P)
    (c1638 : C1638 P)
    (c1639 : C1639 P)
    : C3822 P := by
  intro arg0 arg1
  have u0 : ¬ P 10 := fun opp => c3797 opp
  have u1 : P 11 := Classical.byContradiction fun opp => c1638 arg0 arg1 opp
  exact c1639 arg0 u1 u0

private theorem r3824 (P : Nat → Prop)
    (c3797 : C3797 P)
    (c25 : C25 P)
    (c1542 : C1542 P)
    (c1565 : C1565 P)
    (c1523 : C1523 P)
    (c1528 : C1528 P)
    (c1529 : C1529 P)
    (c1535 : C1535 P)
    (c1540 : C1540 P)
    (c1551 : C1551 P)
    (c1563 : C1563 P)
    (c1503 : C1503 P)
    (c3813 : C3813 P)
    (c30 : C30 P)
    (c1519 : C1519 P)
    (c1516 : C1516 P)
    (c1517 : C1517 P)
    (c1510 : C1510 P)
    (c1505 : C1505 P)
    (c1531 : C1531 P)
    (c402 : C402 P)
    : C3824 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5
  have u0 : ¬ P 10 := fun opp => c3797 opp
  have u1 : P 14 := Classical.byContradiction fun opp => c25 arg0 opp
  have u2 : ¬ P 259 := fun opp => c1542 opp u1 arg0
  have u3 : ¬ P 255 := fun opp => c1565 opp u1 arg0
  have u4 : ¬ P 266 := fun opp => c1523 opp arg0 u0
  have u5 : ¬ P 265 := fun opp => c1528 opp arg0 u0
  have u6 : ¬ P 264 := fun opp => c1529 opp arg0 u0
  have u7 : ¬ P 262 := fun opp => c1535 opp arg0 u0
  have u8 : ¬ P 260 := fun opp => c1540 opp arg0 u0
  have u9 : ¬ P 258 := fun opp => c1551 opp arg0 u0
  have u10 : ¬ P 256 := fun opp => c1563 opp arg0 u0
  have u11 : ¬ P 272 := fun opp => c1503 opp arg4 arg0
  have u12 : ¬ P 273 := fun opp => c3813 arg2 arg0 opp
  have u13 : P 17 := Classical.byContradiction fun opp => c30 u1 opp
  have u14 : ¬ P 267 := fun opp => c1519 opp u13 u1
  have u15 : ¬ P 269 := fun opp => c1516 opp u1 u0
  have u16 : ¬ P 268 := fun opp => c1517 opp u1 u0
  have u17 : ¬ P 270 := fun opp => c1510 opp u1 u0
  have u18 : ¬ P 271 := fun opp => c1505 opp u13 arg0
  have u19 : ¬ P 263 := fun opp => c1531 opp u13 arg0
  exact c402 u3 u10 arg5 u9 u2 u8 arg1 u7 u19 u6 u5 u4 u14 u16 u15 u17 u18 u11 u12 arg3

private theorem r3828 (P : Nat → Prop)
    (c3801 : C3801 P)
    (c3804 : C3804 P)
    (c3797 : C3797 P)
    (c3798 : C3798 P)
    (c50 : C50 P)
    (c1340 : C1340 P)
    (c3436 : C3436 P)
    (c3455 : C3455 P)
    (c3438 : C3438 P)
    (c3457 : C3457 P)
    (c3442 : C3442 P)
    (c3453 : C3453 P)
    (c1388 : C1388 P)
    (c3440 : C3440 P)
    (c3454 : C3454 P)
    (c1427 : C1427 P)
    (c3458 : C3458 P)
    (c1410 : C1410 P)
    (c3447 : C3447 P)
    (c3446 : C3446 P)
    (c3449 : C3449 P)
    (c3439 : C3439 P)
    (c3248 : C3248 P)
    (c769 : C769 P)
    (c2183 : C2183 P)
    (c2173 : C2173 P)
    (c9 : C9 P)
    (c4 : C4 P)
    (c2182 : C2182 P)
    (c2159 : C2159 P)
    (c15 : C15 P)
    (c2172 : C2172 P)
    (c2156 : C2156 P)
    (c29 : C29 P)
    (c2199 : C2199 P)
    (c2191 : C2191 P)
    (c1938 : C1938 P)
    (c1933 : C1933 P)
    (c1922 : C1922 P)
    (c1915 : C1915 P)
    (c12 : C12 P)
    (c6 : C6 P)
    (c1966 : C1966 P)
    (c1963 : C1963 P)
    (c1954 : C1954 P)
    (c1949 : C1949 P)
    (c57 : C57 P)
    (c51 : C51 P)
    (c43 : C43 P)
    (c3020 : C3020 P)
    (c41 : C41 P)
    (c959 : C959 P)
    (c1350 : C1350 P)
    (c3769 : C3769 P)
    (c2963 : C2963 P)
    (c3338 : C3338 P)
    (c1973 : C1973 P)
    (c2961 : C2961 P)
    : C3828 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5 arg6 arg7 arg8 arg9 arg10
  have u0 : ¬ P 1 := fun opp => c3801 opp
  have u1 : ¬ P 0 := fun opp => c3804 opp
  have u2 : ¬ P 10 := fun opp => c3797 opp
  have u3 : ¬ P 4 := fun opp => c3798 opp
  have u4 : P 30 := Classical.byContradiction fun opp => c50 arg9 opp
  have u5 : ¬ P 314 := fun opp => c1340 opp u4 arg6
  have u6 : ¬ P 312 := fun opp => c3436 opp arg2
  have u7 : ¬ P 298 := fun opp => c3455 opp arg1
  have u8 : ¬ P 310 := fun opp => c3438 opp arg1
  have u9 : ¬ P 297 := fun opp => c3457 opp arg1
  have u10 : ¬ P 306 := fun opp => c3442 opp arg1
  have u11 : ¬ P 301 := fun opp => c3453 opp arg1
  have u12 : ¬ P 304 := fun opp => c1388 opp arg2 arg1
  have u13 : ¬ P 308 := fun opp => c3440 opp arg1
  have u14 : ¬ P 299 := fun opp => c3454 opp arg2
  have u15 : ¬ P 296 := fun opp => c1427 opp arg2 arg1
  have u16 : ¬ P 295 := fun opp => c3458 opp arg2
  have u17 : ¬ P 300 := fun opp => c1410 opp arg2 arg1
  have u18 : ¬ P 303 := fun opp => c3447 opp arg2
  have u19 : ¬ P 305 := fun opp => c3446 opp arg1
  have u20 : ¬ P 302 := fun opp => c3449 opp arg1
  have u21 : ¬ P 309 := fun opp => c3439 opp arg1
  have u22 : P 313 := Classical.byContradiction fun opp => c3248 opp u11 u20 u21 u18 u17 u16 u15 u14 u13 u12 u19 u10 u9 u8 u7 u6 u5
  have u23 : ¬ P 102 := fun opp => c769 u22 opp
  have u24 : ¬ P 103 := fun opp => c2183 opp u0 arg1
  have u25 : ¬ P 107 := fun opp => c2173 opp u0 arg1
  have u26 : ¬ P 5 := fun opp => c9 opp arg6
  have u27 : ¬ P 2 := fun opp => c4 opp u26
  have u28 : ¬ P 104 := fun opp => c2182 opp u27 arg1
  have u29 : ¬ P 111 := fun opp => c2159 opp u27 arg1
  have u30 : ¬ P 7 := fun opp => c15 opp arg4
  have u31 : ¬ P 108 := fun opp => c2172 opp u30 arg1
  have u32 : ¬ P 112 := fun opp => c2156 opp u30 arg1
  have u33 : P 24 := Classical.byContradiction fun opp => c29 arg2 opp
  have u34 : ¬ P 95 := fun opp => c2199 opp u0 u30
  have u35 : ¬ P 99 := fun opp => c2191 opp u0 u30
  have u36 : ¬ P 169 := fun opp => c1938 opp arg9 u30
  have u37 : ¬ P 170 := fun opp => c1933 opp arg9 u30
  have u38 : ¬ P 173 := fun opp => c1922 opp arg9 u30
  have u39 : ¬ P 174 := fun opp => c1915 opp arg9 u30
  have u40 : ¬ P 6 := fun opp => c12 opp arg5
  have u41 : ¬ P 3 := fun opp => c6 opp u40
  have u42 : ¬ P 161 := fun opp => c1966 opp arg9 u26
  have u43 : ¬ P 162 := fun opp => c1963 opp arg9 u26
  have u44 : ¬ P 165 := fun opp => c1954 opp arg9 u26
  have u45 : ¬ P 166 := fun opp => c1949 opp arg9 u26
  have u46 : P 31 := Classical.byContradiction fun opp => c57 u4 opp
  have u47 : P 27 := Classical.byContradiction fun opp => c51 arg9 opp
  have u48 : ¬ P 21 := fun opp => c43 opp arg0
  have u49 : P 9 := Classical.byContradiction fun opp => c3020 u47 u23 u48 arg0 opp
  have u50 : ¬ P 20 := fun opp => c41 opp u48
  have u51 : ¬ P 414 := fun opp => c959 opp u4 u48
  have u52 : ¬ P 97 := fun opp => c1350 u22 opp u49
  have u53 : P 23 := Classical.byContradiction fun opp => c3769 arg8 arg7 opp u51 u33
  have u54 : P 98 := Classical.byContradiction fun opp => c2963 u53 u34 u35 u28 u29 u24 u25 u31 u32 u30 u27 u23 u52 opp
  have u55 : ¬ P 16 := fun opp => c3338 arg5 arg1 u1 u0 u27 u41 u3 u26 u40 u30 u2 arg6 opp arg0 u49 u4 arg3 u50 u48 arg2 arg4 u33 arg9 u47 u53 u46
  have u56 : ¬ P 158 := fun opp => c1973 opp u54 u2
  exact c2961 u55 arg10 u43 u36 u37 u38 u39 u30 u42 u44 u45 u26 u56 u3

private theorem r3831 (P : Nat → Prop)
    (c43 : C43 P)
    (c41 : C41 P)
    (c2137 : C2137 P)
    (c3769 : C3769 P)
    (c2186 : C2186 P)
    (c3020 : C3020 P)
    (c3025 : C3025 P)
    : C3831 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5 arg6 arg7 arg8 arg9
  have u0 : ¬ P 21 := fun opp => c43 opp arg3
  have u1 : ¬ P 20 := fun opp => c41 opp u0
  have u2 : ¬ P 117 := fun opp => c2137 opp arg9 u1
  have u3 : P 23 := Classical.byContradiction fun opp => c3769 arg8 arg7 opp arg2 arg0
  have u4 : ¬ P 102 := fun opp => c2186 opp u3 arg6
  have u5 : P 9 := Classical.byContradiction fun opp => c3020 arg9 u4 u0 arg3 opp
  exact c3025 arg0 arg4 arg1 arg2 u2 u4 arg5 u5

private theorem r3834 (P : Nat → Prop)
    (c3804 : C3804 P)
    (c3801 : C3801 P)
    (c3798 : C3798 P)
    (c3797 : C3797 P)
    (c3337 : C3337 P)
    (c28 : C28 P)
    : C3834 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5 arg6 arg7 arg8 arg9 arg10 arg11 arg12 arg13 arg14 arg15 arg16 arg17 arg18 arg19
  have u0 : ¬ P 0 := fun opp => c3804 opp
  have u1 : ¬ P 1 := fun opp => c3801 opp
  have u2 : ¬ P 4 := fun opp => c3798 opp
  have u3 : ¬ P 10 := fun opp => c3797 opp
  have u4 : P 13 := Classical.byContradiction fun opp => c3337 arg8 arg0 u0 u1 arg2 arg1 u2 arg4 arg5 u3 arg6 arg7 opp arg9 arg10 arg11 arg12 arg13 arg14 arg15 arg16 arg17 arg18 arg19 arg3
  exact c28 u4 arg9

private theorem r3835 (P : Nat → Prop)
    (c50 : C50 P)
    (c57 : C57 P)
    (c51 : C51 P)
    (c43 : C43 P)
    (c41 : C41 P)
    (c24 : C24 P)
    (c23 : C23 P)
    (c13 : C13 P)
    (c6 : C6 P)
    (c5 : C5 P)
    (c11 : C11 P)
    (c15 : C15 P)
    (c29 : C29 P)
    (c46 : C46 P)
    (c3834 : C3834 P)
    : C3835 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5
  have u0 : P 30 := Classical.byContradiction fun opp => c50 arg3 opp
  have u1 : P 31 := Classical.byContradiction fun opp => c57 u0 opp
  have u2 : P 27 := Classical.byContradiction fun opp => c51 arg3 opp
  have u3 : ¬ P 21 := fun opp => c43 opp arg4
  have u4 : ¬ P 20 := fun opp => c41 opp u3
  have u5 : ¬ P 12 := fun opp => c24 opp arg4
  have u6 : ¬ P 11 := fun opp => c23 opp u5
  have u7 : ¬ P 6 := fun opp => c13 opp arg5
  have u8 : ¬ P 3 := fun opp => c6 opp u7
  have u9 : ¬ P 2 := fun opp => c5 opp u8
  have u10 : ¬ P 5 := fun opp => c11 opp u7
  have u11 : ¬ P 7 := fun opp => c15 opp arg5
  have u12 : ¬ P 14 := fun opp => c29 opp arg0
  have u13 : ¬ P 23 := fun opp => c46 opp arg0
  exact c3834 arg0 u13 u9 u1 u10 u11 u6 u5 arg1 u12 arg5 u8 arg2 arg3 u7 u3 u4 arg4 u2 u0

private theorem r3837 (P : Nat → Prop)
    (c43 : C43 P)
    (c47 : C47 P)
    (c2774 : C2774 P)
    (c3020 : C3020 P)
    : C3837 P := by
  intro arg0 arg1 arg2 arg3
  have u0 : ¬ P 21 := fun opp => c43 opp arg2
  have u1 : P 27 := Classical.byContradiction fun opp => c47 arg0 opp
  have u2 : ¬ P 102 := fun opp => c2774 opp arg0 arg3 arg1
  exact c3020 u1 u2 u0 arg2 arg1

private theorem r3841 (P : Nat → Prop)
    (c3804 : C3804 P)
    (c11 : C11 P)
    (c6 : C6 P)
    (c5 : C5 P)
    (c23 : C23 P)
    (c2996 : C2996 P)
    (c2995 : C2995 P)
    (c2994 : C2994 P)
    (c2323 : C2323 P)
    (c2310 : C2310 P)
    (c2308 : C2308 P)
    (c2292 : C2292 P)
    (c2251 : C2251 P)
    (c2217 : C2217 P)
    (c2253 : C2253 P)
    (c2238 : C2238 P)
    (c2235 : C2235 P)
    (c2214 : C2214 P)
    (c2349 : C2349 P)
    (c2333 : C2333 P)
    (c2347 : C2347 P)
    (c2331 : C2331 P)
    (c2281 : C2281 P)
    (c2265 : C2265 P)
    (c2279 : C2279 P)
    (c2263 : C2263 P)
    (c2916 : C2916 P)
    (c3760 : C3760 P)
    (c3187 : C3187 P)
    : C3841 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5 arg6 arg7 arg8 arg9 arg10 arg11 arg12 arg13 arg14 arg15 arg16
  have u0 : ¬ P 0 := fun opp => c3804 opp
  have u1 : ¬ P 5 := fun opp => c11 opp arg16
  have u2 : ¬ P 3 := fun opp => c6 opp arg16
  have u3 : ¬ P 2 := fun opp => c5 opp u2
  have u4 : ¬ P 11 := fun opp => c23 opp arg15
  have u5 : ¬ P 69 := fun opp => c2996 opp u4 u0 u3 u1
  have u6 : ¬ P 65 := fun opp => c2995 opp u4 u0 u3 u1
  have u7 : ¬ P 61 := fun opp => c2994 opp u4 u0 u3 u1
  have u8 : ¬ P 63 := fun opp => c2323 opp u0 u4
  have u9 : ¬ P 67 := fun opp => c2310 opp u0 u4
  have u10 : ¬ P 68 := fun opp => c2308 opp u1 u4
  have u11 : ¬ P 72 := fun opp => c2292 opp u1 u4
  have u12 : ¬ P 84 := fun opp => c2251 opp u2 arg15
  have u13 : ¬ P 91 := fun opp => c2217 opp u2 arg15
  have u14 : ¬ P 83 := fun opp => c2253 opp u0 arg15
  have u15 : ¬ P 87 := fun opp => c2238 opp u0 arg15
  have u16 : ¬ P 88 := fun opp => c2235 opp arg16 arg15
  have u17 : ¬ P 92 := fun opp => c2214 opp arg16 arg15
  have u18 : ¬ P 55 := fun opp => c2349 opp u0 u1
  have u19 : ¬ P 59 := fun opp => c2333 opp u0 u1
  have u20 : ¬ P 56 := fun opp => c2347 opp u3 u1
  have u21 : ¬ P 60 := fun opp => c2331 opp u3 u1
  have u22 : ¬ P 75 := fun opp => c2281 opp u0 arg16
  have u23 : ¬ P 79 := fun opp => c2265 opp u0 arg16
  have u24 : ¬ P 76 := fun opp => c2279 opp u2 arg16
  have u25 : ¬ P 80 := fun opp => c2263 opp u2 arg16
  have u26 : ¬ P 74 := fun opp => c2916 opp arg1 arg0 arg3
  have u27 : ¬ P 70 := fun opp => c3760 arg10 opp arg5 arg1 u23 u14 u15 arg0 arg11 arg12 arg13 arg14 u12 u13 u24 u25 u16 u17 arg15 u22
  exact c3187 u11 u8 u7 arg9 u5 u10 u20 u21 u19 u6 u26 u18 u9 arg2 u27 arg6 arg7 arg4 arg8

private theorem r3846 (P : Nat → Prop)
    (c3804 : C3804 P)
    (c11 : C11 P)
    (c2349 : C2349 P)
    (c2333 : C2333 P)
    (c6 : C6 P)
    (c5 : C5 P)
    (c2347 : C2347 P)
    (c2331 : C2331 P)
    (c2260 : C2260 P)
    (c2245 : C2245 P)
    (c2241 : C2241 P)
    (c2211 : C2211 P)
    (c2203 : C2203 P)
    (c2228 : C2228 P)
    (c2222 : C2222 P)
    (c2281 : C2281 P)
    (c2265 : C2265 P)
    (c2279 : C2279 P)
    (c2263 : C2263 P)
    (c23 : C23 P)
    (c2214 : C2214 P)
    (c2235 : C2235 P)
    (c2238 : C2238 P)
    (c2253 : C2253 P)
    (c2452 : C2452 P)
    (c2816 : C2816 P)
    (c2456 : C2456 P)
    (c2217 : C2217 P)
    (c2251 : C2251 P)
    (c2292 : C2292 P)
    (c2308 : C2308 P)
    (c2310 : C2310 P)
    (c2323 : C2323 P)
    (c2994 : C2994 P)
    (c2995 : C2995 P)
    (c2996 : C2996 P)
    (c2294 : C2294 P)
    (c2321 : C2321 P)
    (c3024 : C3024 P)
    (c123 : C123 P)
    (c2312 : C2312 P)
    (c2297 : C2297 P)
    (c2283 : C2283 P)
    (c2289 : C2289 P)
    (c2271 : C2271 P)
    (c3187 : C3187 P)
    : C3846 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5
  have u0 : ¬ P 0 := fun opp => c3804 opp
  have u1 : ¬ P 5 := fun opp => c11 opp arg1
  have u2 : ¬ P 55 := fun opp => c2349 opp u0 u1
  have u3 : ¬ P 59 := fun opp => c2333 opp u0 u1
  have u4 : ¬ P 3 := fun opp => c6 opp arg1
  have u5 : ¬ P 2 := fun opp => c5 opp u4
  have u6 : ¬ P 56 := fun opp => c2347 opp u5 u1
  have u7 : ¬ P 60 := fun opp => c2331 opp u5 u1
  have u8 : ¬ P 81 := fun opp => c2260 opp arg4 u4
  have u9 : ¬ P 85 := fun opp => c2245 opp arg4 u4
  have u10 : ¬ P 86 := fun opp => c2241 opp arg4 u4
  have u11 : ¬ P 93 := fun opp => c2211 opp arg4 arg1
  have u12 : ¬ P 94 := fun opp => c2203 opp arg4 arg1
  have u13 : ¬ P 89 := fun opp => c2228 opp arg4 arg1
  have u14 : ¬ P 90 := fun opp => c2222 opp arg4 arg1
  have u15 : ¬ P 75 := fun opp => c2281 opp u0 arg1
  have u16 : ¬ P 79 := fun opp => c2265 opp u0 arg1
  have u17 : ¬ P 76 := fun opp => c2279 opp u4 arg1
  have u18 : ¬ P 80 := fun opp => c2263 opp u4 arg1
  have u19 : ¬ P 11 := fun opp => c23 opp arg0
  have u20 : ¬ P 92 := fun opp => c2214 opp arg1 arg0
  have u21 : ¬ P 88 := fun opp => c2235 opp arg1 arg0
  have u22 : ¬ P 87 := fun opp => c2238 opp u0 arg0
  have u23 : ¬ P 83 := fun opp => c2253 opp u0 arg0
  have u24 : ¬ P 394 := fun opp => c2452 opp arg5 u4 arg0
  have u25 : ¬ P 57 := fun opp => c2816 opp arg5 u4 arg0
  have u26 : ¬ P 393 := fun opp => c2456 opp arg5 u4 arg0
  have u27 : ¬ P 91 := fun opp => c2217 opp u4 arg0
  have u28 : ¬ P 84 := fun opp => c2251 opp u4 arg0
  have u29 : ¬ P 72 := fun opp => c2292 opp u1 u19
  have u30 : ¬ P 68 := fun opp => c2308 opp u1 u19
  have u31 : ¬ P 67 := fun opp => c2310 opp u0 u19
  have u32 : ¬ P 63 := fun opp => c2323 opp u0 u19
  have u33 : ¬ P 61 := fun opp => c2994 opp u19 u0 u5 u1
  have u34 : ¬ P 65 := fun opp => c2995 opp u19 u0 u5 u1
  have u35 : ¬ P 69 := fun opp => c2996 opp u19 u0 u5 u1
  have u36 : ¬ P 71 := fun opp => c2294 opp u5 u19
  have u37 : ¬ P 64 := fun opp => c2321 opp u5 u19
  have u38 : P 21 := Classical.byContradiction fun opp => c3024 arg4 u26 u24 opp
  have u39 : P 77 := Classical.byContradiction fun opp => c123 u15 u17 opp arg3 u16 u18 u8 arg2 u23 u28 u9 u10 u22 u21 u13 u14 u27 u20 u11 u12
  have u40 : ¬ P 66 := fun opp => c2312 opp u38 u5
  have u41 : ¬ P 70 := fun opp => c2297 opp u38 u1
  have u42 : ¬ P 74 := fun opp => c2283 opp u38 u1
  have u43 : ¬ P 73 := fun opp => c2289 opp u38 u1
  have u44 : ¬ P 58 := fun opp => c2271 u39 opp arg5
  exact c3187 u29 u32 u33 u25 u35 u30 u6 u7 u3 u34 u42 u2 u31 u40 u41 u36 u37 u44 u43

private theorem r3847 (P : Nat → Prop)
    (c3797 : C3797 P)
    (c30 : C30 P)
    (c2960 : C2960 P)
    (c50 : C50 P)
    (c3822 : C3822 P)
    (c1510 : C1510 P)
    (c1517 : C1517 P)
    (c1516 : C1516 P)
    (c1519 : C1519 P)
    (c1542 : C1542 P)
    (c1565 : C1565 P)
    (c1523 : C1523 P)
    (c1528 : C1528 P)
    (c1529 : C1529 P)
    (c1535 : C1535 P)
    (c1539 : C1539 P)
    (c1540 : C1540 P)
    (c1551 : C1551 P)
    (c1562 : C1562 P)
    (c1563 : C1563 P)
    (c1503 : C1503 P)
    (c1505 : C1505 P)
    (c1531 : C1531 P)
    (c3824 : C3824 P)
    (c402 : C402 P)
    (c1665 : C1665 P)
    (c3814 : C3814 P)
    : C3847 P := by
  intro arg0 arg1 arg2 arg3
  have u0 : ¬ P 10 := fun opp => c3797 opp
  have u1 : P 17 := Classical.byContradiction fun opp => c30 arg2 opp
  have u2 : P 26 := Classical.byContradiction fun opp => c2960 opp u1
  have u3 : P 30 := Classical.byContradiction fun opp => c50 u2 opp
  have u4 : ¬ P 241 := fun opp => c3822 opp u3
  have u5 : ¬ P 270 := fun opp => c1510 opp arg2 u0
  have u6 : ¬ P 268 := fun opp => c1517 opp arg2 u0
  have u7 : ¬ P 269 := fun opp => c1516 opp arg2 u0
  have u8 : ¬ P 267 := fun opp => c1519 opp u1 arg2
  have u9 : ¬ P 259 := fun opp => c1542 opp arg2 arg0
  have u10 : ¬ P 255 := fun opp => c1565 opp arg2 arg0
  have u11 : ¬ P 266 := fun opp => c1523 opp arg0 u0
  have u12 : ¬ P 265 := fun opp => c1528 opp arg0 u0
  have u13 : ¬ P 264 := fun opp => c1529 opp arg0 u0
  have u14 : ¬ P 262 := fun opp => c1535 opp arg0 u0
  have u15 : ¬ P 261 := fun opp => c1539 opp arg0 u0
  have u16 : ¬ P 260 := fun opp => c1540 opp arg0 u0
  have u17 : ¬ P 258 := fun opp => c1551 opp arg0 u0
  have u18 : ¬ P 257 := fun opp => c1562 opp arg0 u0
  have u19 : ¬ P 256 := fun opp => c1563 opp arg0 u0
  have u20 : ¬ P 272 := fun opp => c1503 opp arg3 arg0
  have u21 : ¬ P 271 := fun opp => c1505 opp u1 arg0
  have u22 : ¬ P 263 := fun opp => c1531 opp u1 arg0
  have u23 : P 11 := Classical.byContradiction fun opp => c3824 arg0 u15 opp arg1 arg3 u18
  have u24 : P 273 := Classical.byContradiction fun opp => c402 u10 u19 u18 u17 u9 u16 u15 u14 u22 u13 u12 u11 u8 u6 u7 u5 u21 u20 opp arg1
  have u25 : ¬ P 237 := fun opp => c1665 opp u23 u0
  exact c3814 u23 u24 u4 u3 u25

private theorem r3848 (P : Nat → Prop)
    (c3804 : C3804 P)
    (c12 : C12 P)
    (c23 : C23 P)
    (c6 : C6 P)
    (c11 : C11 P)
    (c2292 : C2292 P)
    (c2308 : C2308 P)
    (c2310 : C2310 P)
    (c2323 : C2323 P)
    (c5 : C5 P)
    (c2256 : C2256 P)
    (c2452 : C2452 P)
    (c2816 : C2816 P)
    (c2456 : C2456 P)
    (c2331 : C2331 P)
    (c2347 : C2347 P)
    (c2333 : C2333 P)
    (c2349 : C2349 P)
    (c2994 : C2994 P)
    (c2995 : C2995 P)
    (c2996 : C2996 P)
    (c2294 : C2294 P)
    (c2321 : C2321 P)
    (c3846 : C3846 P)
    (c3024 : C3024 P)
    (c2266 : C2266 P)
    (c2312 : C2312 P)
    (c2297 : C2297 P)
    (c2283 : C2283 P)
    (c2289 : C2289 P)
    (c3187 : C3187 P)
    : C3848 P := by
  intro arg0 arg1 arg2
  have u0 : ¬ P 0 := fun opp => c3804 opp
  have u1 : ¬ P 6 := fun opp => c12 opp arg0
  have u2 : ¬ P 11 := fun opp => c23 opp arg0
  have u3 : ¬ P 3 := fun opp => c6 opp u1
  have u4 : ¬ P 5 := fun opp => c11 opp u1
  have u5 : ¬ P 72 := fun opp => c2292 opp u4 u2
  have u6 : ¬ P 68 := fun opp => c2308 opp u4 u2
  have u7 : ¬ P 67 := fun opp => c2310 opp u0 u2
  have u8 : ¬ P 63 := fun opp => c2323 opp u0 u2
  have u9 : ¬ P 2 := fun opp => c5 opp u3
  have u10 : ¬ P 82 := fun opp => c2256 opp arg1 u3
  have u11 : ¬ P 394 := fun opp => c2452 opp arg2 u3 arg0
  have u12 : ¬ P 57 := fun opp => c2816 opp arg2 u3 arg0
  have u13 : ¬ P 393 := fun opp => c2456 opp arg2 u3 arg0
  have u14 : ¬ P 60 := fun opp => c2331 opp u9 u4
  have u15 : ¬ P 56 := fun opp => c2347 opp u9 u4
  have u16 : ¬ P 59 := fun opp => c2333 opp u0 u4
  have u17 : ¬ P 55 := fun opp => c2349 opp u0 u4
  have u18 : ¬ P 61 := fun opp => c2994 opp u2 u0 u9 u4
  have u19 : ¬ P 65 := fun opp => c2995 opp u2 u0 u9 u4
  have u20 : ¬ P 69 := fun opp => c2996 opp u2 u0 u9 u4
  have u21 : ¬ P 71 := fun opp => c2294 opp u9 u2
  have u22 : ¬ P 64 := fun opp => c2321 opp u9 u2
  have u23 : P 78 := Classical.byContradiction fun opp => c3846 arg0 u1 u10 opp arg1 arg2
  have u24 : P 21 := Classical.byContradiction fun opp => c3024 arg1 u13 u11 opp
  have u25 : ¬ P 58 := fun opp => c2266 u23 opp arg2
  have u26 : ¬ P 66 := fun opp => c2312 opp u24 u9
  have u27 : ¬ P 70 := fun opp => c2297 opp u24 u4
  have u28 : ¬ P 74 := fun opp => c2283 opp u24 u4
  have u29 : ¬ P 73 := fun opp => c2289 opp u24 u4
  exact c3187 u5 u8 u18 u12 u20 u6 u15 u14 u16 u19 u28 u17 u7 u26 u27 u21 u22 u25 u29

private theorem r3849 (P : Nat → Prop)
    (c3797 : C3797 P)
    (c3822 : C3822 P)
    (c1488 : C1488 P)
    (c3811 : C3811 P)
    (c1491 : C1491 P)
    (c1665 : C1665 P)
    : C3849 P := by
  intro arg0 arg1
  have u0 : ¬ P 10 := fun opp => c3797 opp
  have u1 : ¬ P 241 := fun opp => c3822 opp arg1
  have u2 : P 13 := Classical.byContradiction fun opp => c1488 arg0 arg1 opp
  have u3 : P 237 := Classical.byContradiction fun opp => c3811 arg0 u1 arg1 opp
  have u4 : P 11 := Classical.byContradiction fun opp => c1491 arg0 u2 opp
  exact c1665 u3 u4 u0

private theorem r3850 (P : Nat → Prop)
    (c16 : C16 P)
    (c17 : C17 P)
    (c29 : C29 P)
    (c30 : C30 P)
    (c3436 : C3436 P)
    (c3447 : C3447 P)
    (c3454 : C3454 P)
    (c3458 : C3458 P)
    (c2960 : C2960 P)
    (c50 : C50 P)
    (c3849 : C3849 P)
    (c3847 : C3847 P)
    (c12 : C12 P)
    (c23 : C23 P)
    (c3848 : C3848 P)
    (c6 : C6 P)
    (c1340 : C1340 P)
    (c43 : C43 P)
    (c5 : C5 P)
    (c41 : C41 P)
    (c959 : C959 P)
    (c3027 : C3027 P)
    (c1671 : C1671 P)
    (c3816 : C3816 P)
    (c14 : C14 P)
    (c3442 : C3442 P)
    (c3446 : C3446 P)
    (c3438 : C3438 P)
    (c3439 : C3439 P)
    (c3440 : C3440 P)
    (c3449 : C3449 P)
    (c3453 : C3453 P)
    (c3455 : C3455 P)
    (c3457 : C3457 P)
    (c1388 : C1388 P)
    (c1410 : C1410 P)
    (c1427 : C1427 P)
    (c3496 : C3496 P)
    (c3504 : C3504 P)
    (c3248 : C3248 P)
    (c3169 : C3169 P)
    (c1347 : C1347 P)
    : C3850 P := by
  intro arg0 arg1
  have u0 : P 14 := Classical.byContradiction fun opp => c16 arg0 opp
  have u1 : P 9 := Classical.byContradiction fun opp => c17 arg0 opp
  have u2 : P 24 := Classical.byContradiction fun opp => c29 u0 opp
  have u3 : P 17 := Classical.byContradiction fun opp => c30 u0 opp
  have u4 : ¬ P 312 := fun opp => c3436 opp u0
  have u5 : ¬ P 303 := fun opp => c3447 opp u0
  have u6 : ¬ P 299 := fun opp => c3454 opp u0
  have u7 : ¬ P 295 := fun opp => c3458 opp u0
  have u8 : P 26 := Classical.byContradiction fun opp => c2960 opp u3
  have u9 : P 30 := Classical.byContradiction fun opp => c50 u8 opp
  have u10 : ¬ P 274 := fun opp => c3849 opp u9
  have u11 : ¬ P 12 := fun opp => c3847 opp u10 u0 arg1
  have u12 : ¬ P 6 := fun opp => c12 opp u11
  have u13 : ¬ P 11 := fun opp => c23 opp u11
  have u14 : ¬ P 22 := fun opp => c3848 u11 opp u1
  have u15 : ¬ P 3 := fun opp => c6 opp u12
  have u16 : ¬ P 314 := fun opp => c1340 opp u9 u13
  have u17 : ¬ P 21 := fun opp => c43 opp u14
  have u18 : ¬ P 2 := fun opp => c5 opp u15
  have u19 : ¬ P 20 := fun opp => c41 opp u17
  have u20 : ¬ P 414 := fun opp => c959 opp u9 u17
  have u21 : P 23 := Classical.byContradiction fun opp => c3027 opp u0 u16 u20
  have u22 : ¬ P 234 := fun opp => c1671 opp u21 u18
  have u23 : ¬ P 13 := fun opp => c3816 opp u14 u11 u13 u21 u19 u12 u15 arg0 u8
  have u24 : ¬ P 7 := fun opp => c14 opp u23
  have u25 : ¬ P 306 := fun opp => c3442 opp u23
  have u26 : ¬ P 305 := fun opp => c3446 opp u23
  have u27 : ¬ P 310 := fun opp => c3438 opp u23
  have u28 : ¬ P 309 := fun opp => c3439 opp u23
  have u29 : ¬ P 308 := fun opp => c3440 opp u23
  have u30 : ¬ P 302 := fun opp => c3449 opp u23
  have u31 : ¬ P 301 := fun opp => c3453 opp u23
  have u32 : ¬ P 298 := fun opp => c3455 opp u23
  have u33 : ¬ P 297 := fun opp => c3457 opp u23
  have u34 : ¬ P 304 := fun opp => c1388 opp u0 u23
  have u35 : ¬ P 300 := fun opp => c1410 opp u0 u23
  have u36 : ¬ P 296 := fun opp => c1427 opp u0 u23
  have u37 : ¬ P 229 := fun opp => c3496 opp u24
  have u38 : ¬ P 225 := fun opp => c3504 opp u24
  have u39 : P 313 := Classical.byContradiction fun opp => c3248 opp u31 u30 u28 u5 u35 u7 u36 u6 u29 u34 u26 u25 u33 u27 u32 u4 u16
  have u40 : P 233 := Classical.byContradiction fun opp => c3169 arg0 u24 opp u37 u38 u22
  exact c1347 u39 u40 u2

private theorem r3851 (P : Nat → Prop)
    (c23 : C23 P)
    (c30 : C30 P)
    (c2960 : C2960 P)
    (c50 : C50 P)
    (c1340 : C1340 P)
    (c3436 : C3436 P)
    (c3455 : C3455 P)
    (c3438 : C3438 P)
    (c3457 : C3457 P)
    (c3442 : C3442 P)
    (c3453 : C3453 P)
    (c1388 : C1388 P)
    (c3440 : C3440 P)
    (c3454 : C3454 P)
    (c1427 : C1427 P)
    (c3458 : C3458 P)
    (c1410 : C1410 P)
    (c3447 : C3447 P)
    (c3446 : C3446 P)
    (c3449 : C3449 P)
    (c3439 : C3439 P)
    (c3248 : C3248 P)
    (c2970 : C2970 P)
    (c29 : C29 P)
    (c13 : C13 P)
    (c6 : C6 P)
    (c43 : C43 P)
    (c3837 : C3837 P)
    (c1979 : C1979 P)
    (c3624 : C3624 P)
    (c3828 : C3828 P)
    : C3851 P := by
  intro arg0 arg1 arg2 arg3 arg4
  have u0 : ¬ P 11 := fun opp => c23 opp arg3
  have u1 : P 17 := Classical.byContradiction fun opp => c30 arg2 opp
  have u2 : P 26 := Classical.byContradiction fun opp => c2960 opp u1
  have u3 : P 30 := Classical.byContradiction fun opp => c50 u2 opp
  have u4 : ¬ P 314 := fun opp => c1340 opp u3 u0
  have u5 : ¬ P 312 := fun opp => c3436 opp arg2
  have u6 : ¬ P 298 := fun opp => c3455 opp arg1
  have u7 : ¬ P 310 := fun opp => c3438 opp arg1
  have u8 : ¬ P 297 := fun opp => c3457 opp arg1
  have u9 : ¬ P 306 := fun opp => c3442 opp arg1
  have u10 : ¬ P 301 := fun opp => c3453 opp arg1
  have u11 : ¬ P 304 := fun opp => c1388 opp arg2 arg1
  have u12 : ¬ P 308 := fun opp => c3440 opp arg1
  have u13 : ¬ P 299 := fun opp => c3454 opp arg2
  have u14 : ¬ P 296 := fun opp => c1427 opp arg2 arg1
  have u15 : ¬ P 295 := fun opp => c3458 opp arg2
  have u16 : ¬ P 300 := fun opp => c1410 opp arg2 arg1
  have u17 : ¬ P 303 := fun opp => c3447 opp arg2
  have u18 : ¬ P 305 := fun opp => c3446 opp arg1
  have u19 : ¬ P 302 := fun opp => c3449 opp arg1
  have u20 : ¬ P 309 := fun opp => c3439 opp arg1
  have u21 : P 313 := Classical.byContradiction fun opp => c3248 opp u10 u19 u20 u17 u16 u15 u14 u13 u12 u11 u18 u9 u8 u7 u6 u5 u4
  have u22 : ¬ P 413 := fun opp => c2970 u21 opp
  have u23 : P 24 := Classical.byContradiction fun opp => c29 arg2 opp
  have u24 : ¬ P 6 := fun opp => c13 opp arg4
  have u25 : ¬ P 3 := fun opp => c6 opp u24
  have u26 : ¬ P 21 := fun opp => c43 opp arg0
  have u27 : P 9 := Classical.byContradiction fun opp => c3837 u23 opp arg0 u25
  have u28 : ¬ P 157 := fun opp => c1979 opp u3 u26
  have u29 : ¬ P 409 := fun opp => c3624 opp u27 u21
  exact c3828 arg0 arg1 arg2 u1 arg4 arg3 u0 u22 u29 u2 u28

private theorem r3852 (P : Nat → Prop)
    (c3801 : C3801 P)
    (c23 : C23 P)
    (c30 : C30 P)
    (c2960 : C2960 P)
    (c50 : C50 P)
    (c1340 : C1340 P)
    (c3458 : C3458 P)
    (c3454 : C3454 P)
    (c3447 : C3447 P)
    (c3436 : C3436 P)
    (c13 : C13 P)
    (c6 : C6 P)
    (c5 : C5 P)
    (c15 : C15 P)
    (c2199 : C2199 P)
    (c2191 : C2191 P)
    (c3442 : C3442 P)
    (c3446 : C3446 P)
    (c3438 : C3438 P)
    (c3439 : C3439 P)
    (c3440 : C3440 P)
    (c3449 : C3449 P)
    (c3453 : C3453 P)
    (c3455 : C3455 P)
    (c3457 : C3457 P)
    (c2156 : C2156 P)
    (c2172 : C2172 P)
    (c2159 : C2159 P)
    (c2182 : C2182 P)
    (c2173 : C2173 P)
    (c2183 : C2183 P)
    (c1388 : C1388 P)
    (c1410 : C1410 P)
    (c1427 : C1427 P)
    (c3248 : C3248 P)
    (c769 : C769 P)
    (c3851 : C3851 P)
    (c3848 : C3848 P)
    (c2779 : C2779 P)
    (c2782 : C2782 P)
    (c958 : C958 P)
    (c2963 : C2963 P)
    (c3027 : C3027 P)
    : C3852 P := by
  intro arg0 arg1 arg2 arg3
  have u0 : ¬ P 1 := fun opp => c3801 opp
  have u1 : ¬ P 11 := fun opp => c23 opp arg2
  have u2 : P 17 := Classical.byContradiction fun opp => c30 arg1 opp
  have u3 : P 26 := Classical.byContradiction fun opp => c2960 opp u2
  have u4 : P 30 := Classical.byContradiction fun opp => c50 u3 opp
  have u5 : ¬ P 314 := fun opp => c1340 opp u4 u1
  have u6 : ¬ P 295 := fun opp => c3458 opp arg1
  have u7 : ¬ P 299 := fun opp => c3454 opp arg1
  have u8 : ¬ P 303 := fun opp => c3447 opp arg1
  have u9 : ¬ P 312 := fun opp => c3436 opp arg1
  have u10 : ¬ P 6 := fun opp => c13 opp arg3
  have u11 : ¬ P 3 := fun opp => c6 opp u10
  have u12 : ¬ P 2 := fun opp => c5 opp u11
  have u13 : ¬ P 7 := fun opp => c15 opp arg3
  have u14 : ¬ P 95 := fun opp => c2199 opp u0 u13
  have u15 : ¬ P 99 := fun opp => c2191 opp u0 u13
  have u16 : ¬ P 306 := fun opp => c3442 opp arg0
  have u17 : ¬ P 305 := fun opp => c3446 opp arg0
  have u18 : ¬ P 310 := fun opp => c3438 opp arg0
  have u19 : ¬ P 309 := fun opp => c3439 opp arg0
  have u20 : ¬ P 308 := fun opp => c3440 opp arg0
  have u21 : ¬ P 302 := fun opp => c3449 opp arg0
  have u22 : ¬ P 301 := fun opp => c3453 opp arg0
  have u23 : ¬ P 298 := fun opp => c3455 opp arg0
  have u24 : ¬ P 297 := fun opp => c3457 opp arg0
  have u25 : ¬ P 112 := fun opp => c2156 opp u13 arg0
  have u26 : ¬ P 108 := fun opp => c2172 opp u13 arg0
  have u27 : ¬ P 111 := fun opp => c2159 opp u12 arg0
  have u28 : ¬ P 104 := fun opp => c2182 opp u12 arg0
  have u29 : ¬ P 107 := fun opp => c2173 opp u0 arg0
  have u30 : ¬ P 103 := fun opp => c2183 opp u0 arg0
  have u31 : ¬ P 304 := fun opp => c1388 opp arg1 arg0
  have u32 : ¬ P 300 := fun opp => c1410 opp arg1 arg0
  have u33 : ¬ P 296 := fun opp => c1427 opp arg1 arg0
  have u34 : P 313 := Classical.byContradiction fun opp => c3248 opp u22 u21 u19 u8 u32 u6 u33 u7 u20 u31 u17 u16 u24 u18 u23 u9 u5
  have u35 : ¬ P 102 := fun opp => c769 u34 opp
  have u36 : P 22 := Classical.byContradiction fun opp => c3851 opp arg0 arg1 arg2 arg3
  have u37 : ¬ P 9 := fun opp => c3848 arg2 u36 opp
  have u38 : ¬ P 98 := fun opp => c2779 opp arg1 u11 u37
  have u39 : ¬ P 97 := fun opp => c2782 opp arg1 u11 u37
  have u40 : ¬ P 414 := fun opp => c958 opp u34 u37
  have u41 : ¬ P 23 := fun opp => c2963 opp u14 u15 u28 u27 u30 u29 u26 u25 u13 u12 u35 u39 u38
  exact c3027 u41 arg1 u5 u40

private theorem r3853 (P : Nat → Prop)
    (c1139 : C1139 P)
    (c1128 : C1128 P)
    (c3396 : C3396 P)
    (c3395 : C3395 P)
    (c3394 : C3394 P)
    (c3385 : C3385 P)
    (c3384 : C3384 P)
    (c41 : C41 P)
    (c3390 : C3390 P)
    (c3387 : C3387 P)
    (c3391 : C3391 P)
    (c1039 : C1039 P)
    (c1044 : C1044 P)
    (c1045 : C1045 P)
    (c1050 : C1050 P)
    (c1056 : C1056 P)
    (c1057 : C1057 P)
    (c1061 : C1061 P)
    (c1066 : C1066 P)
    (c1067 : C1067 P)
    (c1075 : C1075 P)
    (c1136 : C1136 P)
    (c1125 : C1125 P)
    (c1130 : C1130 P)
    (c1101 : C1101 P)
    (c1110 : C1110 P)
    (c1115 : C1115 P)
    (c1126 : C1126 P)
    (c1137 : C1137 P)
    (c1109 : C1109 P)
    (c1088 : C1088 P)
    (c1094 : C1094 P)
    (c1095 : C1095 P)
    (c1017 : C1017 P)
    (c3276 : C3276 P)
    (c557 : C557 P)
    (c3383 : C3383 P)
    : C3853 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5 arg6 arg7
  have u0 : ¬ P 355 := fun opp => c1139 opp arg7 arg4
  have u1 : ¬ P 359 := fun opp => c1128 opp arg7 arg4
  have u2 : ¬ P 375 := fun opp => c3396 opp arg4
  have u3 : ¬ P 379 := fun opp => c3395 opp arg4
  have u4 : ¬ P 383 := fun opp => c3394 opp arg4
  have u5 : ¬ P 391 := fun opp => c3385 opp arg4
  have u6 : ¬ P 392 := fun opp => c3384 opp arg4
  have u7 : ¬ P 20 := fun opp => c41 opp arg0
  have u8 : ¬ P 389 := fun opp => c3390 opp arg0
  have u9 : ¬ P 390 := fun opp => c3387 opp arg0
  have u10 : ¬ P 388 := fun opp => c3391 opp arg0
  have u11 : ¬ P 386 := fun opp => c1039 opp arg4 arg0
  have u12 : ¬ P 385 := fun opp => c1044 opp arg4 arg0
  have u13 : ¬ P 384 := fun opp => c1045 opp arg4 arg0
  have u14 : ¬ P 382 := fun opp => c1050 opp arg4 arg0
  have u15 : ¬ P 381 := fun opp => c1056 opp arg4 arg0
  have u16 : ¬ P 380 := fun opp => c1057 opp arg4 arg0
  have u17 : ¬ P 378 := fun opp => c1061 opp arg4 arg0
  have u18 : ¬ P 377 := fun opp => c1066 opp arg4 arg0
  have u19 : ¬ P 376 := fun opp => c1067 opp arg4 arg0
  have u20 : ¬ P 374 := fun opp => c1075 opp arg5 arg0
  have u21 : ¬ P 357 := fun opp => c1136 opp arg4 u7
  have u22 : ¬ P 361 := fun opp => c1125 opp arg4 u7
  have u23 : ¬ P 358 := fun opp => c1130 opp arg4 u7
  have u24 : ¬ P 366 := fun opp => c1101 opp arg4 u7
  have u25 : ¬ P 364 := fun opp => c1110 opp arg4 u7
  have u26 : ¬ P 362 := fun opp => c1115 opp arg4 u7
  have u27 : ¬ P 360 := fun opp => c1126 opp arg4 u7
  have u28 : ¬ P 356 := fun opp => c1137 opp arg4 u7
  have u29 : ¬ P 365 := fun opp => c1109 opp arg4 u7
  have u30 : ¬ P 370 := fun opp => c1088 opp arg7 u7
  have u31 : ¬ P 369 := fun opp => c1094 opp arg7 u7
  have u32 : ¬ P 368 := fun opp => c1095 opp arg7 u7
  have u33 : ¬ P 394 := fun opp => c1017 opp arg5 u7
  have u34 : P 393 := Classical.byContradiction fun opp => c3276 u12 u8 u17 u11 u33 u16 u2 u19 u3 u4 u14 u15 u18 u13 opp u9 u5 u6 u10
  have u35 : P 373 := Classical.byContradiction fun opp => c557 u0 u28 u21 u23 u1 u27 u22 u26 arg2 u25 u29 u24 arg6 u32 u31 u30 arg3 arg1 opp u20
  exact c3383 u34 u35

private theorem r3854 (P : Nat → Prop)
    (c3804 : C3804 P)
    (c6 : C6 P)
    (c5 : C5 P)
    (c23 : C23 P)
    (c2321 : C2321 P)
    (c2294 : C2294 P)
    (c11 : C11 P)
    (c2996 : C2996 P)
    (c2995 : C2995 P)
    (c2994 : C2994 P)
    (c2323 : C2323 P)
    (c2310 : C2310 P)
    (c2308 : C2308 P)
    (c2292 : C2292 P)
    (c2251 : C2251 P)
    (c2217 : C2217 P)
    (c2253 : C2253 P)
    (c2238 : C2238 P)
    (c2235 : C2235 P)
    (c2214 : C2214 P)
    (c2349 : C2349 P)
    (c2333 : C2333 P)
    (c2347 : C2347 P)
    (c2331 : C2331 P)
    (c2281 : C2281 P)
    (c2265 : C2265 P)
    (c2279 : C2279 P)
    (c2263 : C2263 P)
    (c2275 : C2275 P)
    (c2343 : C2343 P)
    (c123 : C123 P)
    (c3187 : C3187 P)
    (c2267 : C2267 P)
    : C3854 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5 arg6 arg7 arg8 arg9 arg10 arg11 arg12 arg13 arg14 arg15 arg16 arg17
  have u0 : ¬ P 0 := fun opp => c3804 opp
  have u1 : ¬ P 3 := fun opp => c6 opp arg17
  have u2 : ¬ P 2 := fun opp => c5 opp u1
  have u3 : ¬ P 11 := fun opp => c23 opp arg16
  have u4 : ¬ P 64 := fun opp => c2321 opp u2 u3
  have u5 : ¬ P 71 := fun opp => c2294 opp u2 u3
  have u6 : ¬ P 5 := fun opp => c11 opp arg17
  have u7 : ¬ P 69 := fun opp => c2996 opp u3 u0 u2 u6
  have u8 : ¬ P 65 := fun opp => c2995 opp u3 u0 u2 u6
  have u9 : ¬ P 61 := fun opp => c2994 opp u3 u0 u2 u6
  have u10 : ¬ P 63 := fun opp => c2323 opp u0 u3
  have u11 : ¬ P 67 := fun opp => c2310 opp u0 u3
  have u12 : ¬ P 68 := fun opp => c2308 opp u6 u3
  have u13 : ¬ P 72 := fun opp => c2292 opp u6 u3
  have u14 : ¬ P 84 := fun opp => c2251 opp u1 arg16
  have u15 : ¬ P 91 := fun opp => c2217 opp u1 arg16
  have u16 : ¬ P 83 := fun opp => c2253 opp u0 arg16
  have u17 : ¬ P 87 := fun opp => c2238 opp u0 arg16
  have u18 : ¬ P 88 := fun opp => c2235 opp arg17 arg16
  have u19 : ¬ P 92 := fun opp => c2214 opp arg17 arg16
  have u20 : ¬ P 55 := fun opp => c2349 opp u0 u6
  have u21 : ¬ P 59 := fun opp => c2333 opp u0 u6
  have u22 : ¬ P 56 := fun opp => c2347 opp u2 u6
  have u23 : ¬ P 60 := fun opp => c2331 opp u2 u6
  have u24 : ¬ P 75 := fun opp => c2281 opp u0 arg17
  have u25 : ¬ P 79 := fun opp => c2265 opp u0 arg17
  have u26 : ¬ P 76 := fun opp => c2279 opp u1 arg17
  have u27 : ¬ P 80 := fun opp => c2263 opp u1 arg17
  have u28 : ¬ P 77 := fun opp => c2275 opp arg15 arg0
  have u29 : ¬ P 57 := fun opp => c2343 opp arg14 arg0
  have u30 : P 78 := Classical.byContradiction fun opp => c123 u24 u26 u28 opp u25 u27 arg5 arg6 u16 u14 arg7 arg8 u17 u18 arg11 arg12 u15 u19 arg9 arg10
  have u31 : P 58 := Classical.byContradiction fun opp => c3187 u13 u10 u9 u29 u7 u12 u22 u23 u21 u8 arg2 u20 u11 arg4 arg3 u5 u4 opp arg1
  exact c2267 u30 u31 arg13

private theorem r3855 (P : Nat → Prop)
    (c3804 : C3804 P)
    (c3807 : C3807 P)
    (c3810 : C3810 P)
    (c3806 : C3806 P)
    (c3803 : C3803 P)
    (c3808 : C3808 P)
    (c3800 : C3800 P)
    (c3799 : C3799 P)
    (c3805 : C3805 P)
    (c3809 : C3809 P)
    (c3802 : C3802 P)
    (c13 : C13 P)
    (c6 : C6 P)
    (c5 : C5 P)
    (c2321 : C2321 P)
    (c2294 : C2294 P)
    (c11 : C11 P)
    (c2996 : C2996 P)
    (c2995 : C2995 P)
    (c2994 : C2994 P)
    (c2323 : C2323 P)
    (c2310 : C2310 P)
    (c2308 : C2308 P)
    (c2292 : C2292 P)
    (c2349 : C2349 P)
    (c2333 : C2333 P)
    (c2347 : C2347 P)
    (c2331 : C2331 P)
    (c15 : C15 P)
    (c2268 : C2268 P)
    (c2267 : C2267 P)
    (c61 : C61 P)
    (c3187 : C3187 P)
    (c2342 : C2342 P)
    : C3855 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5 arg6 arg7 arg8 arg9 arg10 arg11 arg12 arg13 arg14 arg15
  have u0 : ¬ P 0 := fun opp => c3804 opp
  have u1 : ¬ P 47 := fun opp => c3807 opp
  have u2 : ¬ P 35 := fun opp => c3810 opp
  have u3 : ¬ P 44 := fun opp => c3806 opp
  have u4 : ¬ P 36 := fun opp => c3803 opp
  have u5 : ¬ P 43 := fun opp => c3808 opp
  have u6 : ¬ P 48 := fun opp => c3800 opp
  have u7 : ¬ P 52 := fun opp => c3799 opp
  have u8 : ¬ P 51 := fun opp => c3805 opp
  have u9 : ¬ P 39 := fun opp => c3809 opp
  have u10 : ¬ P 40 := fun opp => c3802 opp
  have u11 : ¬ P 6 := fun opp => c13 opp arg15
  have u12 : ¬ P 3 := fun opp => c6 opp u11
  have u13 : ¬ P 2 := fun opp => c5 opp u12
  have u14 : ¬ P 64 := fun opp => c2321 opp u13 arg14
  have u15 : ¬ P 71 := fun opp => c2294 opp u13 arg14
  have u16 : ¬ P 5 := fun opp => c11 opp u11
  have u17 : ¬ P 69 := fun opp => c2996 opp arg14 u0 u13 u16
  have u18 : ¬ P 65 := fun opp => c2995 opp arg14 u0 u13 u16
  have u19 : ¬ P 61 := fun opp => c2994 opp arg14 u0 u13 u16
  have u20 : ¬ P 63 := fun opp => c2323 opp u0 arg14
  have u21 : ¬ P 67 := fun opp => c2310 opp u0 arg14
  have u22 : ¬ P 68 := fun opp => c2308 opp u16 arg14
  have u23 : ¬ P 72 := fun opp => c2292 opp u16 arg14
  have u24 : ¬ P 55 := fun opp => c2349 opp u0 u16
  have u25 : ¬ P 59 := fun opp => c2333 opp u0 u16
  have u26 : ¬ P 56 := fun opp => c2347 opp u13 u16
  have u27 : ¬ P 60 := fun opp => c2331 opp u13 u16
  have u28 : ¬ P 7 := fun opp => c15 opp arg15
  have u29 : ¬ P 38 := fun opp => c2268 arg0 opp arg15
  have u30 : ¬ P 58 := fun opp => c2267 arg0 opp arg12
  have u31 : P 37 := Classical.byContradiction fun opp => c61 u2 u4 opp u29 u9 u10 arg1 arg13 u5 u3 arg2 arg3 u1 u6 arg4 arg5 u8 u7 arg6 arg7
  have u32 : P 57 := Classical.byContradiction fun opp => c3187 u23 u20 u19 opp u17 u22 u26 u27 u25 u18 arg9 u24 u21 arg11 arg10 u15 u14 u30 arg8
  exact c2342 u32 u31 u28

theorem deriveD14 (P : Nat → Prop)
    (hB0 : B0 P)
    (hB1 : B1 P)
    (hB12 : B12 P)
    (hB17 : B17 P)
    (hB2 : B2 P)
    (hB21 : B21 P)
    (hB22 : B22 P)
    (hB23 : B23 P)
    (hB24 : B24 P)
    (hB25 : B25 P)
    (hB29 : B29 P)
    (hB30 : B30 P)
    (hB31 : B31 P)
    (hB32 : B32 P)
    (hB33 : B33 P)
    (hB34 : B34 P)
    (hB35 : B35 P)
    (hB36 : B36 P)
    (hB37 : B37 P)
    (hB42 : B42 P)
    (hB43 : B43 P)
    (hB47 : B47 P)
    (hB48 : B48 P)
    (hB49 : B49 P)
    (hB50 : B50 P)
    (hB51 : B51 P)
    (hB52 : B52 P)
    (hB53 : B53 P)
    (hB54 : B54 P)
    (hB61 : B61 P)
    (hB62 : B62 P)
    (hB8 : B8 P)
    (hD0 : D0 P)
    (hD1 : D1 P)
    (hD10 : D10 P)
    (hD11 : D11 P)
    (hD12 : D12 P)
    (hD13 : D13 P)
    (hD2 : D2 P)
    (hD3 : D3 P)
    (hD6 : D6 P)
    (hD7 : D7 P)
    (hD8 : D8 P)
    (hD9 : D9 P)
    : D14 P := by
  have c3801 := r3801 P hD13.c3798 hB0.c2
  have c3802 := r3802 P hD13.c3798 c3801 hB52.c2383
  have c3803 := r3803 P hD13.c3798 c3801 hB53.c2391
  have c3804 := r3804 P c3801 hB0.c1
  have c3805 := r3805 P c3801 hD13.c3797 hB52.c2357
  have c3806 := r3806 P c3801 hD13.c3797 hB52.c2375
  have c3807 := r3807 P c3804 hD13.c3797 hB52.c2367
  have c3808 := r3808 P c3804 hD13.c3797 hB52.c2377
  have c3809 := r3809 P c3804 hD13.c3798 hB52.c2385
  have c3810 := r3810 P c3804 hD13.c3798 hB53.c2393
  have c3811 := r3811 P hD13.c3797 hB17.c773 hB17.c774 hB33.c1488 hB0.c27 hB33.c1491 hB36.c1642 hB37.c1668 hB35.c1599 hB35.c1590 hB35.c1596 hB35.c1597 hB35.c1583 hB35.c1619 hB35.c1606 hB35.c1616 hB35.c1617 hB36.c1627 hB36.c1640 hB36.c1650 hB37.c1666 hB35.c1581 hB8.c371
  have c3813 := r3813 P hD11.c3475 hD11.c3473 hD11.c3469 hD11.c3462 hD11.c3461 hD11.c3464 hD11.c3460 hD11.c3459 hD11.c3463 hD11.c3466 hB32.c1453 hB32.c1455 hB32.c1456 hB32.c1462 hB32.c1466 hB32.c1467 hB32.c1473 hB32.c1478 hB32.c1479 hD7.c3233
  have c3814 := r3814 P hD13.c3797 hD11.c3476 hB17.c776 hB17.c775 hB0.c22 hB36.c1640 hB37.c1666 hB0.c27 hB37.c1668 hB36.c1642 hB36.c1627 hB35.c1590 hB35.c1606 hB35.c1619 hB35.c1617 hB35.c1599 hB35.c1597 hB35.c1583 hB35.c1581 hB36.c1650 hB8.c371 hB35.c1616
  have c3816 := r3816 P hD13.c3797 hD13.c3798 c3801 c3804 hB0.c43 hB0.c11 hB0.c5 hB0.c16 hB0.c30 hB0.c29 hB0.c17 hB1.c50 hB1.c57 hB1.c51 hB0.c27 hD3.c3032
  have c3822 := r3822 P hD13.c3797 hB36.c1638 hB36.c1639
  have c3824 := r3824 P hD13.c3797 hB0.c25 hB34.c1542 hB34.c1565 hB33.c1523 hB33.c1528 hB33.c1529 hB34.c1535 hB34.c1540 hB34.c1551 hB34.c1563 hB33.c1503 c3813 hB0.c30 hB33.c1519 hB33.c1516 hB33.c1517 hB33.c1510 hB33.c1505 hB34.c1531 hB8.c402
  have c3828 := r3828 P c3801 c3804 hD13.c3797 hD13.c3798 hB1.c50 hB29.c1340 hD10.c3436 hD11.c3455 hD10.c3438 hD11.c3457 hD10.c3442 hD11.c3453 hB30.c1388 hD10.c3440 hD11.c3454 hB31.c1427 hD11.c3458 hB31.c1410 hD11.c3447 hD11.c3446 hD11.c3449 hD10.c3439 hD7.c3248 hB17.c769 hB48.c2183 hB48.c2173 hB0.c9 hB0.c4 hB48.c2182 hB47.c2159 hB0.c15 hB48.c2172 hB47.c2156 hB0.c29 hB48.c2199 hB48.c2191 hB43.c1938 hB42.c1933 hB42.c1922 hB42.c1915 hB0.c12 hB0.c6 hB43.c1966 hB43.c1963 hB43.c1954 hB43.c1949 hB1.c57 hB1.c51 hB0.c43 hD3.c3020 hB0.c41 hB21.c959 hB29.c1350 hD13.c3769 hD1.c2963 hD9.c3338 hB43.c1973 hD1.c2961
  have c3831 := r3831 P hB0.c43 hB0.c41 hB47.c2137 hD13.c3769 hB48.c2186 hD3.c3020 hD3.c3025
  have c3834 := r3834 P c3804 c3801 hD13.c3798 hD13.c3797 hD9.c3337 hB0.c28
  have c3835 := r3835 P hB1.c50 hB1.c57 hB1.c51 hB0.c43 hB0.c41 hB0.c24 hB0.c23 hB0.c13 hB0.c6 hB0.c5 hB0.c11 hB0.c15 hB0.c29 hB1.c46 c3834
  have c3837 := r3837 P hB0.c43 hB1.c47 hB61.c2774 hD3.c3020
  have c3841 := r3841 P c3804 hB0.c11 hB0.c6 hB0.c5 hB0.c23 hD2.c2996 hD2.c2995 hD2.c2994 hB51.c2323 hB51.c2310 hB51.c2308 hB50.c2292 hB50.c2251 hB49.c2217 hB50.c2253 hB49.c2238 hB49.c2235 hB49.c2214 hB52.c2349 hB51.c2333 hB52.c2347 hB51.c2331 hB50.c2281 hB50.c2265 hB50.c2279 hB50.c2263 hD0.c2916 hD12.c3760 hD7.c3187
  have c3846 := r3846 P c3804 hB0.c11 hB52.c2349 hB51.c2333 hB0.c6 hB0.c5 hB52.c2347 hB51.c2331 hB50.c2260 hB49.c2245 hB49.c2241 hB49.c2211 hB48.c2203 hB49.c2228 hB49.c2222 hB50.c2281 hB50.c2265 hB50.c2279 hB50.c2263 hB0.c23 hB49.c2214 hB49.c2235 hB49.c2238 hB50.c2253 hB54.c2452 hB62.c2816 hB54.c2456 hB49.c2217 hB50.c2251 hB50.c2292 hB51.c2308 hB51.c2310 hB51.c2323 hD2.c2994 hD2.c2995 hD2.c2996 hB50.c2294 hB51.c2321 hD3.c3024 hB2.c123 hB51.c2312 hB51.c2297 hB50.c2283 hB50.c2289 hB50.c2271 hD7.c3187
  have c3847 := r3847 P hD13.c3797 hB0.c30 hD1.c2960 hB1.c50 c3822 hB33.c1510 hB33.c1517 hB33.c1516 hB33.c1519 hB34.c1542 hB34.c1565 hB33.c1523 hB33.c1528 hB33.c1529 hB34.c1535 hB34.c1539 hB34.c1540 hB34.c1551 hB34.c1562 hB34.c1563 hB33.c1503 hB33.c1505 hB34.c1531 c3824 hB8.c402 hB36.c1665 c3814
  have c3848 := r3848 P c3804 hB0.c12 hB0.c23 hB0.c6 hB0.c11 hB50.c2292 hB51.c2308 hB51.c2310 hB51.c2323 hB0.c5 hB50.c2256 hB54.c2452 hB62.c2816 hB54.c2456 hB51.c2331 hB52.c2347 hB51.c2333 hB52.c2349 hD2.c2994 hD2.c2995 hD2.c2996 hB50.c2294 hB51.c2321 c3846 hD3.c3024 hB50.c2266 hB51.c2312 hB51.c2297 hB50.c2283 hB50.c2289 hD7.c3187
  have c3849 := r3849 P hD13.c3797 c3822 hB33.c1488 c3811 hB33.c1491 hB36.c1665
  have c3850 := r3850 P hB0.c16 hB0.c17 hB0.c29 hB0.c30 hD10.c3436 hD11.c3447 hD11.c3454 hD11.c3458 hD1.c2960 hB1.c50 c3849 c3847 hB0.c12 hB0.c23 c3848 hB0.c6 hB29.c1340 hB0.c43 hB0.c5 hB0.c41 hB21.c959 hD3.c3027 hB37.c1671 c3816 hB0.c14 hD10.c3442 hD11.c3446 hD10.c3438 hD10.c3439 hD10.c3440 hD11.c3449 hD11.c3453 hD11.c3455 hD11.c3457 hB30.c1388 hB31.c1410 hB31.c1427 hD11.c3496 hD11.c3504 hD7.c3248 hD6.c3169 hB29.c1347
  have c3851 := r3851 P hB0.c23 hB0.c30 hD1.c2960 hB1.c50 hB29.c1340 hD10.c3436 hD11.c3455 hD10.c3438 hD11.c3457 hD10.c3442 hD11.c3453 hB30.c1388 hD10.c3440 hD11.c3454 hB31.c1427 hD11.c3458 hB31.c1410 hD11.c3447 hD11.c3446 hD11.c3449 hD10.c3439 hD7.c3248 hD2.c2970 hB0.c29 hB0.c13 hB0.c6 hB0.c43 c3837 hB43.c1979 hD12.c3624 c3828
  have c3852 := r3852 P c3801 hB0.c23 hB0.c30 hD1.c2960 hB1.c50 hB29.c1340 hD11.c3458 hD11.c3454 hD11.c3447 hD10.c3436 hB0.c13 hB0.c6 hB0.c5 hB0.c15 hB48.c2199 hB48.c2191 hD10.c3442 hD11.c3446 hD10.c3438 hD10.c3439 hD10.c3440 hD11.c3449 hD11.c3453 hD11.c3455 hD11.c3457 hB47.c2156 hB48.c2172 hB47.c2159 hB48.c2182 hB48.c2173 hB48.c2183 hB30.c1388 hB31.c1410 hB31.c1427 hD7.c3248 hB17.c769 c3851 c3848 hB61.c2779 hB61.c2782 hB21.c958 hD1.c2963 hD3.c3027
  have c3853 := r3853 P hB25.c1139 hB25.c1128 hD10.c3396 hD10.c3395 hD10.c3394 hD10.c3385 hD10.c3384 hB0.c41 hD10.c3390 hD10.c3387 hD10.c3391 hB23.c1039 hB23.c1044 hB23.c1045 hB23.c1050 hB23.c1056 hB23.c1057 hB23.c1061 hB23.c1066 hB23.c1067 hB23.c1075 hB25.c1136 hB24.c1125 hB25.c1130 hB24.c1101 hB24.c1110 hB24.c1115 hB25.c1126 hB25.c1137 hB24.c1109 hB24.c1088 hB24.c1094 hB24.c1095 hB22.c1017 hD8.c3276 hB12.c557 hD9.c3383
  have c3854 := r3854 P c3804 hB0.c6 hB0.c5 hB0.c23 hB51.c2321 hB50.c2294 hB0.c11 hD2.c2996 hD2.c2995 hD2.c2994 hB51.c2323 hB51.c2310 hB51.c2308 hB50.c2292 hB50.c2251 hB49.c2217 hB50.c2253 hB49.c2238 hB49.c2235 hB49.c2214 hB52.c2349 hB51.c2333 hB52.c2347 hB51.c2331 hB50.c2281 hB50.c2265 hB50.c2279 hB50.c2263 hB50.c2275 hB52.c2343 hB2.c123 hD7.c3187 hB50.c2267
  have c3855 := r3855 P c3804 c3807 c3810 c3806 c3803 c3808 hD13.c3800 hD13.c3799 c3805 c3809 c3802 hB0.c13 hB0.c6 hB0.c5 hB51.c2321 hB50.c2294 hB0.c11 hD2.c2996 hD2.c2995 hD2.c2994 hB51.c2323 hB51.c2310 hB51.c2308 hB50.c2292 hB52.c2349 hB51.c2333 hB52.c2347 hB51.c2331 hB0.c15 hB50.c2268 hB50.c2267 hB1.c61 hD7.c3187 hB52.c2342
  exact ⟨c3801, c3802, c3803, c3804, c3805, c3806, c3807, c3808, c3809, c3810, c3811, c3813, c3814, c3816, c3822, c3824, c3828, c3831, c3834, c3835, c3837, c3841, c3846, c3847, c3848, c3849, c3850, c3851, c3852, c3853, c3854, c3855⟩
end E827Upper.Ordinary.RUP
