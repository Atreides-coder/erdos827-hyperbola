module

public import Proof.E827UpperOrderGlobalRUPTypes

@[expose] public section

/-! Unit propagation, reconstructed from the LRAT hints. -/
namespace E827Upper.Ordinary.RUP
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option linter.unusedVariables false

private theorem r3039 (P : Nat → Prop)
    (c1629 : C1629 P)
    (c1658 : C1658 P)
    (c371 : C371 P)
    : C3039 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5 arg6 arg7 arg8 arg9 arg10 arg11 arg12 arg13 arg14 arg15 arg16 arg17 arg18 arg19 arg20
  have u0 : ¬ P 241 := fun opp => c1629 opp arg0 arg13
  have u1 : ¬ P 237 := fun opp => c1658 opp arg0 arg14
  exact c371 arg18 arg12 u1 arg8 arg19 arg11 u0 arg6 arg15 arg10 arg3 arg5 arg17 arg9 arg2 arg4 arg16 arg20 arg1 arg7

private theorem r3040 (P : Nat → Prop)
    (c3005 : C3005 P)
    (c3001 : C3001 P)
    (c10 : C10 P)
    (c15 : C15 P)
    (c11 : C11 P)
    (c1909 : C1909 P)
    (c1891 : C1891 P)
    (c2710 : C2710 P)
    (c2716 : C2716 P)
    (c278 : C278 P)
    : C3040 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5 arg6 arg7 arg8 arg9 arg10 arg11 arg12 arg13 arg14 arg15 arg16 arg17
  have u0 : P 19 := Classical.byContradiction fun opp => c3005 opp
  have u1 : P 18 := Classical.byContradiction fun opp => c3001 opp
  have u2 : P 7 := Classical.byContradiction fun opp => c10 arg17 opp
  have u3 : P 8 := Classical.byContradiction fun opp => c15 u2 opp
  have u4 : P 6 := Classical.byContradiction fun opp => c11 arg17 opp
  have u5 : ¬ P 175 := fun opp => c1909 opp u3 u4
  have u6 : ¬ P 179 := fun opp => c1891 opp u3 u4
  have u7 : ¬ P 189 := fun opp => c2710 opp arg0 u0 u2
  have u8 : ¬ P 185 := fun opp => c2716 opp arg0 u1 arg17
  exact c278 u5 arg12 arg2 arg11 u6 arg10 arg3 arg9 arg14 arg8 u8 arg5 arg13 arg7 u7 arg4 arg15 arg16 arg1 arg6

private theorem r3041 (P : Nat → Prop)
    (c3005 : C3005 P)
    (c1845 : C1845 P)
    (c2699 : C2699 P)
    (c278 : C278 P)
    : C3041 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5 arg6 arg7 arg8 arg9 arg10 arg11 arg12 arg13 arg14 arg15 arg16 arg17 arg18 arg19 arg20
  have u0 : P 19 := Classical.byContradiction fun opp => c3005 opp
  have u1 : ¬ P 189 := fun opp => c1845 opp arg0 u0
  have u2 : ¬ P 185 := fun opp => c2699 arg4 opp arg0 arg20
  exact c278 arg15 arg13 arg2 arg12 arg16 arg11 arg3 arg10 arg17 arg9 u2 arg6 arg14 arg8 u1 arg5 arg18 arg19 arg1 arg7

private theorem r3044 (P : Nat → Prop)
    (c3001 : C3001 P)
    (c3005 : C3005 P)
    (c2944 : C2944 P)
    (c3009 : C3009 P)
    (c3003 : C3003 P)
    (c3010 : C3010 P)
    (c3006 : C3006 P)
    (c3007 : C3007 P)
    (c35 : C35 P)
    (c1244 : C1244 P)
    (c519 : C519 P)
    (c516 : C516 P)
    (c513 : C513 P)
    (c510 : C510 P)
    (c508 : C508 P)
    (c507 : C507 P)
    (c504 : C504 P)
    (c501 : C501 P)
    (c498 : C498 P)
    (c502 : C502 P)
    (c496 : C496 P)
    (c525 : C525 P)
    (c51 : C51 P)
    (c882 : C882 P)
    (c653 : C653 P)
    (c656 : C656 P)
    (c659 : C659 P)
    (c662 : C662 P)
    (c663 : C663 P)
    (c665 : C665 P)
    (c668 : C668 P)
    (c671 : C671 P)
    (c674 : C674 P)
    (c675 : C675 P)
    (c680 : C680 P)
    (c651 : C651 P)
    (c657 : C657 P)
    (c726 : C726 P)
    (c878 : C878 P)
    (c919 : C919 P)
    (c938 : C938 P)
    (c1261 : C1261 P)
    (c650 : C650 P)
    (c495 : C495 P)
    (c732 : C732 P)
    : C3044 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5 arg6
  have u0 : P 18 := Classical.byContradiction fun opp => c3001 opp
  have u1 : P 19 := Classical.byContradiction fun opp => c3005 opp
  have u2 : P 34 := Classical.byContradiction fun opp => c2944 opp
  have u3 : P 29 := Classical.byContradiction fun opp => c3009 opp
  have u4 : P 28 := Classical.byContradiction fun opp => c3003 opp
  have u5 : ¬ P 427 := fun opp => c3010 opp
  have u6 : ¬ P 331 := fun opp => c3006 opp
  have u7 : ¬ P 327 := fun opp => c3007 opp
  have u8 : P 17 := Classical.byContradiction fun opp => c35 arg5 opp
  have u9 : ¬ P 332 := fun opp => c1244 opp u2 u8
  have u10 : ¬ P 330 := fun opp => c519 opp arg5 u8 u0 u1 u2
  have u11 : ¬ P 328 := fun opp => c516 opp arg5 u8 u0 u1 u2
  have u12 : ¬ P 326 := fun opp => c513 opp arg5 u8 u0 u1 u2
  have u13 : ¬ P 324 := fun opp => c510 opp arg5 u8 u0 u1 u2
  have u14 : ¬ P 323 := fun opp => c508 opp arg5 u8 u0 u1 u2
  have u15 : ¬ P 322 := fun opp => c507 opp arg5 u8 u0 u1 u2
  have u16 : ¬ P 320 := fun opp => c504 opp arg5 u8 u0 u1 u2
  have u17 : ¬ P 318 := fun opp => c501 opp arg5 u8 u0 u1 u2
  have u18 : ¬ P 316 := fun opp => c498 opp arg5 u8 u0 u1 u2
  have u19 : ¬ P 319 := fun opp => c502 opp arg5 u8 u0 u1 u2
  have u20 : ¬ P 315 := fun opp => c496 opp arg5 u8 u0 u1 u2
  have u21 : ¬ P 334 := fun opp => c525 opp arg5 u8 u0 u1 u2
  have u22 : P 27 := Classical.byContradiction fun opp => c51 arg6 opp
  have u23 : ¬ P 432 := fun opp => c882 opp u2 u22
  have u24 : ¬ P 416 := fun opp => c653 opp arg6 u22 u4 u3 u2
  have u25 : ¬ P 418 := fun opp => c656 opp arg6 u22 u4 u3 u2
  have u26 : ¬ P 420 := fun opp => c659 opp arg6 u22 u4 u3 u2
  have u27 : ¬ P 422 := fun opp => c662 opp arg6 u22 u4 u3 u2
  have u28 : ¬ P 423 := fun opp => c663 opp arg6 u22 u4 u3 u2
  have u29 : ¬ P 424 := fun opp => c665 opp arg6 u22 u4 u3 u2
  have u30 : ¬ P 426 := fun opp => c668 opp arg6 u22 u4 u3 u2
  have u31 : ¬ P 428 := fun opp => c671 opp arg6 u22 u4 u3 u2
  have u32 : ¬ P 430 := fun opp => c674 opp arg6 u22 u4 u3 u2
  have u33 : ¬ P 431 := fun opp => c675 opp arg6 u22 u4 u3 u2
  have u34 : ¬ P 434 := fun opp => c680 opp arg6 u22 u4 u3 u2
  have u35 : ¬ P 415 := fun opp => c651 opp arg6 u22 u4 u3 u2
  have u36 : ¬ P 419 := fun opp => c657 opp arg6 u22 u4 u3 u2
  have u37 : ¬ P 429 := fun opp => c726 opp arg0
  have u38 : ¬ P 433 := fun opp => c878 opp arg0 u2
  have u39 : ¬ P 425 := fun opp => c919 opp arg0 u3
  have u40 : ¬ P 421 := fun opp => c938 opp arg0 u4
  have u41 : ¬ P 329 := fun opp => c1261 opp arg0 arg4
  have u42 : P 417 := Classical.byContradiction fun opp => c650 u35 u24 opp u25 u36 u26 u40 u27 u28 u29 u39 u30 u5 u31 u37 u32 u33 u23 u38 u34
  have u43 : P 317 := Classical.byContradiction fun opp => c495 u20 u18 opp u17 u19 u16 arg2 u15 u14 u13 arg1 u12 u7 u11 u41 u10 u6 u9 arg3 u21
  exact c732 u42 u43

private theorem r3045 (P : Nat → Prop)
    (c42 : C42 P)
    (c45 : C45 P)
    (c50 : C50 P)
    (c57 : C57 P)
    (c51 : C51 P)
    (c46 : C46 P)
    (c43 : C43 P)
    (c563 : C563 P)
    (c587 : C587 P)
    (c581 : C581 P)
    (c578 : C578 P)
    (c575 : C575 P)
    (c572 : C572 P)
    (c569 : C569 P)
    (c566 : C566 P)
    (c560 : C560 P)
    (c1083 : C1083 P)
    (c1112 : C1112 P)
    (c1086 : C1086 P)
    (c1097 : C1097 P)
    (c1139 : C1139 P)
    (c1128 : C1128 P)
    (c988 : C988 P)
    (c989 : C989 P)
    (c557 : C557 P)
    : C3045 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5
  have u0 : P 23 := Classical.byContradiction fun opp => c42 arg5 opp
  have u1 : P 26 := Classical.byContradiction fun opp => c45 u0 opp
  have u2 : P 30 := Classical.byContradiction fun opp => c50 u1 opp
  have u3 : P 31 := Classical.byContradiction fun opp => c57 u2 opp
  have u4 : P 27 := Classical.byContradiction fun opp => c51 u1 opp
  have u5 : P 24 := Classical.byContradiction fun opp => c46 u0 opp
  have u6 : P 22 := Classical.byContradiction fun opp => c43 arg5 opp
  have u7 : ¬ P 358 := fun opp => c563 opp arg4 u6 u5 u4 u3
  have u8 : ¬ P 374 := fun opp => c587 opp arg4 u6 u5 u4 u3
  have u9 : ¬ P 370 := fun opp => c581 opp arg4 u6 u5 u4 u3
  have u10 : ¬ P 368 := fun opp => c578 opp arg4 u6 u5 u4 u3
  have u11 : ¬ P 366 := fun opp => c575 opp arg4 u6 u5 u4 u3
  have u12 : ¬ P 364 := fun opp => c572 opp arg4 u6 u5 u4 u3
  have u13 : ¬ P 362 := fun opp => c569 opp arg4 u6 u5 u4 u3
  have u14 : ¬ P 360 := fun opp => c566 opp arg4 u6 u5 u4 u3
  have u15 : ¬ P 356 := fun opp => c560 opp arg4 u6 u5 u4 u3
  have u16 : ¬ P 372 := fun opp => c1083 opp u3 u6
  have u17 : ¬ P 363 := fun opp => c1112 opp u4 u6
  have u18 : ¬ P 371 := fun opp => c1086 opp u4 u6
  have u19 : ¬ P 367 := fun opp => c1097 opp u4 u5
  have u20 : ¬ P 355 := fun opp => c1139 opp u5 u6
  have u21 : ¬ P 359 := fun opp => c1128 opp u5 u6
  have u22 : ¬ P 369 := fun opp => c988 arg0 opp u2
  have u23 : ¬ P 365 := fun opp => c989 arg0 opp u2
  exact c557 u20 u15 arg3 u7 u21 u14 arg2 u13 u17 u12 u23 u11 u19 u10 u22 u9 u18 u16 arg1 u8

private theorem r3050 (P : Nat → Prop)
    (c3000 : C3000 P)
    (c3003 : C3003 P)
    (c2943 : C2943 P)
    (c3009 : C3009 P)
    (c3014 : C3014 P)
    (c2944 : C2944 P)
    (c3010 : C3010 P)
    (c19 : C19 P)
    (c41 : C41 P)
    (c42 : C42 P)
    (c45 : C45 P)
    (c51 : C51 P)
    (c882 : C882 P)
    (c46 : C46 P)
    (c997 : C997 P)
    (c976 : C976 P)
    (c975 : C975 P)
    (c653 : C653 P)
    (c656 : C656 P)
    (c659 : C659 P)
    (c662 : C662 P)
    (c663 : C663 P)
    (c665 : C665 P)
    (c668 : C668 P)
    (c671 : C671 P)
    (c674 : C674 P)
    (c675 : C675 P)
    (c680 : C680 P)
    (c651 : C651 P)
    (c657 : C657 P)
    (c50 : C50 P)
    (c626 : C626 P)
    (c620 : C620 P)
    (c643 : C643 P)
    (c640 : C640 P)
    (c637 : C637 P)
    (c634 : C634 P)
    (c631 : C631 P)
    (c628 : C628 P)
    (c625 : C625 P)
    (c622 : C622 P)
    (c649 : C649 P)
    (c43 : C43 P)
    (c20 : C20 P)
    (c22 : C22 P)
    (c732 : C732 P)
    (c933 : C933 P)
    (c999 : C999 P)
    (c1006 : C1006 P)
    (c3038 : C3038 P)
    (c619 : C619 P)
    (c909 : C909 P)
    (c987 : C987 P)
    (c3045 : C3045 P)
    (c725 : C725 P)
    (c866 : C866 P)
    (c650 : C650 P)
    : C3050 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5 arg6
  have u0 : P 25 := Classical.byContradiction fun opp => c3000 opp
  have u1 : P 28 := Classical.byContradiction fun opp => c3003 opp
  have u2 : P 33 := Classical.byContradiction fun opp => c2943 opp
  have u3 : P 29 := Classical.byContradiction fun opp => c3009 opp
  have u4 : ¬ P 407 := fun opp => c3014 opp
  have u5 : P 34 := Classical.byContradiction fun opp => c2944 opp
  have u6 : ¬ P 427 := fun opp => c3010 opp
  have u7 : P 20 := Classical.byContradiction fun opp => c19 arg6 opp
  have u8 : P 21 := Classical.byContradiction fun opp => c41 u7 opp
  have u9 : P 23 := Classical.byContradiction fun opp => c42 u8 opp
  have u10 : P 26 := Classical.byContradiction fun opp => c45 u9 opp
  have u11 : P 27 := Classical.byContradiction fun opp => c51 u10 opp
  have u12 : ¬ P 432 := fun opp => c882 opp u5 u11
  have u13 : P 24 := Classical.byContradiction fun opp => c46 u9 opp
  have u14 : ¬ P 403 := fun opp => c997 opp u3 u13
  have u15 : ¬ P 411 := fun opp => c976 opp u3 u13
  have u16 : ¬ P 412 := fun opp => c975 opp u2 u13
  have u17 : ¬ P 416 := fun opp => c653 opp u10 u11 u1 u3 u5
  have u18 : ¬ P 418 := fun opp => c656 opp u10 u11 u1 u3 u5
  have u19 : ¬ P 420 := fun opp => c659 opp u10 u11 u1 u3 u5
  have u20 : ¬ P 422 := fun opp => c662 opp u10 u11 u1 u3 u5
  have u21 : ¬ P 423 := fun opp => c663 opp u10 u11 u1 u3 u5
  have u22 : ¬ P 424 := fun opp => c665 opp u10 u11 u1 u3 u5
  have u23 : ¬ P 426 := fun opp => c668 opp u10 u11 u1 u3 u5
  have u24 : ¬ P 428 := fun opp => c671 opp u10 u11 u1 u3 u5
  have u25 : ¬ P 430 := fun opp => c674 opp u10 u11 u1 u3 u5
  have u26 : ¬ P 431 := fun opp => c675 opp u10 u11 u1 u3 u5
  have u27 : ¬ P 434 := fun opp => c680 opp u10 u11 u1 u3 u5
  have u28 : ¬ P 415 := fun opp => c651 opp u10 u11 u1 u3 u5
  have u29 : ¬ P 419 := fun opp => c657 opp u10 u11 u1 u3 u5
  have u30 : P 30 := Classical.byContradiction fun opp => c50 u10 opp
  have u31 : ¬ P 399 := fun opp => c626 opp u9 u13 u0 u3 u2
  have u32 : ¬ P 395 := fun opp => c620 opp u9 u13 u0 u3 u2
  have u33 : ¬ P 410 := fun opp => c643 opp u9 u13 u0 u3 u2
  have u34 : ¬ P 408 := fun opp => c640 opp u9 u13 u0 u3 u2
  have u35 : ¬ P 406 := fun opp => c637 opp u9 u13 u0 u3 u2
  have u36 : ¬ P 404 := fun opp => c634 opp u9 u13 u0 u3 u2
  have u37 : ¬ P 402 := fun opp => c631 opp u9 u13 u0 u3 u2
  have u38 : ¬ P 400 := fun opp => c628 opp u9 u13 u0 u3 u2
  have u39 : ¬ P 398 := fun opp => c625 opp u9 u13 u0 u3 u2
  have u40 : ¬ P 396 := fun opp => c622 opp u9 u13 u0 u3 u2
  have u41 : ¬ P 414 := fun opp => c649 opp u9 u13 u0 u3 u2
  have u42 : P 22 := Classical.byContradiction fun opp => c43 u8 opp
  have u43 : P 11 := Classical.byContradiction fun opp => c20 arg6 opp
  have u44 : P 13 := Classical.byContradiction fun opp => c22 u43 opp
  have u45 : ¬ P 417 := fun opp => c732 opp arg0
  have u46 : ¬ P 421 := fun opp => c933 opp arg0 u10
  have u47 : ¬ P 401 := fun opp => c999 opp arg0 u42
  have u48 : ¬ P 397 := fun opp => c1006 opp arg0 u42
  have u49 : ¬ P 357 := fun opp => c3038 opp arg1 u47 arg2 arg3 arg4 arg5 u7 u44 u8
  have u50 : P 405 := Classical.byContradiction fun opp => c619 u32 u40 u48 u39 u31 u38 u47 u37 u14 u36 opp u35 u4 u34 arg3 u33 u15 u16 arg5 u41
  have u51 : ¬ P 425 := fun opp => c909 opp u50 u30
  have u52 : ¬ P 373 := fun opp => c987 u50 opp arg0
  have u53 : P 361 := Classical.byContradiction fun opp => c3045 u50 u52 opp u49 u7 u8
  have u54 : ¬ P 429 := fun opp => c725 opp u53
  have u55 : ¬ P 433 := fun opp => c866 opp u53 u5
  exact c650 u28 u17 u45 u18 u29 u19 u46 u20 u21 u22 u51 u23 u6 u24 u54 u25 u26 u12 u55 u27

private theorem r3053 (P : Nat → Prop)
    (c3001 : C3001 P)
    (c3003 : C3003 P)
    (c2943 : C2943 P)
    (c3009 : C3009 P)
    (c3005 : C3005 P)
    (c8 : C8 P)
    (c10 : C10 P)
    (c15 : C15 P)
    (c17 : C17 P)
    (c370 : C370 P)
    (c364 : C364 P)
    (c358 : C358 P)
    (c346 : C346 P)
    (c355 : C355 P)
    (c7 : C7 P)
    (c19 : C19 P)
    (c41 : C41 P)
    (c42 : C42 P)
    (c2571 : C2571 P)
    (c1695 : C1695 P)
    (c1683 : C1683 P)
    (c1709 : C1709 P)
    (c1300 : C1300 P)
    (c361 : C361 P)
    (c1679 : C1679 P)
    (c343 : C343 P)
    (c1732 : C1732 P)
    (c349 : C349 P)
    (c1720 : C1720 P)
    (c46 : C46 P)
    (c1347 : C1347 P)
    (c352 : C352 P)
    (c1299 : C1299 P)
    (c340 : C340 P)
    (c1715 : C1715 P)
    (c11 : C11 P)
    (c2554 : C2554 P)
    (c1303 : C1303 P)
    (c1348 : C1348 P)
    (c45 : C45 P)
    (c50 : C50 P)
    (c57 : C57 P)
    (c1345 : C1345 P)
    (c768 : C768 P)
    (c20 : C20 P)
    (c22 : C22 P)
    (c27 : C27 P)
    (c395 : C395 P)
    (c389 : C389 P)
    (c383 : C383 P)
    (c401 : C401 P)
    (c377 : C377 P)
    (c392 : C392 P)
    (c386 : C386 P)
    (c380 : C380 P)
    (c374 : C374 P)
    (c1581 : C1581 P)
    (c51 : C51 P)
    (c35 : C35 P)
    (c302 : C302 P)
    (c296 : C296 P)
    (c308 : C308 P)
    (c299 : C299 P)
    (c297 : C297 P)
    (c293 : C293 P)
    (c290 : C290 P)
    (c287 : C287 P)
    (c284 : C284 P)
    (c281 : C281 P)
    (c305 : C305 P)
    (c1878 : C1878 P)
    (c1837 : C1837 P)
    (c277 : C277 P)
    (c271 : C271 P)
    (c268 : C268 P)
    (c265 : C265 P)
    (c262 : C262 P)
    (c259 : C259 P)
    (c256 : C256 P)
    (c253 : C253 P)
    (c250 : C250 P)
    (c274 : C274 P)
    (c1945 : C1945 P)
    (c1959 : C1959 P)
    (c1927 : C1927 P)
    (c1619 : C1619 P)
    (c1583 : C1583 P)
    (c1599 : C1599 P)
    (c1668 : C1668 P)
    (c1642 : C1642 P)
    (c1909 : C1909 P)
    (c1891 : C1891 P)
    (c1986 : C1986 P)
    (c1970 : C1970 P)
    (c3040 : C3040 P)
    (c278 : C278 P)
    (c1844 : C1844 P)
    (c1845 : C1845 P)
    (c2639 : C2639 P)
    (c247 : C247 P)
    (c3039 : C3039 P)
    : C3053 P := by
  intro arg0 arg1 arg2 arg3 arg4
  have u0 : P 18 := Classical.byContradiction fun opp => c3001 opp
  have u1 : P 28 := Classical.byContradiction fun opp => c3003 opp
  have u2 : P 33 := Classical.byContradiction fun opp => c2943 opp
  have u3 : P 29 := Classical.byContradiction fun opp => c3009 opp
  have u4 : P 19 := Classical.byContradiction fun opp => c3005 opp
  have u5 : P 5 := Classical.byContradiction fun opp => c8 arg4 opp
  have u6 : P 7 := Classical.byContradiction fun opp => c10 u5 opp
  have u7 : P 8 := Classical.byContradiction fun opp => c15 u6 opp
  have u8 : P 9 := Classical.byContradiction fun opp => c17 u7 opp
  have u9 : ¬ P 234 := fun opp => c370 opp u6 u7 u8 u4 u3
  have u10 : ¬ P 230 := fun opp => c364 opp u6 u7 u8 u4 u3
  have u11 : ¬ P 226 := fun opp => c358 opp u6 u7 u8 u4 u3
  have u12 : ¬ P 218 := fun opp => c346 opp u6 u7 u8 u4 u3
  have u13 : ¬ P 224 := fun opp => c355 opp u6 u7 u8 u4 u3
  have u14 : P 10 := Classical.byContradiction fun opp => c7 arg4 opp
  have u15 : P 20 := Classical.byContradiction fun opp => c19 u14 opp
  have u16 : P 21 := Classical.byContradiction fun opp => c41 u15 opp
  have u17 : P 23 := Classical.byContradiction fun opp => c42 u16 opp
  have u18 : ¬ P 229 := fun opp => c2571 arg3 opp u2 u17
  have u19 : ¬ P 227 := fun opp => c1695 opp u4 u8
  have u20 : ¬ P 231 := fun opp => c1683 opp u4 u7
  have u21 : ¬ P 223 := fun opp => c1709 opp u4 u7
  have u22 : ¬ P 217 := fun opp => c1300 arg2 opp u6
  have u23 : ¬ P 228 := fun opp => c361 opp u6 u7 u8 u4 u3
  have u24 : ¬ P 232 := fun opp => c1679 opp u3 u7
  have u25 : ¬ P 216 := fun opp => c343 opp u6 u7 u8 u4 u3
  have u26 : ¬ P 215 := fun opp => c1732 opp u8 u7
  have u27 : ¬ P 220 := fun opp => c349 opp u6 u7 u8 u4 u3
  have u28 : ¬ P 219 := fun opp => c1720 opp u8 u7
  have u29 : P 24 := Classical.byContradiction fun opp => c46 u17 opp
  have u30 : ¬ P 233 := fun opp => c1347 arg3 opp u29
  have u31 : ¬ P 222 := fun opp => c352 opp u6 u7 u8 u4 u3
  have u32 : ¬ P 225 := fun opp => c1299 arg2 opp u7
  have u33 : P 221 := Classical.byContradiction fun opp => c340 u26 u25 u22 u12 u28 u27 opp u31 u21 u13 u32 u11 u19 u23 u18 u10 u20 u24 u30 u9
  have u34 : ¬ P 185 := fun opp => c1715 u33 opp u8
  have u35 : P 6 := Classical.byContradiction fun opp => c11 u5 opp
  have u36 : ¬ P 177 := fun opp => c2554 arg2 opp u1 u35
  have u37 : ¬ P 181 := fun opp => c1303 arg2 opp u0
  have u38 : ¬ P 165 := fun opp => c1348 arg3 opp u29
  have u39 : P 26 := Classical.byContradiction fun opp => c45 u17 opp
  have u40 : P 30 := Classical.byContradiction fun opp => c50 u39 opp
  have u41 : P 31 := Classical.byContradiction fun opp => c57 u40 opp
  have u42 : ¬ P 249 := fun opp => c1345 arg3 opp u41
  have u43 : ¬ P 245 := fun opp => c768 arg3 opp
  have u44 : P 11 := Classical.byContradiction fun opp => c20 u14 opp
  have u45 : P 13 := Classical.byContradiction fun opp => c22 u44 opp
  have u46 : P 16 := Classical.byContradiction fun opp => c27 u45 opp
  have u47 : ¬ P 250 := fun opp => c395 opp u14 u44 u45 u46 u40
  have u48 : ¬ P 246 := fun opp => c389 opp u14 u44 u45 u46 u40
  have u49 : ¬ P 242 := fun opp => c383 opp u14 u44 u45 u46 u40
  have u50 : ¬ P 254 := fun opp => c401 opp u14 u44 u45 u46 u40
  have u51 : ¬ P 238 := fun opp => c377 opp u14 u44 u45 u46 u40
  have u52 : ¬ P 248 := fun opp => c392 opp u14 u44 u45 u46 u40
  have u53 : ¬ P 244 := fun opp => c386 opp u14 u44 u45 u46 u40
  have u54 : ¬ P 240 := fun opp => c380 opp u14 u44 u45 u46 u40
  have u55 : ¬ P 236 := fun opp => c374 opp u14 u44 u45 u46 u40
  have u56 : ¬ P 252 := fun opp => c1581 opp u40 u44
  have u57 : P 27 := Classical.byContradiction fun opp => c51 u39 opp
  have u58 : P 17 := Classical.byContradiction fun opp => c35 u46 opp
  have u59 : ¬ P 190 := fun opp => c302 opp arg4 u35 u7 u58 u57
  have u60 : ¬ P 186 := fun opp => c296 opp arg4 u35 u7 u58 u57
  have u61 : ¬ P 194 := fun opp => c308 opp arg4 u35 u7 u58 u57
  have u62 : ¬ P 188 := fun opp => c299 opp arg4 u35 u7 u58 u57
  have u63 : ¬ P 187 := fun opp => c297 opp arg4 u35 u7 u58 u57
  have u64 : ¬ P 184 := fun opp => c293 opp arg4 u35 u7 u58 u57
  have u65 : ¬ P 182 := fun opp => c290 opp arg4 u35 u7 u58 u57
  have u66 : ¬ P 180 := fun opp => c287 opp arg4 u35 u7 u58 u57
  have u67 : ¬ P 178 := fun opp => c284 opp arg4 u35 u7 u58 u57
  have u68 : ¬ P 176 := fun opp => c281 opp arg4 u35 u7 u58 u57
  have u69 : ¬ P 192 := fun opp => c305 opp arg4 u35 u7 u58 u57
  have u70 : ¬ P 183 := fun opp => c1878 opp u58 u35
  have u71 : ¬ P 191 := fun opp => c1837 opp u58 u35
  have u72 : ¬ P 174 := fun opp => c277 opp arg4 u5 u6 u46 u39
  have u73 : ¬ P 170 := fun opp => c271 opp arg4 u5 u6 u46 u39
  have u74 : ¬ P 168 := fun opp => c268 opp arg4 u5 u6 u46 u39
  have u75 : ¬ P 166 := fun opp => c265 opp arg4 u5 u6 u46 u39
  have u76 : ¬ P 164 := fun opp => c262 opp arg4 u5 u6 u46 u39
  have u77 : ¬ P 162 := fun opp => c259 opp arg4 u5 u6 u46 u39
  have u78 : ¬ P 160 := fun opp => c256 opp arg4 u5 u6 u46 u39
  have u79 : ¬ P 158 := fun opp => c253 opp arg4 u5 u6 u46 u39
  have u80 : ¬ P 156 := fun opp => c250 opp arg4 u5 u6 u46 u39
  have u81 : ¬ P 172 := fun opp => c274 opp arg4 u5 u6 u46 u39
  have u82 : ¬ P 167 := fun opp => c1945 opp u46 u6
  have u83 : ¬ P 163 := fun opp => c1959 opp u46 u5
  have u84 : ¬ P 171 := fun opp => c1927 opp u46 u5
  have u85 : ¬ P 243 := fun opp => c1619 opp u46 u44
  have u86 : ¬ P 251 := fun opp => c1583 opp u46 u44
  have u87 : ¬ P 247 := fun opp => c1599 opp u46 u45
  have u88 : ¬ P 235 := fun opp => c1668 opp u45 u44
  have u89 : ¬ P 239 := fun opp => c1642 opp u45 u44
  have u90 : ¬ P 175 := fun opp => c1909 opp u7 u35
  have u91 : ¬ P 179 := fun opp => c1891 opp u7 u35
  have u92 : ¬ P 155 := fun opp => c1986 opp u6 u5
  have u93 : ¬ P 159 := fun opp => c1970 opp u6 u5
  have u94 : ¬ P 161 := fun opp => c3040 opp arg0 u36 u37 u59 u60 u61 u62 u64 u65 u66 u67 u68 u63 u70 u71 u69 u5
  have u95 : P 189 := Classical.byContradiction fun opp => c278 u90 u68 u36 u67 u91 u66 u37 u65 u70 u64 u34 u60 u63 u62 opp u59 u71 u69 arg0 u61
  have u96 : ¬ P 173 := fun opp => c1844 u95 opp u4
  have u97 : ¬ P 169 := fun opp => c1845 u95 opp u4
  have u98 : ¬ P 253 := fun opp => c2639 opp u95 u16 u4
  have u99 : P 157 := Classical.byContradiction fun opp => c247 u92 u80 opp u79 u93 u78 u94 u77 u83 u76 u38 u75 u82 u74 u97 u73 u84 u81 u96 u72
  exact c3039 u99 u98 u42 u43 u47 u48 u49 u50 u51 u52 u53 u54 u55 arg4 arg1 u85 u86 u87 u88 u89 u56

private theorem r3054 (P : Nat → Prop)
    (c3001 : C3001 P)
    (c3003 : C3003 P)
    (c3005 : C3005 P)
    (c11 : C11 P)
    (c10 : C10 P)
    (c15 : C15 P)
    (c17 : C17 P)
    (c333 : C333 P)
    (c327 : C327 P)
    (c321 : C321 P)
    (c315 : C315 P)
    (c330 : C330 P)
    (c324 : C324 P)
    (c318 : C318 P)
    (c312 : C312 P)
    (c339 : C339 P)
    (c316 : C316 P)
    (c310 : C310 P)
    (c1770 : C1770 P)
    (c1783 : C1783 P)
    (c1752 : C1752 P)
    (c1747 : C1747 P)
    (c1741 : C1741 P)
    (c1758 : C1758 P)
    (c309 : C309 P)
    : C3054 P := by
  intro arg0 arg1 arg2 arg3 arg4
  have u0 : P 18 := Classical.byContradiction fun opp => c3001 opp
  have u1 : P 28 := Classical.byContradiction fun opp => c3003 opp
  have u2 : P 19 := Classical.byContradiction fun opp => c3005 opp
  have u3 : P 6 := Classical.byContradiction fun opp => c11 arg4 opp
  have u4 : P 7 := Classical.byContradiction fun opp => c10 arg4 opp
  have u5 : P 8 := Classical.byContradiction fun opp => c15 u4 opp
  have u6 : P 9 := Classical.byContradiction fun opp => c17 u5 opp
  have u7 : ¬ P 210 := fun opp => c333 opp arg4 u3 u6 u0 u1
  have u8 : ¬ P 206 := fun opp => c327 opp arg4 u3 u6 u0 u1
  have u9 : ¬ P 202 := fun opp => c321 opp arg4 u3 u6 u0 u1
  have u10 : ¬ P 198 := fun opp => c315 opp arg4 u3 u6 u0 u1
  have u11 : ¬ P 208 := fun opp => c330 opp arg4 u3 u6 u0 u1
  have u12 : ¬ P 204 := fun opp => c324 opp arg4 u3 u6 u0 u1
  have u13 : ¬ P 200 := fun opp => c318 opp arg4 u3 u6 u0 u1
  have u14 : ¬ P 196 := fun opp => c312 opp arg4 u3 u6 u0 u1
  have u15 : ¬ P 214 := fun opp => c339 opp arg4 u3 u6 u0 u1
  have u16 : ¬ P 199 := fun opp => c316 opp arg4 u3 u6 u0 u1
  have u17 : ¬ P 195 := fun opp => c310 opp arg4 u3 u6 u0 u1
  have u18 : ¬ P 207 := fun opp => c1770 opp u0 u6
  have u19 : ¬ P 203 := fun opp => c1783 opp u0 u3
  have u20 : ¬ P 211 := fun opp => c1752 opp u0 u3
  have u21 : ¬ P 212 := fun opp => c1747 opp u1 u3
  have u22 : ¬ P 213 := fun opp => c1741 opp arg0 u2
  have u23 : ¬ P 209 := fun opp => c1758 opp arg0 u2
  exact c309 u17 u14 arg1 u10 u16 u13 arg2 u9 u19 u12 arg3 u8 u18 u11 u23 u7 u20 u21 u22 u15

private theorem r3055 (P : Nat → Prop)
    (c3009 : C3009 P)
    (c2943 : C2943 P)
    (c3001 : C3001 P)
    (c3003 : C3003 P)
    (c3005 : C3005 P)
    (c7 : C7 P)
    (c19 : C19 P)
    (c41 : C41 P)
    (c42 : C42 P)
    (c2571 : C2571 P)
    (c46 : C46 P)
    (c1348 : C1348 P)
    (c1347 : C1347 P)
    (c45 : C45 P)
    (c50 : C50 P)
    (c57 : C57 P)
    (c1345 : C1345 P)
    (c768 : C768 P)
    (c20 : C20 P)
    (c22 : C22 P)
    (c27 : C27 P)
    (c395 : C395 P)
    (c389 : C389 P)
    (c383 : C383 P)
    (c401 : C401 P)
    (c377 : C377 P)
    (c392 : C392 P)
    (c386 : C386 P)
    (c380 : C380 P)
    (c374 : C374 P)
    (c1581 : C1581 P)
    (c51 : C51 P)
    (c8 : C8 P)
    (c11 : C11 P)
    (c10 : C10 P)
    (c15 : C15 P)
    (c35 : C35 P)
    (c302 : C302 P)
    (c296 : C296 P)
    (c308 : C308 P)
    (c299 : C299 P)
    (c297 : C297 P)
    (c293 : C293 P)
    (c290 : C290 P)
    (c287 : C287 P)
    (c284 : C284 P)
    (c281 : C281 P)
    (c305 : C305 P)
    (c1878 : C1878 P)
    (c1837 : C1837 P)
    (c17 : C17 P)
    (c364 : C364 P)
    (c358 : C358 P)
    (c352 : C352 P)
    (c346 : C346 P)
    (c361 : C361 P)
    (c355 : C355 P)
    (c349 : C349 P)
    (c343 : C343 P)
    (c370 : C370 P)
    (c1695 : C1695 P)
    (c277 : C277 P)
    (c271 : C271 P)
    (c268 : C268 P)
    (c265 : C265 P)
    (c262 : C262 P)
    (c259 : C259 P)
    (c256 : C256 P)
    (c253 : C253 P)
    (c250 : C250 P)
    (c274 : C274 P)
    (c1945 : C1945 P)
    (c1959 : C1959 P)
    (c1927 : C1927 P)
    (c1619 : C1619 P)
    (c1583 : C1583 P)
    (c1732 : C1732 P)
    (c1720 : C1720 P)
    (c1709 : C1709 P)
    (c1683 : C1683 P)
    (c1679 : C1679 P)
    (c1599 : C1599 P)
    (c1668 : C1668 P)
    (c1642 : C1642 P)
    (c1909 : C1909 P)
    (c1891 : C1891 P)
    (c1986 : C1986 P)
    (c1970 : C1970 P)
    (c1299 : C1299 P)
    (c1300 : C1300 P)
    (c1301 : C1301 P)
    (c1302 : C1302 P)
    (c1303 : C1303 P)
    (c2553 : C2553 P)
    (c2554 : C2554 P)
    (c340 : C340 P)
    (c1715 : C1715 P)
    (c3054 : C3054 P)
    (c3040 : C3040 P)
    (c278 : C278 P)
    (c3053 : C3053 P)
    (c1844 : C1844 P)
    (c1845 : C1845 P)
    (c2639 : C2639 P)
    (c247 : C247 P)
    (c1629 : C1629 P)
    (c1659 : C1659 P)
    (c371 : C371 P)
    : C3055 P := by
  intro arg0 arg1 arg2
  have u0 : P 29 := Classical.byContradiction fun opp => c3009 opp
  have u1 : P 33 := Classical.byContradiction fun opp => c2943 opp
  have u2 : P 18 := Classical.byContradiction fun opp => c3001 opp
  have u3 : P 28 := Classical.byContradiction fun opp => c3003 opp
  have u4 : P 19 := Classical.byContradiction fun opp => c3005 opp
  have u5 : P 10 := Classical.byContradiction fun opp => c7 arg2 opp
  have u6 : P 20 := Classical.byContradiction fun opp => c19 u5 opp
  have u7 : P 21 := Classical.byContradiction fun opp => c41 u6 opp
  have u8 : P 23 := Classical.byContradiction fun opp => c42 u7 opp
  have u9 : ¬ P 229 := fun opp => c2571 arg1 opp u1 u8
  have u10 : P 24 := Classical.byContradiction fun opp => c46 u8 opp
  have u11 : ¬ P 165 := fun opp => c1348 arg1 opp u10
  have u12 : ¬ P 233 := fun opp => c1347 arg1 opp u10
  have u13 : P 26 := Classical.byContradiction fun opp => c45 u8 opp
  have u14 : P 30 := Classical.byContradiction fun opp => c50 u13 opp
  have u15 : P 31 := Classical.byContradiction fun opp => c57 u14 opp
  have u16 : ¬ P 249 := fun opp => c1345 arg1 opp u15
  have u17 : ¬ P 245 := fun opp => c768 arg1 opp
  have u18 : P 11 := Classical.byContradiction fun opp => c20 u5 opp
  have u19 : P 13 := Classical.byContradiction fun opp => c22 u18 opp
  have u20 : P 16 := Classical.byContradiction fun opp => c27 u19 opp
  have u21 : ¬ P 250 := fun opp => c395 opp u5 u18 u19 u20 u14
  have u22 : ¬ P 246 := fun opp => c389 opp u5 u18 u19 u20 u14
  have u23 : ¬ P 242 := fun opp => c383 opp u5 u18 u19 u20 u14
  have u24 : ¬ P 254 := fun opp => c401 opp u5 u18 u19 u20 u14
  have u25 : ¬ P 238 := fun opp => c377 opp u5 u18 u19 u20 u14
  have u26 : ¬ P 248 := fun opp => c392 opp u5 u18 u19 u20 u14
  have u27 : ¬ P 244 := fun opp => c386 opp u5 u18 u19 u20 u14
  have u28 : ¬ P 240 := fun opp => c380 opp u5 u18 u19 u20 u14
  have u29 : ¬ P 236 := fun opp => c374 opp u5 u18 u19 u20 u14
  have u30 : ¬ P 252 := fun opp => c1581 opp u14 u18
  have u31 : P 27 := Classical.byContradiction fun opp => c51 u13 opp
  have u32 : P 5 := Classical.byContradiction fun opp => c8 arg2 opp
  have u33 : P 6 := Classical.byContradiction fun opp => c11 u32 opp
  have u34 : P 7 := Classical.byContradiction fun opp => c10 u32 opp
  have u35 : P 8 := Classical.byContradiction fun opp => c15 u34 opp
  have u36 : P 17 := Classical.byContradiction fun opp => c35 u20 opp
  have u37 : ¬ P 190 := fun opp => c302 opp arg2 u33 u35 u36 u31
  have u38 : ¬ P 186 := fun opp => c296 opp arg2 u33 u35 u36 u31
  have u39 : ¬ P 194 := fun opp => c308 opp arg2 u33 u35 u36 u31
  have u40 : ¬ P 188 := fun opp => c299 opp arg2 u33 u35 u36 u31
  have u41 : ¬ P 187 := fun opp => c297 opp arg2 u33 u35 u36 u31
  have u42 : ¬ P 184 := fun opp => c293 opp arg2 u33 u35 u36 u31
  have u43 : ¬ P 182 := fun opp => c290 opp arg2 u33 u35 u36 u31
  have u44 : ¬ P 180 := fun opp => c287 opp arg2 u33 u35 u36 u31
  have u45 : ¬ P 178 := fun opp => c284 opp arg2 u33 u35 u36 u31
  have u46 : ¬ P 176 := fun opp => c281 opp arg2 u33 u35 u36 u31
  have u47 : ¬ P 192 := fun opp => c305 opp arg2 u33 u35 u36 u31
  have u48 : ¬ P 183 := fun opp => c1878 opp u36 u33
  have u49 : ¬ P 191 := fun opp => c1837 opp u36 u33
  have u50 : P 9 := Classical.byContradiction fun opp => c17 u35 opp
  have u51 : ¬ P 230 := fun opp => c364 opp u34 u35 u50 u4 u0
  have u52 : ¬ P 226 := fun opp => c358 opp u34 u35 u50 u4 u0
  have u53 : ¬ P 222 := fun opp => c352 opp u34 u35 u50 u4 u0
  have u54 : ¬ P 218 := fun opp => c346 opp u34 u35 u50 u4 u0
  have u55 : ¬ P 228 := fun opp => c361 opp u34 u35 u50 u4 u0
  have u56 : ¬ P 224 := fun opp => c355 opp u34 u35 u50 u4 u0
  have u57 : ¬ P 220 := fun opp => c349 opp u34 u35 u50 u4 u0
  have u58 : ¬ P 216 := fun opp => c343 opp u34 u35 u50 u4 u0
  have u59 : ¬ P 234 := fun opp => c370 opp u34 u35 u50 u4 u0
  have u60 : ¬ P 227 := fun opp => c1695 opp u4 u50
  have u61 : ¬ P 174 := fun opp => c277 opp arg2 u32 u34 u20 u13
  have u62 : ¬ P 170 := fun opp => c271 opp arg2 u32 u34 u20 u13
  have u63 : ¬ P 168 := fun opp => c268 opp arg2 u32 u34 u20 u13
  have u64 : ¬ P 166 := fun opp => c265 opp arg2 u32 u34 u20 u13
  have u65 : ¬ P 164 := fun opp => c262 opp arg2 u32 u34 u20 u13
  have u66 : ¬ P 162 := fun opp => c259 opp arg2 u32 u34 u20 u13
  have u67 : ¬ P 160 := fun opp => c256 opp arg2 u32 u34 u20 u13
  have u68 : ¬ P 158 := fun opp => c253 opp arg2 u32 u34 u20 u13
  have u69 : ¬ P 156 := fun opp => c250 opp arg2 u32 u34 u20 u13
  have u70 : ¬ P 172 := fun opp => c274 opp arg2 u32 u34 u20 u13
  have u71 : ¬ P 167 := fun opp => c1945 opp u20 u34
  have u72 : ¬ P 163 := fun opp => c1959 opp u20 u32
  have u73 : ¬ P 171 := fun opp => c1927 opp u20 u32
  have u74 : ¬ P 243 := fun opp => c1619 opp u20 u18
  have u75 : ¬ P 251 := fun opp => c1583 opp u20 u18
  have u76 : ¬ P 215 := fun opp => c1732 opp u50 u35
  have u77 : ¬ P 219 := fun opp => c1720 opp u50 u35
  have u78 : ¬ P 223 := fun opp => c1709 opp u4 u35
  have u79 : ¬ P 231 := fun opp => c1683 opp u4 u35
  have u80 : ¬ P 232 := fun opp => c1679 opp u0 u35
  have u81 : ¬ P 247 := fun opp => c1599 opp u20 u19
  have u82 : ¬ P 235 := fun opp => c1668 opp u19 u18
  have u83 : ¬ P 239 := fun opp => c1642 opp u19 u18
  have u84 : ¬ P 175 := fun opp => c1909 opp u35 u33
  have u85 : ¬ P 179 := fun opp => c1891 opp u35 u33
  have u86 : ¬ P 155 := fun opp => c1986 opp u34 u32
  have u87 : ¬ P 159 := fun opp => c1970 opp u34 u32
  have u88 : ¬ P 225 := fun opp => c1299 arg0 opp u35
  have u89 : ¬ P 217 := fun opp => c1300 arg0 opp u34
  have u90 : ¬ P 205 := fun opp => c1301 arg0 opp u13
  have u91 : ¬ P 201 := fun opp => c1302 arg0 opp u36
  have u92 : ¬ P 181 := fun opp => c1303 arg0 opp u2
  have u93 : ¬ P 197 := fun opp => c2553 arg0 opp u31 u33
  have u94 : ¬ P 177 := fun opp => c2554 arg0 opp u3 u33
  have u95 : P 221 := Classical.byContradiction fun opp => c340 u76 u58 u89 u54 u77 u57 opp u53 u78 u56 u88 u52 u60 u55 u9 u51 u79 u80 u12 u59
  have u96 : ¬ P 185 := fun opp => c1715 u95 opp u50
  have u97 : ¬ P 193 := fun opp => c3054 opp u93 u91 u90 u32
  have u98 : ¬ P 161 := fun opp => c3040 opp u97 u94 u92 u37 u38 u39 u40 u42 u43 u44 u45 u46 u41 u48 u49 u47 u32
  have u99 : P 189 := Classical.byContradiction fun opp => c278 u84 u46 u94 u45 u85 u44 u92 u43 u48 u42 u96 u38 u41 u40 opp u37 u49 u47 u97 u39
  have u100 : ¬ P 2 := fun opp => c3053 u97 opp arg0 arg1 arg2
  have u101 : ¬ P 173 := fun opp => c1844 u99 opp u4
  have u102 : ¬ P 169 := fun opp => c1845 u99 opp u4
  have u103 : ¬ P 253 := fun opp => c2639 opp u99 u7 u4
  have u104 : P 157 := Classical.byContradiction fun opp => c247 u86 u69 opp u68 u87 u67 u98 u66 u72 u65 u11 u64 u71 u63 u102 u62 u73 u70 u101 u61
  have u105 : ¬ P 241 := fun opp => c1629 opp u104 arg2
  have u106 : ¬ P 237 := fun opp => c1659 opp u104 u100
  exact c371 u82 u29 u106 u25 u83 u28 u105 u23 u74 u27 u17 u22 u81 u26 u16 u21 u75 u30 u103 u24

private theorem r3056 (P : Nat → Prop)
    (c8 : C8 P)
    (c10 : C10 P)
    (c15 : C15 P)
    (c17 : C17 P)
    (c7 : C7 P)
    (c19 : C19 P)
    (c41 : C41 P)
    (c42 : C42 P)
    (c45 : C45 P)
    (c50 : C50 P)
    (c57 : C57 P)
    (c2506 : C2506 P)
    (c1345 : C1345 P)
    (c1183 : C1183 P)
    (c768 : C768 P)
    (c544 : C544 P)
    (c538 : C538 P)
    (c556 : C556 P)
    (c547 : C547 P)
    (c541 : C541 P)
    (c535 : C535 P)
    (c532 : C532 P)
    (c529 : C529 P)
    (c550 : C550 P)
    (c20 : C20 P)
    (c22 : C22 P)
    (c27 : C27 P)
    (c395 : C395 P)
    (c389 : C389 P)
    (c383 : C383 P)
    (c401 : C401 P)
    (c377 : C377 P)
    (c392 : C392 P)
    (c386 : C386 P)
    (c380 : C380 P)
    (c374 : C374 P)
    (c1581 : C1581 P)
    (c1156 : C1156 P)
    (c1197 : C1197 P)
    (c1158 : C1158 P)
    (c1619 : C1619 P)
    (c1583 : C1583 P)
    (c1178 : C1178 P)
    (c1222 : C1222 P)
    (c1211 : C1211 P)
    (c1599 : C1599 P)
    (c1668 : C1668 P)
    (c1642 : C1642 P)
    (c758 : C758 P)
    (c1217 : C1217 P)
    (c1629 : C1629 P)
    (c1659 : C1659 P)
    (c526 : C526 P)
    (c371 : C371 P)
    (c1145 : C1145 P)
    : C3056 P := by
  intro arg0 arg1 arg2 arg3
  have u0 : P 5 := Classical.byContradiction fun opp => c8 arg3 opp
  have u1 : P 7 := Classical.byContradiction fun opp => c10 u0 opp
  have u2 : P 8 := Classical.byContradiction fun opp => c15 u1 opp
  have u3 : P 9 := Classical.byContradiction fun opp => c17 u2 opp
  have u4 : P 10 := Classical.byContradiction fun opp => c7 arg3 opp
  have u5 : P 20 := Classical.byContradiction fun opp => c19 u4 opp
  have u6 : P 21 := Classical.byContradiction fun opp => c41 u5 opp
  have u7 : P 23 := Classical.byContradiction fun opp => c42 u6 opp
  have u8 : P 26 := Classical.byContradiction fun opp => c45 u7 opp
  have u9 : P 30 := Classical.byContradiction fun opp => c50 u8 opp
  have u10 : P 31 := Classical.byContradiction fun opp => c57 u9 opp
  have u11 : ¬ P 349 := fun opp => c2506 opp arg2 u10 u3
  have u12 : ¬ P 249 := fun opp => c1345 arg2 opp u10
  have u13 : ¬ P 345 := fun opp => c1183 opp arg2 u3
  have u14 : ¬ P 245 := fun opp => c768 arg2 opp
  have u15 : ¬ P 346 := fun opp => c544 opp u5 u6 u7 u8 u9
  have u16 : ¬ P 342 := fun opp => c538 opp u5 u6 u7 u8 u9
  have u17 : ¬ P 354 := fun opp => c556 opp u5 u6 u7 u8 u9
  have u18 : ¬ P 348 := fun opp => c547 opp u5 u6 u7 u8 u9
  have u19 : ¬ P 344 := fun opp => c541 opp u5 u6 u7 u8 u9
  have u20 : ¬ P 340 := fun opp => c535 opp u5 u6 u7 u8 u9
  have u21 : ¬ P 338 := fun opp => c532 opp u5 u6 u7 u8 u9
  have u22 : ¬ P 336 := fun opp => c529 opp u5 u6 u7 u8 u9
  have u23 : ¬ P 350 := fun opp => c550 opp u5 u6 u7 u8 u9
  have u24 : P 11 := Classical.byContradiction fun opp => c20 u4 opp
  have u25 : P 13 := Classical.byContradiction fun opp => c22 u24 opp
  have u26 : P 16 := Classical.byContradiction fun opp => c27 u25 opp
  have u27 : ¬ P 250 := fun opp => c395 opp u4 u24 u25 u26 u9
  have u28 : ¬ P 246 := fun opp => c389 opp u4 u24 u25 u26 u9
  have u29 : ¬ P 242 := fun opp => c383 opp u4 u24 u25 u26 u9
  have u30 : ¬ P 254 := fun opp => c401 opp u4 u24 u25 u26 u9
  have u31 : ¬ P 238 := fun opp => c377 opp u4 u24 u25 u26 u9
  have u32 : ¬ P 248 := fun opp => c392 opp u4 u24 u25 u26 u9
  have u33 : ¬ P 244 := fun opp => c386 opp u4 u24 u25 u26 u9
  have u34 : ¬ P 240 := fun opp => c380 opp u4 u24 u25 u26 u9
  have u35 : ¬ P 236 := fun opp => c374 opp u4 u24 u25 u26 u9
  have u36 : ¬ P 252 := fun opp => c1581 opp u9 u24
  have u37 : ¬ P 352 := fun opp => c1156 opp u9 u6
  have u38 : ¬ P 343 := fun opp => c1197 opp u8 u6
  have u39 : ¬ P 351 := fun opp => c1158 opp u8 u6
  have u40 : ¬ P 243 := fun opp => c1619 opp u26 u24
  have u41 : ¬ P 251 := fun opp => c1583 opp u26 u24
  have u42 : ¬ P 347 := fun opp => c1178 opp u8 u7
  have u43 : ¬ P 335 := fun opp => c1222 opp u7 u6
  have u44 : ¬ P 339 := fun opp => c1211 opp u7 u6
  have u45 : ¬ P 247 := fun opp => c1599 opp u26 u25
  have u46 : ¬ P 235 := fun opp => c1668 opp u25 u24
  have u47 : ¬ P 239 := fun opp => c1642 opp u25 u24
  have u48 : ¬ P 341 := fun opp => c758 opp arg0
  have u49 : ¬ P 337 := fun opp => c1217 opp arg0 arg1
  have u50 : ¬ P 241 := fun opp => c1629 opp arg0 arg3
  have u51 : ¬ P 237 := fun opp => c1659 opp arg0 arg1
  have u52 : P 353 := Classical.byContradiction fun opp => c526 u43 u22 u49 u21 u44 u20 u48 u16 u38 u19 u13 u15 u42 u18 u11 u23 u39 u37 opp u17
  have u53 : P 253 := Classical.byContradiction fun opp => c371 u46 u35 u51 u31 u47 u34 u50 u29 u40 u33 u14 u28 u45 u32 u12 u27 u41 u36 opp u30
  exact c1145 u52 u53 u1

private theorem r3057 (P : Nat → Prop)
    (c3009 : C3009 P)
    (c2943 : C2943 P)
    (c3005 : C3005 P)
    (c7 : C7 P)
    (c19 : C19 P)
    (c41 : C41 P)
    (c42 : C42 P)
    (c2571 : C2571 P)
    (c46 : C46 P)
    (c1347 : C1347 P)
    (c45 : C45 P)
    (c51 : C51 P)
    (c8 : C8 P)
    (c11 : C11 P)
    (c10 : C10 P)
    (c15 : C15 P)
    (c20 : C20 P)
    (c22 : C22 P)
    (c27 : C27 P)
    (c35 : C35 P)
    (c302 : C302 P)
    (c296 : C296 P)
    (c308 : C308 P)
    (c299 : C299 P)
    (c297 : C297 P)
    (c293 : C293 P)
    (c290 : C290 P)
    (c287 : C287 P)
    (c284 : C284 P)
    (c281 : C281 P)
    (c305 : C305 P)
    (c1878 : C1878 P)
    (c1837 : C1837 P)
    (c50 : C50 P)
    (c17 : C17 P)
    (c364 : C364 P)
    (c358 : C358 P)
    (c352 : C352 P)
    (c346 : C346 P)
    (c361 : C361 P)
    (c355 : C355 P)
    (c349 : C349 P)
    (c343 : C343 P)
    (c370 : C370 P)
    (c1695 : C1695 P)
    (c1732 : C1732 P)
    (c1720 : C1720 P)
    (c1709 : C1709 P)
    (c1683 : C1683 P)
    (c1679 : C1679 P)
    (c1909 : C1909 P)
    (c1891 : C1891 P)
    (c2639 : C2639 P)
    (c278 : C278 P)
    (c1700 : C1700 P)
    (c1715 : C1715 P)
    (c2880 : C2880 P)
    (c340 : C340 P)
    : C3057 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5
  have u0 : P 29 := Classical.byContradiction fun opp => c3009 opp
  have u1 : P 33 := Classical.byContradiction fun opp => c2943 opp
  have u2 : P 19 := Classical.byContradiction fun opp => c3005 opp
  have u3 : P 10 := Classical.byContradiction fun opp => c7 arg5 opp
  have u4 : P 20 := Classical.byContradiction fun opp => c19 u3 opp
  have u5 : P 21 := Classical.byContradiction fun opp => c41 u4 opp
  have u6 : P 23 := Classical.byContradiction fun opp => c42 u5 opp
  have u7 : ¬ P 229 := fun opp => c2571 arg4 opp u1 u6
  have u8 : P 24 := Classical.byContradiction fun opp => c46 u6 opp
  have u9 : ¬ P 233 := fun opp => c1347 arg4 opp u8
  have u10 : P 26 := Classical.byContradiction fun opp => c45 u6 opp
  have u11 : P 27 := Classical.byContradiction fun opp => c51 u10 opp
  have u12 : P 5 := Classical.byContradiction fun opp => c8 arg5 opp
  have u13 : P 6 := Classical.byContradiction fun opp => c11 u12 opp
  have u14 : P 7 := Classical.byContradiction fun opp => c10 u12 opp
  have u15 : P 8 := Classical.byContradiction fun opp => c15 u14 opp
  have u16 : P 11 := Classical.byContradiction fun opp => c20 u3 opp
  have u17 : P 13 := Classical.byContradiction fun opp => c22 u16 opp
  have u18 : P 16 := Classical.byContradiction fun opp => c27 u17 opp
  have u19 : P 17 := Classical.byContradiction fun opp => c35 u18 opp
  have u20 : ¬ P 190 := fun opp => c302 opp arg5 u13 u15 u19 u11
  have u21 : ¬ P 186 := fun opp => c296 opp arg5 u13 u15 u19 u11
  have u22 : ¬ P 194 := fun opp => c308 opp arg5 u13 u15 u19 u11
  have u23 : ¬ P 188 := fun opp => c299 opp arg5 u13 u15 u19 u11
  have u24 : ¬ P 187 := fun opp => c297 opp arg5 u13 u15 u19 u11
  have u25 : ¬ P 184 := fun opp => c293 opp arg5 u13 u15 u19 u11
  have u26 : ¬ P 182 := fun opp => c290 opp arg5 u13 u15 u19 u11
  have u27 : ¬ P 180 := fun opp => c287 opp arg5 u13 u15 u19 u11
  have u28 : ¬ P 178 := fun opp => c284 opp arg5 u13 u15 u19 u11
  have u29 : ¬ P 176 := fun opp => c281 opp arg5 u13 u15 u19 u11
  have u30 : ¬ P 192 := fun opp => c305 opp arg5 u13 u15 u19 u11
  have u31 : ¬ P 183 := fun opp => c1878 opp u19 u13
  have u32 : ¬ P 191 := fun opp => c1837 opp u19 u13
  have u33 : P 30 := Classical.byContradiction fun opp => c50 u10 opp
  have u34 : P 9 := Classical.byContradiction fun opp => c17 u15 opp
  have u35 : ¬ P 230 := fun opp => c364 opp u14 u15 u34 u2 u0
  have u36 : ¬ P 226 := fun opp => c358 opp u14 u15 u34 u2 u0
  have u37 : ¬ P 222 := fun opp => c352 opp u14 u15 u34 u2 u0
  have u38 : ¬ P 218 := fun opp => c346 opp u14 u15 u34 u2 u0
  have u39 : ¬ P 228 := fun opp => c361 opp u14 u15 u34 u2 u0
  have u40 : ¬ P 224 := fun opp => c355 opp u14 u15 u34 u2 u0
  have u41 : ¬ P 220 := fun opp => c349 opp u14 u15 u34 u2 u0
  have u42 : ¬ P 216 := fun opp => c343 opp u14 u15 u34 u2 u0
  have u43 : ¬ P 234 := fun opp => c370 opp u14 u15 u34 u2 u0
  have u44 : ¬ P 227 := fun opp => c1695 opp u2 u34
  have u45 : ¬ P 215 := fun opp => c1732 opp u34 u15
  have u46 : ¬ P 219 := fun opp => c1720 opp u34 u15
  have u47 : ¬ P 223 := fun opp => c1709 opp u2 u15
  have u48 : ¬ P 231 := fun opp => c1683 opp u2 u15
  have u49 : ¬ P 232 := fun opp => c1679 opp u0 u15
  have u50 : ¬ P 175 := fun opp => c1909 opp u15 u13
  have u51 : ¬ P 179 := fun opp => c1891 opp u15 u13
  have u52 : ¬ P 189 := fun opp => c2639 arg0 opp u5 u2
  have u53 : P 185 := Classical.byContradiction fun opp => c278 u50 u29 arg1 u28 u51 u27 arg2 u26 u31 u25 opp u21 u24 u23 u52 u20 u32 u30 arg3 u22
  have u54 : ¬ P 225 := fun opp => c1700 opp u53 u2
  have u55 : ¬ P 221 := fun opp => c1715 opp u53 u34
  have u56 : ¬ P 217 := fun opp => c2880 arg0 opp u53 u33 u4 u13
  exact c340 u45 u42 u56 u38 u46 u41 u55 u37 u47 u40 u54 u36 u44 u39 u7 u35 u48 u49 u9 u43

private theorem r3058 (P : Nat → Prop)
    (c3009 : C3009 P)
    (c2943 : C2943 P)
    (c3005 : C3005 P)
    (c8 : C8 P)
    (c7 : C7 P)
    (c19 : C19 P)
    (c41 : C41 P)
    (c42 : C42 P)
    (c45 : C45 P)
    (c51 : C51 P)
    (c11 : C11 P)
    (c10 : C10 P)
    (c15 : C15 P)
    (c20 : C20 P)
    (c22 : C22 P)
    (c27 : C27 P)
    (c35 : C35 P)
    (c305 : C305 P)
    (c1837 : C1837 P)
    (c1878 : C1878 P)
    (c297 : C297 P)
    (c281 : C281 P)
    (c284 : C284 P)
    (c287 : C287 P)
    (c290 : C290 P)
    (c293 : C293 P)
    (c299 : C299 P)
    (c308 : C308 P)
    (c296 : C296 P)
    (c302 : C302 P)
    (c3040 : C3040 P)
    (c2571 : C2571 P)
    (c46 : C46 P)
    (c1348 : C1348 P)
    (c1347 : C1347 P)
    (c17 : C17 P)
    (c364 : C364 P)
    (c358 : C358 P)
    (c352 : C352 P)
    (c346 : C346 P)
    (c361 : C361 P)
    (c355 : C355 P)
    (c349 : C349 P)
    (c343 : C343 P)
    (c370 : C370 P)
    (c1695 : C1695 P)
    (c277 : C277 P)
    (c271 : C271 P)
    (c268 : C268 P)
    (c265 : C265 P)
    (c262 : C262 P)
    (c259 : C259 P)
    (c256 : C256 P)
    (c253 : C253 P)
    (c250 : C250 P)
    (c274 : C274 P)
    (c1945 : C1945 P)
    (c1959 : C1959 P)
    (c1927 : C1927 P)
    (c1732 : C1732 P)
    (c1720 : C1720 P)
    (c1709 : C1709 P)
    (c1683 : C1683 P)
    (c1679 : C1679 P)
    (c1909 : C1909 P)
    (c1891 : C1891 P)
    (c1986 : C1986 P)
    (c1970 : C1970 P)
    (c1700 : C1700 P)
    (c1715 : C1715 P)
    (c340 : C340 P)
    (c3041 : C3041 P)
    (c2868 : C2868 P)
    (c247 : C247 P)
    : C3058 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5 arg6
  have u0 : P 29 := Classical.byContradiction fun opp => c3009 opp
  have u1 : P 33 := Classical.byContradiction fun opp => c2943 opp
  have u2 : P 19 := Classical.byContradiction fun opp => c3005 opp
  have u3 : P 5 := Classical.byContradiction fun opp => c8 arg6 opp
  have u4 : P 10 := Classical.byContradiction fun opp => c7 arg6 opp
  have u5 : P 20 := Classical.byContradiction fun opp => c19 u4 opp
  have u6 : P 21 := Classical.byContradiction fun opp => c41 u5 opp
  have u7 : P 23 := Classical.byContradiction fun opp => c42 u6 opp
  have u8 : P 26 := Classical.byContradiction fun opp => c45 u7 opp
  have u9 : P 27 := Classical.byContradiction fun opp => c51 u8 opp
  have u10 : P 6 := Classical.byContradiction fun opp => c11 u3 opp
  have u11 : P 7 := Classical.byContradiction fun opp => c10 u3 opp
  have u12 : P 8 := Classical.byContradiction fun opp => c15 u11 opp
  have u13 : P 11 := Classical.byContradiction fun opp => c20 u4 opp
  have u14 : P 13 := Classical.byContradiction fun opp => c22 u13 opp
  have u15 : P 16 := Classical.byContradiction fun opp => c27 u14 opp
  have u16 : P 17 := Classical.byContradiction fun opp => c35 u15 opp
  have u17 : ¬ P 192 := fun opp => c305 opp arg6 u10 u12 u16 u9
  have u18 : ¬ P 191 := fun opp => c1837 opp u16 u10
  have u19 : ¬ P 183 := fun opp => c1878 opp u16 u10
  have u20 : ¬ P 187 := fun opp => c297 opp arg6 u10 u12 u16 u9
  have u21 : ¬ P 176 := fun opp => c281 opp arg6 u10 u12 u16 u9
  have u22 : ¬ P 178 := fun opp => c284 opp arg6 u10 u12 u16 u9
  have u23 : ¬ P 180 := fun opp => c287 opp arg6 u10 u12 u16 u9
  have u24 : ¬ P 182 := fun opp => c290 opp arg6 u10 u12 u16 u9
  have u25 : ¬ P 184 := fun opp => c293 opp arg6 u10 u12 u16 u9
  have u26 : ¬ P 188 := fun opp => c299 opp arg6 u10 u12 u16 u9
  have u27 : ¬ P 194 := fun opp => c308 opp arg6 u10 u12 u16 u9
  have u28 : ¬ P 186 := fun opp => c296 opp arg6 u10 u12 u16 u9
  have u29 : ¬ P 190 := fun opp => c302 opp arg6 u10 u12 u16 u9
  have u30 : ¬ P 161 := fun opp => c3040 opp arg3 arg1 arg2 u29 u28 u27 u26 u25 u24 u23 u22 u21 u20 u19 u18 u17 u3
  have u31 : ¬ P 229 := fun opp => c2571 arg5 opp u1 u7
  have u32 : P 24 := Classical.byContradiction fun opp => c46 u7 opp
  have u33 : ¬ P 165 := fun opp => c1348 arg5 opp u32
  have u34 : ¬ P 233 := fun opp => c1347 arg5 opp u32
  have u35 : P 9 := Classical.byContradiction fun opp => c17 u12 opp
  have u36 : ¬ P 230 := fun opp => c364 opp u11 u12 u35 u2 u0
  have u37 : ¬ P 226 := fun opp => c358 opp u11 u12 u35 u2 u0
  have u38 : ¬ P 222 := fun opp => c352 opp u11 u12 u35 u2 u0
  have u39 : ¬ P 218 := fun opp => c346 opp u11 u12 u35 u2 u0
  have u40 : ¬ P 228 := fun opp => c361 opp u11 u12 u35 u2 u0
  have u41 : ¬ P 224 := fun opp => c355 opp u11 u12 u35 u2 u0
  have u42 : ¬ P 220 := fun opp => c349 opp u11 u12 u35 u2 u0
  have u43 : ¬ P 216 := fun opp => c343 opp u11 u12 u35 u2 u0
  have u44 : ¬ P 234 := fun opp => c370 opp u11 u12 u35 u2 u0
  have u45 : ¬ P 227 := fun opp => c1695 opp u2 u35
  have u46 : ¬ P 174 := fun opp => c277 opp arg6 u3 u11 u15 u8
  have u47 : ¬ P 170 := fun opp => c271 opp arg6 u3 u11 u15 u8
  have u48 : ¬ P 168 := fun opp => c268 opp arg6 u3 u11 u15 u8
  have u49 : ¬ P 166 := fun opp => c265 opp arg6 u3 u11 u15 u8
  have u50 : ¬ P 164 := fun opp => c262 opp arg6 u3 u11 u15 u8
  have u51 : ¬ P 162 := fun opp => c259 opp arg6 u3 u11 u15 u8
  have u52 : ¬ P 160 := fun opp => c256 opp arg6 u3 u11 u15 u8
  have u53 : ¬ P 158 := fun opp => c253 opp arg6 u3 u11 u15 u8
  have u54 : ¬ P 156 := fun opp => c250 opp arg6 u3 u11 u15 u8
  have u55 : ¬ P 172 := fun opp => c274 opp arg6 u3 u11 u15 u8
  have u56 : ¬ P 167 := fun opp => c1945 opp u15 u11
  have u57 : ¬ P 163 := fun opp => c1959 opp u15 u3
  have u58 : ¬ P 171 := fun opp => c1927 opp u15 u3
  have u59 : ¬ P 215 := fun opp => c1732 opp u35 u12
  have u60 : ¬ P 219 := fun opp => c1720 opp u35 u12
  have u61 : ¬ P 223 := fun opp => c1709 opp u2 u12
  have u62 : ¬ P 231 := fun opp => c1683 opp u2 u12
  have u63 : ¬ P 232 := fun opp => c1679 opp u0 u12
  have u64 : ¬ P 175 := fun opp => c1909 opp u12 u10
  have u65 : ¬ P 179 := fun opp => c1891 opp u12 u10
  have u66 : ¬ P 155 := fun opp => c1986 opp u11 u3
  have u67 : ¬ P 159 := fun opp => c1970 opp u11 u3
  have u68 : ¬ P 225 := fun opp => c1700 opp arg0 u2
  have u69 : ¬ P 221 := fun opp => c1715 opp arg0 u35
  have u70 : P 217 := Classical.byContradiction fun opp => c340 u59 u43 opp u39 u60 u42 u69 u38 u61 u41 u68 u37 u45 u40 u31 u36 u62 u63 u34 u44
  have u71 : ¬ P 169 := fun opp => c3041 opp arg3 arg1 arg2 u70 u29 u28 u27 u26 u25 u24 u23 u22 u21 u20 u64 u65 u19 u18 u17 u10
  have u72 : ¬ P 173 := fun opp => c2868 u70 arg0 opp u8 u10
  exact c247 u66 u54 arg4 u53 u67 u52 u30 u51 u57 u50 u33 u49 u56 u48 u71 u47 u58 u55 u72 u46

private theorem r3059 (P : Nat → Prop)
    (c3005 : C3005 P)
    (c7 : C7 P)
    (c19 : C19 P)
    (c41 : C41 P)
    (c42 : C42 P)
    (c46 : C46 P)
    (c1348 : C1348 P)
    (c45 : C45 P)
    (c51 : C51 P)
    (c8 : C8 P)
    (c11 : C11 P)
    (c10 : C10 P)
    (c15 : C15 P)
    (c20 : C20 P)
    (c22 : C22 P)
    (c27 : C27 P)
    (c35 : C35 P)
    (c302 : C302 P)
    (c296 : C296 P)
    (c308 : C308 P)
    (c299 : C299 P)
    (c297 : C297 P)
    (c293 : C293 P)
    (c290 : C290 P)
    (c287 : C287 P)
    (c284 : C284 P)
    (c281 : C281 P)
    (c305 : C305 P)
    (c1878 : C1878 P)
    (c1837 : C1837 P)
    (c277 : C277 P)
    (c271 : C271 P)
    (c268 : C268 P)
    (c265 : C265 P)
    (c262 : C262 P)
    (c259 : C259 P)
    (c256 : C256 P)
    (c253 : C253 P)
    (c250 : C250 P)
    (c274 : C274 P)
    (c1945 : C1945 P)
    (c1959 : C1959 P)
    (c1927 : C1927 P)
    (c1909 : C1909 P)
    (c1891 : C1891 P)
    (c1986 : C1986 P)
    (c1970 : C1970 P)
    (c3040 : C3040 P)
    (c3058 : C3058 P)
    (c278 : C278 P)
    (c1844 : C1844 P)
    (c1845 : C1845 P)
    (c247 : C247 P)
    : C3059 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5
  have u0 : P 19 := Classical.byContradiction fun opp => c3005 opp
  have u1 : P 10 := Classical.byContradiction fun opp => c7 arg5 opp
  have u2 : P 20 := Classical.byContradiction fun opp => c19 u1 opp
  have u3 : P 21 := Classical.byContradiction fun opp => c41 u2 opp
  have u4 : P 23 := Classical.byContradiction fun opp => c42 u3 opp
  have u5 : P 24 := Classical.byContradiction fun opp => c46 u4 opp
  have u6 : ¬ P 165 := fun opp => c1348 arg4 opp u5
  have u7 : P 26 := Classical.byContradiction fun opp => c45 u4 opp
  have u8 : P 27 := Classical.byContradiction fun opp => c51 u7 opp
  have u9 : P 5 := Classical.byContradiction fun opp => c8 arg5 opp
  have u10 : P 6 := Classical.byContradiction fun opp => c11 u9 opp
  have u11 : P 7 := Classical.byContradiction fun opp => c10 u9 opp
  have u12 : P 8 := Classical.byContradiction fun opp => c15 u11 opp
  have u13 : P 11 := Classical.byContradiction fun opp => c20 u1 opp
  have u14 : P 13 := Classical.byContradiction fun opp => c22 u13 opp
  have u15 : P 16 := Classical.byContradiction fun opp => c27 u14 opp
  have u16 : P 17 := Classical.byContradiction fun opp => c35 u15 opp
  have u17 : ¬ P 190 := fun opp => c302 opp arg5 u10 u12 u16 u8
  have u18 : ¬ P 186 := fun opp => c296 opp arg5 u10 u12 u16 u8
  have u19 : ¬ P 194 := fun opp => c308 opp arg5 u10 u12 u16 u8
  have u20 : ¬ P 188 := fun opp => c299 opp arg5 u10 u12 u16 u8
  have u21 : ¬ P 187 := fun opp => c297 opp arg5 u10 u12 u16 u8
  have u22 : ¬ P 184 := fun opp => c293 opp arg5 u10 u12 u16 u8
  have u23 : ¬ P 182 := fun opp => c290 opp arg5 u10 u12 u16 u8
  have u24 : ¬ P 180 := fun opp => c287 opp arg5 u10 u12 u16 u8
  have u25 : ¬ P 178 := fun opp => c284 opp arg5 u10 u12 u16 u8
  have u26 : ¬ P 176 := fun opp => c281 opp arg5 u10 u12 u16 u8
  have u27 : ¬ P 192 := fun opp => c305 opp arg5 u10 u12 u16 u8
  have u28 : ¬ P 183 := fun opp => c1878 opp u16 u10
  have u29 : ¬ P 191 := fun opp => c1837 opp u16 u10
  have u30 : ¬ P 174 := fun opp => c277 opp arg5 u9 u11 u15 u7
  have u31 : ¬ P 170 := fun opp => c271 opp arg5 u9 u11 u15 u7
  have u32 : ¬ P 168 := fun opp => c268 opp arg5 u9 u11 u15 u7
  have u33 : ¬ P 166 := fun opp => c265 opp arg5 u9 u11 u15 u7
  have u34 : ¬ P 164 := fun opp => c262 opp arg5 u9 u11 u15 u7
  have u35 : ¬ P 162 := fun opp => c259 opp arg5 u9 u11 u15 u7
  have u36 : ¬ P 160 := fun opp => c256 opp arg5 u9 u11 u15 u7
  have u37 : ¬ P 158 := fun opp => c253 opp arg5 u9 u11 u15 u7
  have u38 : ¬ P 156 := fun opp => c250 opp arg5 u9 u11 u15 u7
  have u39 : ¬ P 172 := fun opp => c274 opp arg5 u9 u11 u15 u7
  have u40 : ¬ P 167 := fun opp => c1945 opp u15 u11
  have u41 : ¬ P 163 := fun opp => c1959 opp u15 u9
  have u42 : ¬ P 171 := fun opp => c1927 opp u15 u9
  have u43 : ¬ P 175 := fun opp => c1909 opp u12 u10
  have u44 : ¬ P 179 := fun opp => c1891 opp u12 u10
  have u45 : ¬ P 155 := fun opp => c1986 opp u11 u9
  have u46 : ¬ P 159 := fun opp => c1970 opp u11 u9
  have u47 : ¬ P 161 := fun opp => c3040 opp arg2 arg0 arg1 u17 u18 u19 u20 u22 u23 u24 u25 u26 u21 u28 u29 u27 u9
  have u48 : ¬ P 185 := fun opp => c3058 opp arg0 arg1 arg2 arg3 arg4 arg5
  have u49 : P 189 := Classical.byContradiction fun opp => c278 u43 u26 arg0 u25 u44 u24 arg1 u23 u28 u22 u48 u18 u21 u20 opp u17 u29 u27 arg2 u19
  have u50 : ¬ P 173 := fun opp => c1844 u49 opp u0
  have u51 : ¬ P 169 := fun opp => c1845 u49 opp u0
  exact c247 u45 u38 arg3 u37 u46 u36 u47 u35 u41 u34 u6 u33 u40 u32 u51 u31 u42 u39 u50 u30

private theorem r3060 (P : Nat → Prop)
    (c3009 : C3009 P)
    (c3055 : C3055 P)
    (c7 : C7 P)
    (c19 : C19 P)
    (c41 : C41 P)
    (c42 : C42 P)
    (c45 : C45 P)
    (c50 : C50 P)
    (c57 : C57 P)
    (c1230 : C1230 P)
    (c8 : C8 P)
    (c10 : C10 P)
    (c15 : C15 P)
    (c17 : C17 P)
    (c20 : C20 P)
    (c22 : C22 P)
    (c27 : C27 P)
    (c2549 : C2549 P)
    (c3044 : C3044 P)
    : C3060 P := by
  intro arg0 arg1 arg2
  have u0 : P 29 := Classical.byContradiction fun opp => c3009 opp
  have u1 : ¬ P 321 := fun opp => c3055 opp arg1 arg2
  have u2 : P 10 := Classical.byContradiction fun opp => c7 arg2 opp
  have u3 : P 20 := Classical.byContradiction fun opp => c19 u2 opp
  have u4 : P 21 := Classical.byContradiction fun opp => c41 u3 opp
  have u5 : P 23 := Classical.byContradiction fun opp => c42 u4 opp
  have u6 : P 26 := Classical.byContradiction fun opp => c45 u5 opp
  have u7 : P 30 := Classical.byContradiction fun opp => c50 u6 opp
  have u8 : P 31 := Classical.byContradiction fun opp => c57 u7 opp
  have u9 : ¬ P 333 := fun opp => c1230 opp arg1 u8
  have u10 : P 5 := Classical.byContradiction fun opp => c8 arg2 opp
  have u11 : P 7 := Classical.byContradiction fun opp => c10 u10 opp
  have u12 : P 8 := Classical.byContradiction fun opp => c15 u11 opp
  have u13 : P 9 := Classical.byContradiction fun opp => c17 u12 opp
  have u14 : P 11 := Classical.byContradiction fun opp => c20 u2 opp
  have u15 : P 13 := Classical.byContradiction fun opp => c22 u14 opp
  have u16 : P 16 := Classical.byContradiction fun opp => c27 u15 opp
  have u17 : ¬ P 325 := fun opp => c2549 opp arg0 u0 u12
  exact c3044 arg0 u17 u1 u9 u13 u16 u6

private theorem r3061 (P : Nat → Prop)
    (c3001 : C3001 P)
    (c2944 : C2944 P)
    (c3005 : C3005 P)
    (c3006 : C3006 P)
    (c3007 : C3007 P)
    (c35 : C35 P)
    (c1244 : C1244 P)
    (c519 : C519 P)
    (c516 : C516 P)
    (c513 : C513 P)
    (c510 : C510 P)
    (c508 : C508 P)
    (c507 : C507 P)
    (c504 : C504 P)
    (c501 : C501 P)
    (c498 : C498 P)
    (c502 : C502 P)
    (c496 : C496 P)
    (c525 : C525 P)
    (c764 : C764 P)
    (c1280 : C1280 P)
    (c495 : C495 P)
    : C3061 P := by
  intro arg0 arg1 arg2 arg3 arg4
  have u0 : P 18 := Classical.byContradiction fun opp => c3001 opp
  have u1 : P 34 := Classical.byContradiction fun opp => c2944 opp
  have u2 : P 19 := Classical.byContradiction fun opp => c3005 opp
  have u3 : ¬ P 331 := fun opp => c3006 opp
  have u4 : ¬ P 327 := fun opp => c3007 opp
  have u5 : P 17 := Classical.byContradiction fun opp => c35 arg4 opp
  have u6 : ¬ P 332 := fun opp => c1244 opp u1 u5
  have u7 : ¬ P 330 := fun opp => c519 opp arg4 u5 u0 u2 u1
  have u8 : ¬ P 328 := fun opp => c516 opp arg4 u5 u0 u2 u1
  have u9 : ¬ P 326 := fun opp => c513 opp arg4 u5 u0 u2 u1
  have u10 : ¬ P 324 := fun opp => c510 opp arg4 u5 u0 u2 u1
  have u11 : ¬ P 323 := fun opp => c508 opp arg4 u5 u0 u2 u1
  have u12 : ¬ P 322 := fun opp => c507 opp arg4 u5 u0 u2 u1
  have u13 : ¬ P 320 := fun opp => c504 opp arg4 u5 u0 u2 u1
  have u14 : ¬ P 318 := fun opp => c501 opp arg4 u5 u0 u2 u1
  have u15 : ¬ P 316 := fun opp => c498 opp arg4 u5 u0 u2 u1
  have u16 : ¬ P 319 := fun opp => c502 opp arg4 u5 u0 u2 u1
  have u17 : ¬ P 315 := fun opp => c496 opp arg4 u5 u0 u2 u1
  have u18 : ¬ P 334 := fun opp => c525 opp arg4 u5 u0 u2 u1
  have u19 : ¬ P 329 := fun opp => c764 opp arg0
  have u20 : ¬ P 325 := fun opp => c1280 opp arg0 u2
  exact c495 u17 u15 arg1 u14 u16 u13 arg2 u12 u11 u10 u20 u9 u4 u8 u19 u7 u3 u6 arg3 u18

private theorem r3062 (P : Nat → Prop)
    (c2999 : C2999 P)
    (c20 : C20 P)
    (c22 : C22 P)
    (c27 : C27 P)
    (c35 : C35 P)
    (c23 : C23 P)
    (c28 : C28 P)
    (c19 : C19 P)
    (c41 : C41 P)
    (c42 : C42 P)
    (c45 : C45 P)
    (c50 : C50 P)
    (c57 : C57 P)
    (c432 : C432 P)
    (c426 : C426 P)
    (c423 : C423 P)
    (c420 : C420 P)
    (c417 : C417 P)
    (c414 : C414 P)
    (c411 : C411 P)
    (c408 : C408 P)
    (c405 : C405 P)
    (c1503 : C1503 P)
    (c1531 : C1531 P)
    (c1505 : C1505 P)
    (c1519 : C1519 P)
    (c1565 : C1565 P)
    (c1542 : C1542 P)
    (c763 : C763 P)
    (c1255 : C1255 P)
    (c1257 : C1257 P)
    (c402 : C402 P)
    : C3062 P := by
  intro arg0 arg1 arg2 arg3
  have u0 : P 15 := Classical.byContradiction fun opp => c2999 opp
  have u1 : P 11 := Classical.byContradiction fun opp => c20 arg3 opp
  have u2 : P 13 := Classical.byContradiction fun opp => c22 u1 opp
  have u3 : P 16 := Classical.byContradiction fun opp => c27 u2 opp
  have u4 : P 17 := Classical.byContradiction fun opp => c35 u3 opp
  have u5 : P 12 := Classical.byContradiction fun opp => c23 u1 opp
  have u6 : P 14 := Classical.byContradiction fun opp => c28 u2 opp
  have u7 : P 20 := Classical.byContradiction fun opp => c19 arg3 opp
  have u8 : P 21 := Classical.byContradiction fun opp => c41 u7 opp
  have u9 : P 23 := Classical.byContradiction fun opp => c42 u8 opp
  have u10 : P 26 := Classical.byContradiction fun opp => c45 u9 opp
  have u11 : P 30 := Classical.byContradiction fun opp => c50 u10 opp
  have u12 : P 31 := Classical.byContradiction fun opp => c57 u11 opp
  have u13 : ¬ P 274 := fun opp => c432 opp arg3 u5 u6 u4 u12
  have u14 : ¬ P 270 := fun opp => c426 opp arg3 u5 u6 u4 u12
  have u15 : ¬ P 268 := fun opp => c423 opp arg3 u5 u6 u4 u12
  have u16 : ¬ P 266 := fun opp => c420 opp arg3 u5 u6 u4 u12
  have u17 : ¬ P 264 := fun opp => c417 opp arg3 u5 u6 u4 u12
  have u18 : ¬ P 262 := fun opp => c414 opp arg3 u5 u6 u4 u12
  have u19 : ¬ P 260 := fun opp => c411 opp arg3 u5 u6 u4 u12
  have u20 : ¬ P 258 := fun opp => c408 opp arg3 u5 u6 u4 u12
  have u21 : ¬ P 256 := fun opp => c405 opp arg3 u5 u6 u4 u12
  have u22 : ¬ P 272 := fun opp => c1503 opp u12 u5
  have u23 : ¬ P 263 := fun opp => c1531 opp u4 u5
  have u24 : ¬ P 271 := fun opp => c1505 opp u4 u5
  have u25 : ¬ P 267 := fun opp => c1519 opp u4 u6
  have u26 : ¬ P 255 := fun opp => c1565 opp u6 u5
  have u27 : ¬ P 259 := fun opp => c1542 opp u6 u5
  have u28 : ¬ P 261 := fun opp => c763 arg0 opp
  have u29 : ¬ P 269 := fun opp => c1255 arg0 opp u6
  have u30 : ¬ P 257 := fun opp => c1257 arg0 opp u0
  exact c402 u26 u21 u30 u20 u27 u19 u28 u18 u23 u17 arg2 u16 u25 u15 u29 u14 u24 u22 arg1 u13

private theorem r3063 (P : Nat → Prop)
    (c3001 : C3001 P)
    (c3005 : C3005 P)
    (c2944 : C2944 P)
    (c2943 : C2943 P)
    (c3006 : C3006 P)
    (c3007 : C3007 P)
    (c7 : C7 P)
    (c2970 : C2970 P)
    (c19 : C19 P)
    (c41 : C41 P)
    (c42 : C42 P)
    (c45 : C45 P)
    (c50 : C50 P)
    (c57 : C57 P)
    (c1230 : C1230 P)
    (c8 : C8 P)
    (c10 : C10 P)
    (c15 : C15 P)
    (c17 : C17 P)
    (c2436 : C2436 P)
    (c2454 : C2454 P)
    (c3055 : C3055 P)
    (c3050 : C3050 P)
    (c1343 : C1343 P)
    (c20 : C20 P)
    (c22 : C22 P)
    (c27 : C27 P)
    (c35 : C35 P)
    (c1244 : C1244 P)
    (c519 : C519 P)
    (c516 : C516 P)
    (c513 : C513 P)
    (c510 : C510 P)
    (c508 : C508 P)
    (c507 : C507 P)
    (c504 : C504 P)
    (c501 : C501 P)
    (c498 : C498 P)
    (c502 : C502 P)
    (c496 : C496 P)
    (c525 : C525 P)
    (c43 : C43 P)
    (c1494 : C1494 P)
    (c3062 : C3062 P)
    (c495 : C495 P)
    (c766 : C766 P)
    (c1278 : C1278 P)
    (c1279 : C1279 P)
    (c3054 : C3054 P)
    : C3063 P := by
  intro arg0 arg1 arg2
  have u0 : P 18 := Classical.byContradiction fun opp => c3001 opp
  have u1 : P 19 := Classical.byContradiction fun opp => c3005 opp
  have u2 : P 34 := Classical.byContradiction fun opp => c2944 opp
  have u3 : P 33 := Classical.byContradiction fun opp => c2943 opp
  have u4 : ¬ P 331 := fun opp => c3006 opp
  have u5 : ¬ P 327 := fun opp => c3007 opp
  have u6 : P 10 := Classical.byContradiction fun opp => c7 arg2 opp
  have u7 : ¬ P 413 := fun opp => c2970 arg1 opp
  have u8 : P 20 := Classical.byContradiction fun opp => c19 u6 opp
  have u9 : P 21 := Classical.byContradiction fun opp => c41 u8 opp
  have u10 : P 23 := Classical.byContradiction fun opp => c42 u9 opp
  have u11 : P 26 := Classical.byContradiction fun opp => c45 u10 opp
  have u12 : P 30 := Classical.byContradiction fun opp => c50 u11 opp
  have u13 : P 31 := Classical.byContradiction fun opp => c57 u12 opp
  have u14 : ¬ P 333 := fun opp => c1230 opp arg1 u13
  have u15 : P 5 := Classical.byContradiction fun opp => c8 arg2 opp
  have u16 : P 7 := Classical.byContradiction fun opp => c10 u15 opp
  have u17 : P 8 := Classical.byContradiction fun opp => c15 u16 opp
  have u18 : P 9 := Classical.byContradiction fun opp => c17 u17 opp
  have u19 : ¬ P 409 := fun opp => c2436 opp arg1 u3 u18
  have u20 : ¬ P 393 := fun opp => c2454 opp arg1 u13 u18
  have u21 : ¬ P 321 := fun opp => c3055 opp arg1 arg2
  have u22 : ¬ P 317 := fun opp => c3050 opp u21 u20 u19 u14 u7 u6
  have u23 : ¬ P 265 := fun opp => c1343 arg1 opp u3
  have u24 : P 11 := Classical.byContradiction fun opp => c20 u6 opp
  have u25 : P 13 := Classical.byContradiction fun opp => c22 u24 opp
  have u26 : P 16 := Classical.byContradiction fun opp => c27 u25 opp
  have u27 : P 17 := Classical.byContradiction fun opp => c35 u26 opp
  have u28 : ¬ P 332 := fun opp => c1244 opp u2 u27
  have u29 : ¬ P 330 := fun opp => c519 opp u26 u27 u0 u1 u2
  have u30 : ¬ P 328 := fun opp => c516 opp u26 u27 u0 u1 u2
  have u31 : ¬ P 326 := fun opp => c513 opp u26 u27 u0 u1 u2
  have u32 : ¬ P 324 := fun opp => c510 opp u26 u27 u0 u1 u2
  have u33 : ¬ P 323 := fun opp => c508 opp u26 u27 u0 u1 u2
  have u34 : ¬ P 322 := fun opp => c507 opp u26 u27 u0 u1 u2
  have u35 : ¬ P 320 := fun opp => c504 opp u26 u27 u0 u1 u2
  have u36 : ¬ P 318 := fun opp => c501 opp u26 u27 u0 u1 u2
  have u37 : ¬ P 316 := fun opp => c498 opp u26 u27 u0 u1 u2
  have u38 : ¬ P 319 := fun opp => c502 opp u26 u27 u0 u1 u2
  have u39 : ¬ P 315 := fun opp => c496 opp u26 u27 u0 u1 u2
  have u40 : ¬ P 334 := fun opp => c525 opp u26 u27 u0 u1 u2
  have u41 : P 22 := Classical.byContradiction fun opp => c43 u9 opp
  have u42 : ¬ P 273 := fun opp => c1494 opp arg0 u41
  have u43 : ¬ P 329 := fun opp => c3062 opp u42 u23 u6
  have u44 : P 325 := Classical.byContradiction fun opp => c495 u39 u37 u22 u36 u38 u35 u21 u34 u33 u32 opp u31 u5 u30 u43 u29 u4 u28 u14 u40
  have u45 : ¬ P 201 := fun opp => c766 u44 opp
  have u46 : ¬ P 205 := fun opp => c1278 u44 opp u11
  have u47 : ¬ P 197 := fun opp => c1279 u44 opp u17
  exact c3054 arg0 u47 u45 u46 u15

private theorem r3064 (P : Nat → Prop)
    (c2943 : C2943 P)
    (c7 : C7 P)
    (c20 : C20 P)
    (c22 : C22 P)
    (c27 : C27 P)
    (c19 : C19 P)
    (c41 : C41 P)
    (c42 : C42 P)
    (c45 : C45 P)
    (c50 : C50 P)
    (c395 : C395 P)
    (c389 : C389 P)
    (c383 : C383 P)
    (c401 : C401 P)
    (c377 : C377 P)
    (c392 : C392 P)
    (c386 : C386 P)
    (c380 : C380 P)
    (c374 : C374 P)
    (c1581 : C1581 P)
    (c57 : C57 P)
    (c1619 : C1619 P)
    (c1583 : C1583 P)
    (c8 : C8 P)
    (c10 : C10 P)
    (c15 : C15 P)
    (c17 : C17 P)
    (c1599 : C1599 P)
    (c1668 : C1668 P)
    (c1642 : C1642 P)
    (c768 : C768 P)
    (c2970 : C2970 P)
    (c1230 : C1230 P)
    (c1345 : C1345 P)
    (c2436 : C2436 P)
    (c2454 : C2454 P)
    (c3055 : C3055 P)
    (c3050 : C3050 P)
    (c3060 : C3060 P)
    (c3061 : C3061 P)
    (c3063 : C3063 P)
    (c3059 : C3059 P)
    (c3057 : C3057 P)
    (c3056 : C3056 P)
    (c3039 : C3039 P)
    : C3064 P := by
  intro arg0 arg1
  have u0 : P 33 := Classical.byContradiction fun opp => c2943 opp
  have u1 : P 10 := Classical.byContradiction fun opp => c7 arg1 opp
  have u2 : P 11 := Classical.byContradiction fun opp => c20 u1 opp
  have u3 : P 13 := Classical.byContradiction fun opp => c22 u2 opp
  have u4 : P 16 := Classical.byContradiction fun opp => c27 u3 opp
  have u5 : P 20 := Classical.byContradiction fun opp => c19 u1 opp
  have u6 : P 21 := Classical.byContradiction fun opp => c41 u5 opp
  have u7 : P 23 := Classical.byContradiction fun opp => c42 u6 opp
  have u8 : P 26 := Classical.byContradiction fun opp => c45 u7 opp
  have u9 : P 30 := Classical.byContradiction fun opp => c50 u8 opp
  have u10 : ¬ P 250 := fun opp => c395 opp u1 u2 u3 u4 u9
  have u11 : ¬ P 246 := fun opp => c389 opp u1 u2 u3 u4 u9
  have u12 : ¬ P 242 := fun opp => c383 opp u1 u2 u3 u4 u9
  have u13 : ¬ P 254 := fun opp => c401 opp u1 u2 u3 u4 u9
  have u14 : ¬ P 238 := fun opp => c377 opp u1 u2 u3 u4 u9
  have u15 : ¬ P 248 := fun opp => c392 opp u1 u2 u3 u4 u9
  have u16 : ¬ P 244 := fun opp => c386 opp u1 u2 u3 u4 u9
  have u17 : ¬ P 240 := fun opp => c380 opp u1 u2 u3 u4 u9
  have u18 : ¬ P 236 := fun opp => c374 opp u1 u2 u3 u4 u9
  have u19 : ¬ P 252 := fun opp => c1581 opp u9 u2
  have u20 : P 31 := Classical.byContradiction fun opp => c57 u9 opp
  have u21 : ¬ P 243 := fun opp => c1619 opp u4 u2
  have u22 : ¬ P 251 := fun opp => c1583 opp u4 u2
  have u23 : P 5 := Classical.byContradiction fun opp => c8 arg1 opp
  have u24 : P 7 := Classical.byContradiction fun opp => c10 u23 opp
  have u25 : P 8 := Classical.byContradiction fun opp => c15 u24 opp
  have u26 : P 9 := Classical.byContradiction fun opp => c17 u25 opp
  have u27 : ¬ P 247 := fun opp => c1599 opp u4 u3
  have u28 : ¬ P 235 := fun opp => c1668 opp u3 u2
  have u29 : ¬ P 239 := fun opp => c1642 opp u3 u2
  have u30 : ¬ P 245 := fun opp => c768 arg0 opp
  have u31 : ¬ P 413 := fun opp => c2970 arg0 opp
  have u32 : ¬ P 333 := fun opp => c1230 opp arg0 u20
  have u33 : ¬ P 249 := fun opp => c1345 arg0 opp u20
  have u34 : ¬ P 409 := fun opp => c2436 opp arg0 u0 u26
  have u35 : ¬ P 393 := fun opp => c2454 opp arg0 u20 u26
  have u36 : ¬ P 321 := fun opp => c3055 opp arg0 arg1
  have u37 : ¬ P 317 := fun opp => c3050 opp u36 u35 u34 u32 u31 u1
  have u38 : ¬ P 177 := fun opp => c3060 opp arg0 arg1
  have u39 : ¬ P 181 := fun opp => c3061 opp u37 u36 u32 u4
  have u40 : ¬ P 193 := fun opp => c3063 opp arg0 arg1
  have u41 : P 157 := Classical.byContradiction fun opp => c3059 u38 u39 u40 opp arg0 arg1
  have u42 : ¬ P 253 := fun opp => c3057 opp u38 u39 u40 arg0 arg1
  have u43 : P 2 := Classical.byContradiction fun opp => c3056 u41 opp arg0 arg1
  exact c3039 u41 u42 u33 u30 u10 u11 u12 u13 u14 u15 u16 u17 u18 arg1 u43 u21 u22 u27 u28 u29 u19

private theorem r3065 (P : Nat → Prop)
    (c3001 : C3001 P)
    (c3005 : C3005 P)
    (c7 : C7 P)
    (c19 : C19 P)
    (c41 : C41 P)
    (c42 : C42 P)
    (c45 : C45 P)
    (c51 : C51 P)
    (c8 : C8 P)
    (c11 : C11 P)
    (c10 : C10 P)
    (c15 : C15 P)
    (c20 : C20 P)
    (c22 : C22 P)
    (c27 : C27 P)
    (c35 : C35 P)
    (c302 : C302 P)
    (c296 : C296 P)
    (c308 : C308 P)
    (c299 : C299 P)
    (c297 : C297 P)
    (c293 : C293 P)
    (c290 : C290 P)
    (c287 : C287 P)
    (c284 : C284 P)
    (c281 : C281 P)
    (c305 : C305 P)
    (c1878 : C1878 P)
    (c1837 : C1837 P)
    (c1909 : C1909 P)
    (c1891 : C1891 P)
    (c2656 : C2656 P)
    (c2864 : C2864 P)
    (c278 : C278 P)
    : C3065 P := by
  intro arg0 arg1 arg2 arg3 arg4
  have u0 : P 18 := Classical.byContradiction fun opp => c3001 opp
  have u1 : P 19 := Classical.byContradiction fun opp => c3005 opp
  have u2 : P 10 := Classical.byContradiction fun opp => c7 arg4 opp
  have u3 : P 20 := Classical.byContradiction fun opp => c19 u2 opp
  have u4 : P 21 := Classical.byContradiction fun opp => c41 u3 opp
  have u5 : P 23 := Classical.byContradiction fun opp => c42 u4 opp
  have u6 : P 26 := Classical.byContradiction fun opp => c45 u5 opp
  have u7 : P 27 := Classical.byContradiction fun opp => c51 u6 opp
  have u8 : P 5 := Classical.byContradiction fun opp => c8 arg4 opp
  have u9 : P 6 := Classical.byContradiction fun opp => c11 u8 opp
  have u10 : P 7 := Classical.byContradiction fun opp => c10 u8 opp
  have u11 : P 8 := Classical.byContradiction fun opp => c15 u10 opp
  have u12 : P 11 := Classical.byContradiction fun opp => c20 u2 opp
  have u13 : P 13 := Classical.byContradiction fun opp => c22 u12 opp
  have u14 : P 16 := Classical.byContradiction fun opp => c27 u13 opp
  have u15 : P 17 := Classical.byContradiction fun opp => c35 u14 opp
  have u16 : ¬ P 190 := fun opp => c302 opp arg4 u9 u11 u15 u7
  have u17 : ¬ P 186 := fun opp => c296 opp arg4 u9 u11 u15 u7
  have u18 : ¬ P 194 := fun opp => c308 opp arg4 u9 u11 u15 u7
  have u19 : ¬ P 188 := fun opp => c299 opp arg4 u9 u11 u15 u7
  have u20 : ¬ P 187 := fun opp => c297 opp arg4 u9 u11 u15 u7
  have u21 : ¬ P 184 := fun opp => c293 opp arg4 u9 u11 u15 u7
  have u22 : ¬ P 182 := fun opp => c290 opp arg4 u9 u11 u15 u7
  have u23 : ¬ P 180 := fun opp => c287 opp arg4 u9 u11 u15 u7
  have u24 : ¬ P 178 := fun opp => c284 opp arg4 u9 u11 u15 u7
  have u25 : ¬ P 176 := fun opp => c281 opp arg4 u9 u11 u15 u7
  have u26 : ¬ P 192 := fun opp => c305 opp arg4 u9 u11 u15 u7
  have u27 : ¬ P 183 := fun opp => c1878 opp u15 u9
  have u28 : ¬ P 191 := fun opp => c1837 opp u15 u9
  have u29 : ¬ P 175 := fun opp => c1909 opp u11 u9
  have u30 : ¬ P 179 := fun opp => c1891 opp u11 u9
  have u31 : ¬ P 185 := fun opp => c2656 arg0 opp u3 u0
  have u32 : ¬ P 189 := fun opp => c2864 arg0 opp u3 u1 u14
  exact c278 u29 u25 arg1 u24 u30 u23 arg2 u22 u27 u21 u31 u17 u20 u19 u32 u16 u28 u26 arg3 u18

private theorem r3066 (P : Nat → Prop)
    (c3009 : C3009 P)
    (c3005 : C3005 P)
    (c7 : C7 P)
    (c19 : C19 P)
    (c41 : C41 P)
    (c42 : C42 P)
    (c45 : C45 P)
    (c51 : C51 P)
    (c8 : C8 P)
    (c11 : C11 P)
    (c10 : C10 P)
    (c15 : C15 P)
    (c20 : C20 P)
    (c22 : C22 P)
    (c27 : C27 P)
    (c35 : C35 P)
    (c302 : C302 P)
    (c296 : C296 P)
    (c308 : C308 P)
    (c299 : C299 P)
    (c297 : C297 P)
    (c293 : C293 P)
    (c290 : C290 P)
    (c287 : C287 P)
    (c284 : C284 P)
    (c281 : C281 P)
    (c305 : C305 P)
    (c1878 : C1878 P)
    (c1837 : C1837 P)
    (c17 : C17 P)
    (c364 : C364 P)
    (c358 : C358 P)
    (c352 : C352 P)
    (c346 : C346 P)
    (c361 : C361 P)
    (c355 : C355 P)
    (c349 : C349 P)
    (c343 : C343 P)
    (c370 : C370 P)
    (c1695 : C1695 P)
    (c1732 : C1732 P)
    (c1720 : C1720 P)
    (c1709 : C1709 P)
    (c1683 : C1683 P)
    (c1679 : C1679 P)
    (c1909 : C1909 P)
    (c1891 : C1891 P)
    (c2648 : C2648 P)
    (c278 : C278 P)
    (c792 : C792 P)
    (c1675 : C1675 P)
    (c1700 : C1700 P)
    (c1715 : C1715 P)
    (c2863 : C2863 P)
    (c340 : C340 P)
    : C3066 P := by
  intro arg0 arg1 arg2 arg3 arg4
  have u0 : P 29 := Classical.byContradiction fun opp => c3009 opp
  have u1 : P 19 := Classical.byContradiction fun opp => c3005 opp
  have u2 : P 10 := Classical.byContradiction fun opp => c7 arg4 opp
  have u3 : P 20 := Classical.byContradiction fun opp => c19 u2 opp
  have u4 : P 21 := Classical.byContradiction fun opp => c41 u3 opp
  have u5 : P 23 := Classical.byContradiction fun opp => c42 u4 opp
  have u6 : P 26 := Classical.byContradiction fun opp => c45 u5 opp
  have u7 : P 27 := Classical.byContradiction fun opp => c51 u6 opp
  have u8 : P 5 := Classical.byContradiction fun opp => c8 arg4 opp
  have u9 : P 6 := Classical.byContradiction fun opp => c11 u8 opp
  have u10 : P 7 := Classical.byContradiction fun opp => c10 u8 opp
  have u11 : P 8 := Classical.byContradiction fun opp => c15 u10 opp
  have u12 : P 11 := Classical.byContradiction fun opp => c20 u2 opp
  have u13 : P 13 := Classical.byContradiction fun opp => c22 u12 opp
  have u14 : P 16 := Classical.byContradiction fun opp => c27 u13 opp
  have u15 : P 17 := Classical.byContradiction fun opp => c35 u14 opp
  have u16 : ¬ P 190 := fun opp => c302 opp arg4 u9 u11 u15 u7
  have u17 : ¬ P 186 := fun opp => c296 opp arg4 u9 u11 u15 u7
  have u18 : ¬ P 194 := fun opp => c308 opp arg4 u9 u11 u15 u7
  have u19 : ¬ P 188 := fun opp => c299 opp arg4 u9 u11 u15 u7
  have u20 : ¬ P 187 := fun opp => c297 opp arg4 u9 u11 u15 u7
  have u21 : ¬ P 184 := fun opp => c293 opp arg4 u9 u11 u15 u7
  have u22 : ¬ P 182 := fun opp => c290 opp arg4 u9 u11 u15 u7
  have u23 : ¬ P 180 := fun opp => c287 opp arg4 u9 u11 u15 u7
  have u24 : ¬ P 178 := fun opp => c284 opp arg4 u9 u11 u15 u7
  have u25 : ¬ P 176 := fun opp => c281 opp arg4 u9 u11 u15 u7
  have u26 : ¬ P 192 := fun opp => c305 opp arg4 u9 u11 u15 u7
  have u27 : ¬ P 183 := fun opp => c1878 opp u15 u9
  have u28 : ¬ P 191 := fun opp => c1837 opp u15 u9
  have u29 : P 9 := Classical.byContradiction fun opp => c17 u11 opp
  have u30 : ¬ P 230 := fun opp => c364 opp u10 u11 u29 u1 u0
  have u31 : ¬ P 226 := fun opp => c358 opp u10 u11 u29 u1 u0
  have u32 : ¬ P 222 := fun opp => c352 opp u10 u11 u29 u1 u0
  have u33 : ¬ P 218 := fun opp => c346 opp u10 u11 u29 u1 u0
  have u34 : ¬ P 228 := fun opp => c361 opp u10 u11 u29 u1 u0
  have u35 : ¬ P 224 := fun opp => c355 opp u10 u11 u29 u1 u0
  have u36 : ¬ P 220 := fun opp => c349 opp u10 u11 u29 u1 u0
  have u37 : ¬ P 216 := fun opp => c343 opp u10 u11 u29 u1 u0
  have u38 : ¬ P 234 := fun opp => c370 opp u10 u11 u29 u1 u0
  have u39 : ¬ P 227 := fun opp => c1695 opp u1 u29
  have u40 : ¬ P 215 := fun opp => c1732 opp u29 u11
  have u41 : ¬ P 219 := fun opp => c1720 opp u29 u11
  have u42 : ¬ P 223 := fun opp => c1709 opp u1 u11
  have u43 : ¬ P 231 := fun opp => c1683 opp u1 u11
  have u44 : ¬ P 232 := fun opp => c1679 opp u0 u11
  have u45 : ¬ P 175 := fun opp => c1909 opp u11 u9
  have u46 : ¬ P 179 := fun opp => c1891 opp u11 u9
  have u47 : ¬ P 189 := fun opp => c2648 arg0 opp u3 u1
  have u48 : P 185 := Classical.byContradiction fun opp => c278 u45 u25 arg1 u24 u46 u23 arg2 u22 u27 u21 opp u17 u20 u19 u47 u16 u28 u26 arg3 u18
  have u49 : ¬ P 229 := fun opp => c792 opp u48
  have u50 : ¬ P 233 := fun opp => c1675 opp u48 u0
  have u51 : ¬ P 225 := fun opp => c1700 opp u48 u1
  have u52 : ¬ P 221 := fun opp => c1715 opp u48 u29
  have u53 : ¬ P 217 := fun opp => c2863 arg0 opp u48 u3 u9
  exact c340 u40 u37 u53 u33 u41 u36 u52 u32 u42 u35 u51 u31 u39 u34 u49 u30 u43 u44 u50 u38

private theorem r3067 (P : Nat → Prop)
    (c3009 : C3009 P)
    (c3005 : C3005 P)
    (c7 : C7 P)
    (c19 : C19 P)
    (c41 : C41 P)
    (c42 : C42 P)
    (c45 : C45 P)
    (c51 : C51 P)
    (c8 : C8 P)
    (c11 : C11 P)
    (c10 : C10 P)
    (c15 : C15 P)
    (c20 : C20 P)
    (c22 : C22 P)
    (c27 : C27 P)
    (c35 : C35 P)
    (c302 : C302 P)
    (c296 : C296 P)
    (c308 : C308 P)
    (c299 : C299 P)
    (c297 : C297 P)
    (c293 : C293 P)
    (c290 : C290 P)
    (c287 : C287 P)
    (c284 : C284 P)
    (c281 : C281 P)
    (c305 : C305 P)
    (c1878 : C1878 P)
    (c1837 : C1837 P)
    (c50 : C50 P)
    (c17 : C17 P)
    (c364 : C364 P)
    (c358 : C358 P)
    (c352 : C352 P)
    (c346 : C346 P)
    (c361 : C361 P)
    (c355 : C355 P)
    (c349 : C349 P)
    (c343 : C343 P)
    (c370 : C370 P)
    (c1695 : C1695 P)
    (c1732 : C1732 P)
    (c1720 : C1720 P)
    (c1709 : C1709 P)
    (c1683 : C1683 P)
    (c1679 : C1679 P)
    (c1909 : C1909 P)
    (c1891 : C1891 P)
    (c2639 : C2639 P)
    (c278 : C278 P)
    (c792 : C792 P)
    (c1675 : C1675 P)
    (c1700 : C1700 P)
    (c1715 : C1715 P)
    (c2880 : C2880 P)
    (c340 : C340 P)
    : C3067 P := by
  intro arg0 arg1 arg2 arg3 arg4
  have u0 : P 29 := Classical.byContradiction fun opp => c3009 opp
  have u1 : P 19 := Classical.byContradiction fun opp => c3005 opp
  have u2 : P 10 := Classical.byContradiction fun opp => c7 arg4 opp
  have u3 : P 20 := Classical.byContradiction fun opp => c19 u2 opp
  have u4 : P 21 := Classical.byContradiction fun opp => c41 u3 opp
  have u5 : P 23 := Classical.byContradiction fun opp => c42 u4 opp
  have u6 : P 26 := Classical.byContradiction fun opp => c45 u5 opp
  have u7 : P 27 := Classical.byContradiction fun opp => c51 u6 opp
  have u8 : P 5 := Classical.byContradiction fun opp => c8 arg4 opp
  have u9 : P 6 := Classical.byContradiction fun opp => c11 u8 opp
  have u10 : P 7 := Classical.byContradiction fun opp => c10 u8 opp
  have u11 : P 8 := Classical.byContradiction fun opp => c15 u10 opp
  have u12 : P 11 := Classical.byContradiction fun opp => c20 u2 opp
  have u13 : P 13 := Classical.byContradiction fun opp => c22 u12 opp
  have u14 : P 16 := Classical.byContradiction fun opp => c27 u13 opp
  have u15 : P 17 := Classical.byContradiction fun opp => c35 u14 opp
  have u16 : ¬ P 190 := fun opp => c302 opp arg4 u9 u11 u15 u7
  have u17 : ¬ P 186 := fun opp => c296 opp arg4 u9 u11 u15 u7
  have u18 : ¬ P 194 := fun opp => c308 opp arg4 u9 u11 u15 u7
  have u19 : ¬ P 188 := fun opp => c299 opp arg4 u9 u11 u15 u7
  have u20 : ¬ P 187 := fun opp => c297 opp arg4 u9 u11 u15 u7
  have u21 : ¬ P 184 := fun opp => c293 opp arg4 u9 u11 u15 u7
  have u22 : ¬ P 182 := fun opp => c290 opp arg4 u9 u11 u15 u7
  have u23 : ¬ P 180 := fun opp => c287 opp arg4 u9 u11 u15 u7
  have u24 : ¬ P 178 := fun opp => c284 opp arg4 u9 u11 u15 u7
  have u25 : ¬ P 176 := fun opp => c281 opp arg4 u9 u11 u15 u7
  have u26 : ¬ P 192 := fun opp => c305 opp arg4 u9 u11 u15 u7
  have u27 : ¬ P 183 := fun opp => c1878 opp u15 u9
  have u28 : ¬ P 191 := fun opp => c1837 opp u15 u9
  have u29 : P 30 := Classical.byContradiction fun opp => c50 u6 opp
  have u30 : P 9 := Classical.byContradiction fun opp => c17 u11 opp
  have u31 : ¬ P 230 := fun opp => c364 opp u10 u11 u30 u1 u0
  have u32 : ¬ P 226 := fun opp => c358 opp u10 u11 u30 u1 u0
  have u33 : ¬ P 222 := fun opp => c352 opp u10 u11 u30 u1 u0
  have u34 : ¬ P 218 := fun opp => c346 opp u10 u11 u30 u1 u0
  have u35 : ¬ P 228 := fun opp => c361 opp u10 u11 u30 u1 u0
  have u36 : ¬ P 224 := fun opp => c355 opp u10 u11 u30 u1 u0
  have u37 : ¬ P 220 := fun opp => c349 opp u10 u11 u30 u1 u0
  have u38 : ¬ P 216 := fun opp => c343 opp u10 u11 u30 u1 u0
  have u39 : ¬ P 234 := fun opp => c370 opp u10 u11 u30 u1 u0
  have u40 : ¬ P 227 := fun opp => c1695 opp u1 u30
  have u41 : ¬ P 215 := fun opp => c1732 opp u30 u11
  have u42 : ¬ P 219 := fun opp => c1720 opp u30 u11
  have u43 : ¬ P 223 := fun opp => c1709 opp u1 u11
  have u44 : ¬ P 231 := fun opp => c1683 opp u1 u11
  have u45 : ¬ P 232 := fun opp => c1679 opp u0 u11
  have u46 : ¬ P 175 := fun opp => c1909 opp u11 u9
  have u47 : ¬ P 179 := fun opp => c1891 opp u11 u9
  have u48 : ¬ P 189 := fun opp => c2639 arg0 opp u4 u1
  have u49 : P 185 := Classical.byContradiction fun opp => c278 u46 u25 arg1 u24 u47 u23 arg2 u22 u27 u21 opp u17 u20 u19 u48 u16 u28 u26 arg3 u18
  have u50 : ¬ P 229 := fun opp => c792 opp u49
  have u51 : ¬ P 233 := fun opp => c1675 opp u49 u0
  have u52 : ¬ P 225 := fun opp => c1700 opp u49 u1
  have u53 : ¬ P 221 := fun opp => c1715 opp u49 u30
  have u54 : ¬ P 217 := fun opp => c2880 arg0 opp u49 u29 u3 u9
  exact c340 u41 u38 u54 u34 u42 u37 u53 u33 u43 u36 u52 u32 u40 u35 u50 u31 u44 u45 u51 u39

private theorem r3068 (P : Nat → Prop)
    (c7 : C7 P)
    (c20 : C20 P)
    (c22 : C22 P)
    (c27 : C27 P)
    (c19 : C19 P)
    (c41 : C41 P)
    (c42 : C42 P)
    (c45 : C45 P)
    (c50 : C50 P)
    (c395 : C395 P)
    (c389 : C389 P)
    (c383 : C383 P)
    (c401 : C401 P)
    (c377 : C377 P)
    (c392 : C392 P)
    (c386 : C386 P)
    (c380 : C380 P)
    (c374 : C374 P)
    (c1581 : C1581 P)
    (c1619 : C1619 P)
    (c1583 : C1583 P)
    (c1599 : C1599 P)
    (c1668 : C1668 P)
    (c1642 : C1642 P)
    (c1629 : C1629 P)
    (c371 : C371 P)
    (c3039 : C3039 P)
    (c1659 : C1659 P)
    : C3068 P := by
  intro arg0 arg1 arg2 arg3 arg4
  have u0 : P 10 := Classical.byContradiction fun opp => c7 arg4 opp
  have u1 : P 11 := Classical.byContradiction fun opp => c20 u0 opp
  have u2 : P 13 := Classical.byContradiction fun opp => c22 u1 opp
  have u3 : P 16 := Classical.byContradiction fun opp => c27 u2 opp
  have u4 : P 20 := Classical.byContradiction fun opp => c19 u0 opp
  have u5 : P 21 := Classical.byContradiction fun opp => c41 u4 opp
  have u6 : P 23 := Classical.byContradiction fun opp => c42 u5 opp
  have u7 : P 26 := Classical.byContradiction fun opp => c45 u6 opp
  have u8 : P 30 := Classical.byContradiction fun opp => c50 u7 opp
  have u9 : ¬ P 250 := fun opp => c395 opp u0 u1 u2 u3 u8
  have u10 : ¬ P 246 := fun opp => c389 opp u0 u1 u2 u3 u8
  have u11 : ¬ P 242 := fun opp => c383 opp u0 u1 u2 u3 u8
  have u12 : ¬ P 254 := fun opp => c401 opp u0 u1 u2 u3 u8
  have u13 : ¬ P 238 := fun opp => c377 opp u0 u1 u2 u3 u8
  have u14 : ¬ P 248 := fun opp => c392 opp u0 u1 u2 u3 u8
  have u15 : ¬ P 244 := fun opp => c386 opp u0 u1 u2 u3 u8
  have u16 : ¬ P 240 := fun opp => c380 opp u0 u1 u2 u3 u8
  have u17 : ¬ P 236 := fun opp => c374 opp u0 u1 u2 u3 u8
  have u18 : ¬ P 252 := fun opp => c1581 opp u8 u1
  have u19 : ¬ P 243 := fun opp => c1619 opp u3 u1
  have u20 : ¬ P 251 := fun opp => c1583 opp u3 u1
  have u21 : ¬ P 247 := fun opp => c1599 opp u3 u2
  have u22 : ¬ P 235 := fun opp => c1668 opp u2 u1
  have u23 : ¬ P 239 := fun opp => c1642 opp u2 u1
  have u24 : ¬ P 241 := fun opp => c1629 opp arg0 arg4
  have u25 : P 237 := Classical.byContradiction fun opp => c371 u22 u17 opp u13 u23 u16 u24 u11 u19 u15 arg3 u10 u21 u14 arg2 u9 u20 u18 arg1 u12
  have u26 : ¬ P 2 := fun opp => c3039 arg0 arg1 arg2 arg3 u9 u10 u11 u12 u13 u14 u15 u16 u17 arg4 opp u19 u20 u21 u22 u23 u18
  exact c1659 u25 arg0 u26

private theorem r3069 (P : Nat → Prop)
    (c3009 : C3009 P)
    (c3005 : C3005 P)
    (c3001 : C3001 P)
    (c3065 : C3065 P)
    (c3066 : C3066 P)
    (c3067 : C3067 P)
    (c3068 : C3068 P)
    (c8 : C8 P)
    (c7 : C7 P)
    (c19 : C19 P)
    (c41 : C41 P)
    (c42 : C42 P)
    (c45 : C45 P)
    (c51 : C51 P)
    (c11 : C11 P)
    (c10 : C10 P)
    (c15 : C15 P)
    (c20 : C20 P)
    (c22 : C22 P)
    (c27 : C27 P)
    (c35 : C35 P)
    (c305 : C305 P)
    (c1837 : C1837 P)
    (c1878 : C1878 P)
    (c297 : C297 P)
    (c281 : C281 P)
    (c284 : C284 P)
    (c287 : C287 P)
    (c290 : C290 P)
    (c293 : C293 P)
    (c299 : C299 P)
    (c308 : C308 P)
    (c296 : C296 P)
    (c302 : C302 P)
    (c3040 : C3040 P)
    (c17 : C17 P)
    (c364 : C364 P)
    (c358 : C358 P)
    (c352 : C352 P)
    (c346 : C346 P)
    (c361 : C361 P)
    (c355 : C355 P)
    (c349 : C349 P)
    (c343 : C343 P)
    (c370 : C370 P)
    (c1695 : C1695 P)
    (c277 : C277 P)
    (c271 : C271 P)
    (c268 : C268 P)
    (c265 : C265 P)
    (c262 : C262 P)
    (c259 : C259 P)
    (c256 : C256 P)
    (c253 : C253 P)
    (c250 : C250 P)
    (c274 : C274 P)
    (c1945 : C1945 P)
    (c1959 : C1959 P)
    (c1927 : C1927 P)
    (c1732 : C1732 P)
    (c1720 : C1720 P)
    (c1709 : C1709 P)
    (c1683 : C1683 P)
    (c1679 : C1679 P)
    (c1909 : C1909 P)
    (c1891 : C1891 P)
    (c1986 : C1986 P)
    (c1970 : C1970 P)
    (c792 : C792 P)
    (c1675 : C1675 P)
    (c1700 : C1700 P)
    (c1715 : C1715 P)
    (c1864 : C1864 P)
    (c340 : C340 P)
    (c3041 : C3041 P)
    (c2868 : C2868 P)
    (c247 : C247 P)
    : C3069 P := by
  intro arg0 arg1 arg2 arg3 arg4
  have u0 : P 29 := Classical.byContradiction fun opp => c3009 opp
  have u1 : P 19 := Classical.byContradiction fun opp => c3005 opp
  have u2 : P 18 := Classical.byContradiction fun opp => c3001 opp
  have u3 : ¬ P 245 := fun opp => c3065 opp arg1 arg2 arg3 arg4
  have u4 : ¬ P 249 := fun opp => c3066 opp arg1 arg2 arg3 arg4
  have u5 : ¬ P 253 := fun opp => c3067 opp arg1 arg2 arg3 arg4
  have u6 : ¬ P 157 := fun opp => c3068 opp u5 u4 u3 arg4
  have u7 : P 5 := Classical.byContradiction fun opp => c8 arg4 opp
  have u8 : P 10 := Classical.byContradiction fun opp => c7 arg4 opp
  have u9 : P 20 := Classical.byContradiction fun opp => c19 u8 opp
  have u10 : P 21 := Classical.byContradiction fun opp => c41 u9 opp
  have u11 : P 23 := Classical.byContradiction fun opp => c42 u10 opp
  have u12 : P 26 := Classical.byContradiction fun opp => c45 u11 opp
  have u13 : P 27 := Classical.byContradiction fun opp => c51 u12 opp
  have u14 : P 6 := Classical.byContradiction fun opp => c11 u7 opp
  have u15 : P 7 := Classical.byContradiction fun opp => c10 u7 opp
  have u16 : P 8 := Classical.byContradiction fun opp => c15 u15 opp
  have u17 : P 11 := Classical.byContradiction fun opp => c20 u8 opp
  have u18 : P 13 := Classical.byContradiction fun opp => c22 u17 opp
  have u19 : P 16 := Classical.byContradiction fun opp => c27 u18 opp
  have u20 : P 17 := Classical.byContradiction fun opp => c35 u19 opp
  have u21 : ¬ P 192 := fun opp => c305 opp arg4 u14 u16 u20 u13
  have u22 : ¬ P 191 := fun opp => c1837 opp u20 u14
  have u23 : ¬ P 183 := fun opp => c1878 opp u20 u14
  have u24 : ¬ P 187 := fun opp => c297 opp arg4 u14 u16 u20 u13
  have u25 : ¬ P 176 := fun opp => c281 opp arg4 u14 u16 u20 u13
  have u26 : ¬ P 178 := fun opp => c284 opp arg4 u14 u16 u20 u13
  have u27 : ¬ P 180 := fun opp => c287 opp arg4 u14 u16 u20 u13
  have u28 : ¬ P 182 := fun opp => c290 opp arg4 u14 u16 u20 u13
  have u29 : ¬ P 184 := fun opp => c293 opp arg4 u14 u16 u20 u13
  have u30 : ¬ P 188 := fun opp => c299 opp arg4 u14 u16 u20 u13
  have u31 : ¬ P 194 := fun opp => c308 opp arg4 u14 u16 u20 u13
  have u32 : ¬ P 186 := fun opp => c296 opp arg4 u14 u16 u20 u13
  have u33 : ¬ P 190 := fun opp => c302 opp arg4 u14 u16 u20 u13
  have u34 : ¬ P 161 := fun opp => c3040 opp arg3 arg1 arg2 u33 u32 u31 u30 u29 u28 u27 u26 u25 u24 u23 u22 u21 u7
  have u35 : P 9 := Classical.byContradiction fun opp => c17 u16 opp
  have u36 : ¬ P 230 := fun opp => c364 opp u15 u16 u35 u1 u0
  have u37 : ¬ P 226 := fun opp => c358 opp u15 u16 u35 u1 u0
  have u38 : ¬ P 222 := fun opp => c352 opp u15 u16 u35 u1 u0
  have u39 : ¬ P 218 := fun opp => c346 opp u15 u16 u35 u1 u0
  have u40 : ¬ P 228 := fun opp => c361 opp u15 u16 u35 u1 u0
  have u41 : ¬ P 224 := fun opp => c355 opp u15 u16 u35 u1 u0
  have u42 : ¬ P 220 := fun opp => c349 opp u15 u16 u35 u1 u0
  have u43 : ¬ P 216 := fun opp => c343 opp u15 u16 u35 u1 u0
  have u44 : ¬ P 234 := fun opp => c370 opp u15 u16 u35 u1 u0
  have u45 : ¬ P 227 := fun opp => c1695 opp u1 u35
  have u46 : ¬ P 174 := fun opp => c277 opp arg4 u7 u15 u19 u12
  have u47 : ¬ P 170 := fun opp => c271 opp arg4 u7 u15 u19 u12
  have u48 : ¬ P 168 := fun opp => c268 opp arg4 u7 u15 u19 u12
  have u49 : ¬ P 166 := fun opp => c265 opp arg4 u7 u15 u19 u12
  have u50 : ¬ P 164 := fun opp => c262 opp arg4 u7 u15 u19 u12
  have u51 : ¬ P 162 := fun opp => c259 opp arg4 u7 u15 u19 u12
  have u52 : ¬ P 160 := fun opp => c256 opp arg4 u7 u15 u19 u12
  have u53 : ¬ P 158 := fun opp => c253 opp arg4 u7 u15 u19 u12
  have u54 : ¬ P 156 := fun opp => c250 opp arg4 u7 u15 u19 u12
  have u55 : ¬ P 172 := fun opp => c274 opp arg4 u7 u15 u19 u12
  have u56 : ¬ P 167 := fun opp => c1945 opp u19 u15
  have u57 : ¬ P 163 := fun opp => c1959 opp u19 u7
  have u58 : ¬ P 171 := fun opp => c1927 opp u19 u7
  have u59 : ¬ P 215 := fun opp => c1732 opp u35 u16
  have u60 : ¬ P 219 := fun opp => c1720 opp u35 u16
  have u61 : ¬ P 223 := fun opp => c1709 opp u1 u16
  have u62 : ¬ P 231 := fun opp => c1683 opp u1 u16
  have u63 : ¬ P 232 := fun opp => c1679 opp u0 u16
  have u64 : ¬ P 175 := fun opp => c1909 opp u16 u14
  have u65 : ¬ P 179 := fun opp => c1891 opp u16 u14
  have u66 : ¬ P 155 := fun opp => c1986 opp u15 u7
  have u67 : ¬ P 159 := fun opp => c1970 opp u15 u7
  have u68 : ¬ P 229 := fun opp => c792 opp arg0
  have u69 : ¬ P 233 := fun opp => c1675 opp arg0 u0
  have u70 : ¬ P 225 := fun opp => c1700 opp arg0 u1
  have u71 : ¬ P 221 := fun opp => c1715 opp arg0 u35
  have u72 : ¬ P 165 := fun opp => c1864 arg0 opp u2
  have u73 : P 217 := Classical.byContradiction fun opp => c340 u59 u43 opp u39 u60 u42 u71 u38 u61 u41 u70 u37 u45 u40 u68 u36 u62 u63 u69 u44
  have u74 : ¬ P 169 := fun opp => c3041 opp arg3 arg1 arg2 u73 u33 u32 u31 u30 u29 u28 u27 u26 u25 u24 u64 u65 u23 u22 u21 u14
  have u75 : ¬ P 173 := fun opp => c2868 u73 arg0 opp u12 u14
  exact c247 u66 u54 u6 u53 u67 u52 u34 u51 u57 u50 u72 u49 u56 u48 u74 u47 u58 u55 u75 u46

private theorem r3070 (P : Nat → Prop)
    (c3005 : C3005 P)
    (c7 : C7 P)
    (c19 : C19 P)
    (c41 : C41 P)
    (c42 : C42 P)
    (c45 : C45 P)
    (c51 : C51 P)
    (c8 : C8 P)
    (c11 : C11 P)
    (c10 : C10 P)
    (c15 : C15 P)
    (c20 : C20 P)
    (c22 : C22 P)
    (c27 : C27 P)
    (c35 : C35 P)
    (c302 : C302 P)
    (c296 : C296 P)
    (c308 : C308 P)
    (c299 : C299 P)
    (c297 : C297 P)
    (c293 : C293 P)
    (c290 : C290 P)
    (c287 : C287 P)
    (c284 : C284 P)
    (c281 : C281 P)
    (c305 : C305 P)
    (c1878 : C1878 P)
    (c1837 : C1837 P)
    (c277 : C277 P)
    (c271 : C271 P)
    (c268 : C268 P)
    (c265 : C265 P)
    (c262 : C262 P)
    (c259 : C259 P)
    (c256 : C256 P)
    (c253 : C253 P)
    (c250 : C250 P)
    (c274 : C274 P)
    (c1945 : C1945 P)
    (c1959 : C1959 P)
    (c1927 : C1927 P)
    (c1909 : C1909 P)
    (c1891 : C1891 P)
    (c1986 : C1986 P)
    (c1970 : C1970 P)
    (c3040 : C3040 P)
    (c3065 : C3065 P)
    (c3066 : C3066 P)
    (c3067 : C3067 P)
    (c3068 : C3068 P)
    (c3069 : C3069 P)
    (c278 : C278 P)
    (c1844 : C1844 P)
    (c1845 : C1845 P)
    (c2709 : C2709 P)
    (c247 : C247 P)
    : C3070 P := by
  intro arg0 arg1 arg2 arg3
  have u0 : P 19 := Classical.byContradiction fun opp => c3005 opp
  have u1 : P 10 := Classical.byContradiction fun opp => c7 arg3 opp
  have u2 : P 20 := Classical.byContradiction fun opp => c19 u1 opp
  have u3 : P 21 := Classical.byContradiction fun opp => c41 u2 opp
  have u4 : P 23 := Classical.byContradiction fun opp => c42 u3 opp
  have u5 : P 26 := Classical.byContradiction fun opp => c45 u4 opp
  have u6 : P 27 := Classical.byContradiction fun opp => c51 u5 opp
  have u7 : P 5 := Classical.byContradiction fun opp => c8 arg3 opp
  have u8 : P 6 := Classical.byContradiction fun opp => c11 u7 opp
  have u9 : P 7 := Classical.byContradiction fun opp => c10 u7 opp
  have u10 : P 8 := Classical.byContradiction fun opp => c15 u9 opp
  have u11 : P 11 := Classical.byContradiction fun opp => c20 u1 opp
  have u12 : P 13 := Classical.byContradiction fun opp => c22 u11 opp
  have u13 : P 16 := Classical.byContradiction fun opp => c27 u12 opp
  have u14 : P 17 := Classical.byContradiction fun opp => c35 u13 opp
  have u15 : ¬ P 190 := fun opp => c302 opp arg3 u8 u10 u14 u6
  have u16 : ¬ P 186 := fun opp => c296 opp arg3 u8 u10 u14 u6
  have u17 : ¬ P 194 := fun opp => c308 opp arg3 u8 u10 u14 u6
  have u18 : ¬ P 188 := fun opp => c299 opp arg3 u8 u10 u14 u6
  have u19 : ¬ P 187 := fun opp => c297 opp arg3 u8 u10 u14 u6
  have u20 : ¬ P 184 := fun opp => c293 opp arg3 u8 u10 u14 u6
  have u21 : ¬ P 182 := fun opp => c290 opp arg3 u8 u10 u14 u6
  have u22 : ¬ P 180 := fun opp => c287 opp arg3 u8 u10 u14 u6
  have u23 : ¬ P 178 := fun opp => c284 opp arg3 u8 u10 u14 u6
  have u24 : ¬ P 176 := fun opp => c281 opp arg3 u8 u10 u14 u6
  have u25 : ¬ P 192 := fun opp => c305 opp arg3 u8 u10 u14 u6
  have u26 : ¬ P 183 := fun opp => c1878 opp u14 u8
  have u27 : ¬ P 191 := fun opp => c1837 opp u14 u8
  have u28 : ¬ P 174 := fun opp => c277 opp arg3 u7 u9 u13 u5
  have u29 : ¬ P 170 := fun opp => c271 opp arg3 u7 u9 u13 u5
  have u30 : ¬ P 168 := fun opp => c268 opp arg3 u7 u9 u13 u5
  have u31 : ¬ P 166 := fun opp => c265 opp arg3 u7 u9 u13 u5
  have u32 : ¬ P 164 := fun opp => c262 opp arg3 u7 u9 u13 u5
  have u33 : ¬ P 162 := fun opp => c259 opp arg3 u7 u9 u13 u5
  have u34 : ¬ P 160 := fun opp => c256 opp arg3 u7 u9 u13 u5
  have u35 : ¬ P 158 := fun opp => c253 opp arg3 u7 u9 u13 u5
  have u36 : ¬ P 156 := fun opp => c250 opp arg3 u7 u9 u13 u5
  have u37 : ¬ P 172 := fun opp => c274 opp arg3 u7 u9 u13 u5
  have u38 : ¬ P 167 := fun opp => c1945 opp u13 u9
  have u39 : ¬ P 163 := fun opp => c1959 opp u13 u7
  have u40 : ¬ P 171 := fun opp => c1927 opp u13 u7
  have u41 : ¬ P 175 := fun opp => c1909 opp u10 u8
  have u42 : ¬ P 179 := fun opp => c1891 opp u10 u8
  have u43 : ¬ P 155 := fun opp => c1986 opp u9 u7
  have u44 : ¬ P 159 := fun opp => c1970 opp u9 u7
  have u45 : ¬ P 161 := fun opp => c3040 opp arg2 arg0 arg1 u15 u16 u17 u18 u20 u21 u22 u23 u24 u19 u26 u27 u25 u7
  have u46 : ¬ P 245 := fun opp => c3065 opp arg0 arg1 arg2 arg3
  have u47 : ¬ P 249 := fun opp => c3066 opp arg0 arg1 arg2 arg3
  have u48 : ¬ P 253 := fun opp => c3067 opp arg0 arg1 arg2 arg3
  have u49 : ¬ P 157 := fun opp => c3068 opp u48 u47 u46 arg3
  have u50 : ¬ P 185 := fun opp => c3069 opp arg0 arg1 arg2 arg3
  have u51 : P 189 := Classical.byContradiction fun opp => c278 u41 u24 arg0 u23 u42 u22 arg1 u21 u26 u20 u50 u16 u19 u18 opp u15 u27 u25 arg2 u17
  have u52 : ¬ P 173 := fun opp => c1844 u51 opp u0
  have u53 : ¬ P 169 := fun opp => c1845 u51 opp u0
  have u54 : ¬ P 165 := fun opp => c2709 u51 opp u0 u13
  exact c247 u43 u36 u49 u35 u44 u34 u45 u33 u39 u32 u54 u31 u38 u30 u53 u29 u40 u37 u52 u28

private theorem r3073 (P : Nat → Prop)
    (c3003 : C3003 P)
    (c2944 : C2944 P)
    (c3009 : C3009 P)
    (c3010 : C3010 P)
    (c933 : C933 P)
    (c732 : C732 P)
    (c51 : C51 P)
    (c882 : C882 P)
    (c653 : C653 P)
    (c656 : C656 P)
    (c659 : C659 P)
    (c662 : C662 P)
    (c663 : C663 P)
    (c665 : C665 P)
    (c668 : C668 P)
    (c671 : C671 P)
    (c674 : C674 P)
    (c675 : C675 P)
    (c680 : C680 P)
    (c651 : C651 P)
    (c657 : C657 P)
    (c50 : C50 P)
    (c889 : C889 P)
    (c2417 : C2417 P)
    (c650 : C650 P)
    : C3073 P := by
  intro arg0 arg1 arg2 arg3
  have u0 : P 28 := Classical.byContradiction fun opp => c3003 opp
  have u1 : P 34 := Classical.byContradiction fun opp => c2944 opp
  have u2 : P 29 := Classical.byContradiction fun opp => c3009 opp
  have u3 : ¬ P 427 := fun opp => c3010 opp
  have u4 : ¬ P 421 := fun opp => c933 opp arg2 arg3
  have u5 : ¬ P 417 := fun opp => c732 opp arg2
  have u6 : P 27 := Classical.byContradiction fun opp => c51 arg3 opp
  have u7 : ¬ P 432 := fun opp => c882 opp u1 u6
  have u8 : ¬ P 416 := fun opp => c653 opp arg3 u6 u0 u2 u1
  have u9 : ¬ P 418 := fun opp => c656 opp arg3 u6 u0 u2 u1
  have u10 : ¬ P 420 := fun opp => c659 opp arg3 u6 u0 u2 u1
  have u11 : ¬ P 422 := fun opp => c662 opp arg3 u6 u0 u2 u1
  have u12 : ¬ P 423 := fun opp => c663 opp arg3 u6 u0 u2 u1
  have u13 : ¬ P 424 := fun opp => c665 opp arg3 u6 u0 u2 u1
  have u14 : ¬ P 426 := fun opp => c668 opp arg3 u6 u0 u2 u1
  have u15 : ¬ P 428 := fun opp => c671 opp arg3 u6 u0 u2 u1
  have u16 : ¬ P 430 := fun opp => c674 opp arg3 u6 u0 u2 u1
  have u17 : ¬ P 431 := fun opp => c675 opp arg3 u6 u0 u2 u1
  have u18 : ¬ P 434 := fun opp => c680 opp arg3 u6 u0 u2 u1
  have u19 : ¬ P 415 := fun opp => c651 opp arg3 u6 u0 u2 u1
  have u20 : ¬ P 419 := fun opp => c657 opp arg3 u6 u0 u2 u1
  have u21 : P 30 := Classical.byContradiction fun opp => c50 arg3 opp
  have u22 : ¬ P 429 := fun opp => c889 opp arg0 u21
  have u23 : ¬ P 425 := fun opp => c2417 opp arg0 u21 u2
  exact c650 u19 u8 u5 u9 u20 u10 u4 u11 u12 u13 u23 u14 u3 u15 u22 u16 u17 u7 arg1 u18

private theorem r3074 (P : Nat → Prop)
    (c2944 : C2944 P)
    (c3003 : C3003 P)
    (c3009 : C3009 P)
    (c3010 : C3010 P)
    (c3000 : C3000 P)
    (c1202 : C1202 P)
    (c760 : C760 P)
    (c41 : C41 P)
    (c42 : C42 P)
    (c45 : C45 P)
    (c933 : C933 P)
    (c732 : C732 P)
    (c50 : C50 P)
    (c57 : C57 P)
    (c43 : C43 P)
    (c46 : C46 P)
    (c51 : C51 P)
    (c563 : C563 P)
    (c587 : C587 P)
    (c584 : C584 P)
    (c581 : C581 P)
    (c578 : C578 P)
    (c575 : C575 P)
    (c572 : C572 P)
    (c569 : C569 P)
    (c566 : C566 P)
    (c560 : C560 P)
    (c1112 : C1112 P)
    (c1086 : C1086 P)
    (c882 : C882 P)
    (c544 : C544 P)
    (c538 : C538 P)
    (c556 : C556 P)
    (c547 : C547 P)
    (c541 : C541 P)
    (c535 : C535 P)
    (c532 : C532 P)
    (c529 : C529 P)
    (c550 : C550 P)
    (c1156 : C1156 P)
    (c1097 : C1097 P)
    (c1197 : C1197 P)
    (c1158 : C1158 P)
    (c653 : C653 P)
    (c656 : C656 P)
    (c659 : C659 P)
    (c662 : C662 P)
    (c663 : C663 P)
    (c665 : C665 P)
    (c668 : C668 P)
    (c671 : C671 P)
    (c674 : C674 P)
    (c675 : C675 P)
    (c680 : C680 P)
    (c651 : C651 P)
    (c657 : C657 P)
    (c1139 : C1139 P)
    (c1128 : C1128 P)
    (c1178 : C1178 P)
    (c1222 : C1222 P)
    (c1211 : C1211 P)
    (c733 : C733 P)
    (c962 : C962 P)
    (c963 : C963 P)
    (c526 : C526 P)
    (c747 : C747 P)
    (c1089 : C1089 P)
    (c2418 : C2418 P)
    (c650 : C650 P)
    (c725 : C725 P)
    (c891 : C891 P)
    (c557 : C557 P)
    : C3074 P := by
  intro arg0 arg1 arg2 arg3 arg4
  have u0 : P 34 := Classical.byContradiction fun opp => c2944 opp
  have u1 : P 28 := Classical.byContradiction fun opp => c3003 opp
  have u2 : P 29 := Classical.byContradiction fun opp => c3009 opp
  have u3 : ¬ P 427 := fun opp => c3010 opp
  have u4 : P 25 := Classical.byContradiction fun opp => c3000 opp
  have u5 : ¬ P 341 := fun opp => c1202 opp arg1 arg4
  have u6 : ¬ P 337 := fun opp => c760 opp arg1
  have u7 : P 21 := Classical.byContradiction fun opp => c41 arg4 opp
  have u8 : P 23 := Classical.byContradiction fun opp => c42 u7 opp
  have u9 : P 26 := Classical.byContradiction fun opp => c45 u8 opp
  have u10 : ¬ P 421 := fun opp => c933 opp arg3 u9
  have u11 : ¬ P 417 := fun opp => c732 opp arg3
  have u12 : P 30 := Classical.byContradiction fun opp => c50 u9 opp
  have u13 : P 31 := Classical.byContradiction fun opp => c57 u12 opp
  have u14 : P 22 := Classical.byContradiction fun opp => c43 u7 opp
  have u15 : P 24 := Classical.byContradiction fun opp => c46 u8 opp
  have u16 : P 27 := Classical.byContradiction fun opp => c51 u9 opp
  have u17 : ¬ P 358 := fun opp => c563 opp arg4 u14 u15 u16 u13
  have u18 : ¬ P 374 := fun opp => c587 opp arg4 u14 u15 u16 u13
  have u19 : ¬ P 372 := fun opp => c584 opp arg4 u14 u15 u16 u13
  have u20 : ¬ P 370 := fun opp => c581 opp arg4 u14 u15 u16 u13
  have u21 : ¬ P 368 := fun opp => c578 opp arg4 u14 u15 u16 u13
  have u22 : ¬ P 366 := fun opp => c575 opp arg4 u14 u15 u16 u13
  have u23 : ¬ P 364 := fun opp => c572 opp arg4 u14 u15 u16 u13
  have u24 : ¬ P 362 := fun opp => c569 opp arg4 u14 u15 u16 u13
  have u25 : ¬ P 360 := fun opp => c566 opp arg4 u14 u15 u16 u13
  have u26 : ¬ P 356 := fun opp => c560 opp arg4 u14 u15 u16 u13
  have u27 : ¬ P 363 := fun opp => c1112 opp u16 u14
  have u28 : ¬ P 371 := fun opp => c1086 opp u16 u14
  have u29 : ¬ P 432 := fun opp => c882 opp u0 u16
  have u30 : ¬ P 346 := fun opp => c544 opp arg4 u7 u8 u9 u12
  have u31 : ¬ P 342 := fun opp => c538 opp arg4 u7 u8 u9 u12
  have u32 : ¬ P 354 := fun opp => c556 opp arg4 u7 u8 u9 u12
  have u33 : ¬ P 348 := fun opp => c547 opp arg4 u7 u8 u9 u12
  have u34 : ¬ P 344 := fun opp => c541 opp arg4 u7 u8 u9 u12
  have u35 : ¬ P 340 := fun opp => c535 opp arg4 u7 u8 u9 u12
  have u36 : ¬ P 338 := fun opp => c532 opp arg4 u7 u8 u9 u12
  have u37 : ¬ P 336 := fun opp => c529 opp arg4 u7 u8 u9 u12
  have u38 : ¬ P 350 := fun opp => c550 opp arg4 u7 u8 u9 u12
  have u39 : ¬ P 352 := fun opp => c1156 opp u12 u7
  have u40 : ¬ P 367 := fun opp => c1097 opp u16 u15
  have u41 : ¬ P 343 := fun opp => c1197 opp u9 u7
  have u42 : ¬ P 351 := fun opp => c1158 opp u9 u7
  have u43 : ¬ P 416 := fun opp => c653 opp u9 u16 u1 u2 u0
  have u44 : ¬ P 418 := fun opp => c656 opp u9 u16 u1 u2 u0
  have u45 : ¬ P 420 := fun opp => c659 opp u9 u16 u1 u2 u0
  have u46 : ¬ P 422 := fun opp => c662 opp u9 u16 u1 u2 u0
  have u47 : ¬ P 423 := fun opp => c663 opp u9 u16 u1 u2 u0
  have u48 : ¬ P 424 := fun opp => c665 opp u9 u16 u1 u2 u0
  have u49 : ¬ P 426 := fun opp => c668 opp u9 u16 u1 u2 u0
  have u50 : ¬ P 428 := fun opp => c671 opp u9 u16 u1 u2 u0
  have u51 : ¬ P 430 := fun opp => c674 opp u9 u16 u1 u2 u0
  have u52 : ¬ P 431 := fun opp => c675 opp u9 u16 u1 u2 u0
  have u53 : ¬ P 434 := fun opp => c680 opp u9 u16 u1 u2 u0
  have u54 : ¬ P 415 := fun opp => c651 opp u9 u16 u1 u2 u0
  have u55 : ¬ P 419 := fun opp => c657 opp u9 u16 u1 u2 u0
  have u56 : ¬ P 355 := fun opp => c1139 opp u15 u14
  have u57 : ¬ P 359 := fun opp => c1128 opp u15 u14
  have u58 : ¬ P 347 := fun opp => c1178 opp u9 u8
  have u59 : ¬ P 335 := fun opp => c1222 opp u8 u7
  have u60 : ¬ P 339 := fun opp => c1211 opp u8 u7
  have u61 : ¬ P 345 := fun opp => c733 arg0 opp
  have u62 : ¬ P 365 := fun opp => c962 arg0 opp u1
  have u63 : ¬ P 349 := fun opp => c963 arg0 opp u13
  have u64 : P 353 := Classical.byContradiction fun opp => c526 u59 u37 u6 u36 u60 u35 u5 u31 u41 u34 u61 u30 u58 u33 u63 u38 u42 u39 opp u32
  have u65 : ¬ P 373 := fun opp => c747 opp u64
  have u66 : ¬ P 369 := fun opp => c1089 opp u64 u2
  have u67 : ¬ P 425 := fun opp => c2418 opp u64 arg3 u12
  have u68 : P 429 := Classical.byContradiction fun opp => c650 u54 u43 u11 u44 u55 u45 u10 u46 u47 u48 u67 u49 u3 u50 opp u51 u52 u29 arg2 u53
  have u69 : ¬ P 361 := fun opp => c725 u68 opp
  have u70 : ¬ P 357 := fun opp => c891 u68 opp u4
  exact c557 u56 u26 u70 u17 u57 u25 u69 u24 u27 u23 u62 u22 u40 u21 u66 u20 u28 u19 u65 u18

private theorem r3076 (P : Nat → Prop)
    (c3003 : C3003 P)
    (c3009 : C3009 P)
    (c2944 : C2944 P)
    (c3010 : C3010 P)
    (c3000 : C3000 P)
    (c41 : C41 P)
    (c42 : C42 P)
    (c45 : C45 P)
    (c933 : C933 P)
    (c732 : C732 P)
    (c51 : C51 P)
    (c882 : C882 P)
    (c653 : C653 P)
    (c656 : C656 P)
    (c659 : C659 P)
    (c662 : C662 P)
    (c663 : C663 P)
    (c665 : C665 P)
    (c668 : C668 P)
    (c671 : C671 P)
    (c674 : C674 P)
    (c675 : C675 P)
    (c680 : C680 P)
    (c651 : C651 P)
    (c657 : C657 P)
    (c50 : C50 P)
    (c909 : C909 P)
    (c987 : C987 P)
    (c650 : C650 P)
    (c725 : C725 P)
    (c891 : C891 P)
    (c3045 : C3045 P)
    : C3076 P := by
  intro arg0 arg1 arg2 arg3
  have u0 : P 28 := Classical.byContradiction fun opp => c3003 opp
  have u1 : P 29 := Classical.byContradiction fun opp => c3009 opp
  have u2 : P 34 := Classical.byContradiction fun opp => c2944 opp
  have u3 : ¬ P 427 := fun opp => c3010 opp
  have u4 : P 25 := Classical.byContradiction fun opp => c3000 opp
  have u5 : P 21 := Classical.byContradiction fun opp => c41 arg3 opp
  have u6 : P 23 := Classical.byContradiction fun opp => c42 u5 opp
  have u7 : P 26 := Classical.byContradiction fun opp => c45 u6 opp
  have u8 : ¬ P 421 := fun opp => c933 opp arg2 u7
  have u9 : ¬ P 417 := fun opp => c732 opp arg2
  have u10 : P 27 := Classical.byContradiction fun opp => c51 u7 opp
  have u11 : ¬ P 432 := fun opp => c882 opp u2 u10
  have u12 : ¬ P 416 := fun opp => c653 opp u7 u10 u0 u1 u2
  have u13 : ¬ P 418 := fun opp => c656 opp u7 u10 u0 u1 u2
  have u14 : ¬ P 420 := fun opp => c659 opp u7 u10 u0 u1 u2
  have u15 : ¬ P 422 := fun opp => c662 opp u7 u10 u0 u1 u2
  have u16 : ¬ P 423 := fun opp => c663 opp u7 u10 u0 u1 u2
  have u17 : ¬ P 424 := fun opp => c665 opp u7 u10 u0 u1 u2
  have u18 : ¬ P 426 := fun opp => c668 opp u7 u10 u0 u1 u2
  have u19 : ¬ P 428 := fun opp => c671 opp u7 u10 u0 u1 u2
  have u20 : ¬ P 430 := fun opp => c674 opp u7 u10 u0 u1 u2
  have u21 : ¬ P 431 := fun opp => c675 opp u7 u10 u0 u1 u2
  have u22 : ¬ P 434 := fun opp => c680 opp u7 u10 u0 u1 u2
  have u23 : ¬ P 415 := fun opp => c651 opp u7 u10 u0 u1 u2
  have u24 : ¬ P 419 := fun opp => c657 opp u7 u10 u0 u1 u2
  have u25 : P 30 := Classical.byContradiction fun opp => c50 u7 opp
  have u26 : ¬ P 425 := fun opp => c909 opp arg0 u25
  have u27 : ¬ P 373 := fun opp => c987 arg0 opp arg2
  have u28 : P 429 := Classical.byContradiction fun opp => c650 u23 u12 u9 u13 u24 u14 u8 u15 u16 u17 u26 u18 u3 u19 opp u20 u21 u11 arg1 u22
  have u29 : ¬ P 361 := fun opp => c725 u28 opp
  have u30 : ¬ P 357 := fun opp => c891 u28 opp u4
  exact c3045 arg0 u27 u29 u30 arg3 u5

private theorem r3079 (P : Nat → Prop)
    (c3037 : C3037 P)
    (c828 : C828 P)
    (c829 : C829 P)
    (c92 : C92 P)
    : C3079 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5 arg6 arg7 arg8 arg9 arg10 arg11 arg12 arg13 arg14 arg15 arg16 arg17
  have u0 : ¬ P 62 := fun opp => c3037 opp
  have u1 : ¬ P 74 := fun opp => c828 arg0 opp
  have u2 : ¬ P 73 := fun opp => c829 arg0 opp
  exact c92 arg9 arg5 arg16 arg14 arg10 arg6 arg1 u0 arg11 arg7 arg2 arg8 arg17 arg15 arg3 arg4 arg12 arg13 u2 u1

private theorem r3080 (P : Nat → Prop)
    (c3037 : C3037 P)
    (c8 : C8 P)
    (c2348 : C2348 P)
    (c2332 : C2332 P)
    (c7 : C7 P)
    (c20 : C20 P)
    (c2322 : C2322 P)
    (c2293 : C2293 P)
    (c19 : C19 P)
    (c41 : C41 P)
    (c2291 : C2291 P)
    (c23 : C23 P)
    (c2252 : C2252 P)
    (c2216 : C2216 P)
    (c43 : C43 P)
    (c2213 : C2213 P)
    (c11 : C11 P)
    (c2280 : C2280 P)
    (c2264 : C2264 P)
    (c2237 : C2237 P)
    (c2309 : C2309 P)
    (c2313 : C2313 P)
    (c2223 : C2223 P)
    (c2229 : C2229 P)
    (c2242 : C2242 P)
    (c2246 : C2246 P)
    (c2320 : C2320 P)
    (c2330 : C2330 P)
    (c2346 : C2346 P)
    (c2234 : C2234 P)
    (c2299 : C2299 P)
    (c2304 : C2304 P)
    (c2317 : C2317 P)
    (c2329 : C2329 P)
    (c2257 : C2257 P)
    (c2262 : C2262 P)
    (c2270 : C2270 P)
    (c2277 : C2277 P)
    (c2278 : C2278 P)
    (c3079 : C3079 P)
    (c123 : C123 P)
    (c825 : C825 P)
    (c826 : C826 P)
    (c92 : C92 P)
    : C3080 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5 arg6 arg7 arg8
  have u0 : ¬ P 62 := fun opp => c3037 opp
  have u1 : P 5 := Classical.byContradiction fun opp => c8 arg8 opp
  have u2 : ¬ P 55 := fun opp => c2348 opp u1 arg2
  have u3 : ¬ P 59 := fun opp => c2332 opp u1 arg2
  have u4 : P 10 := Classical.byContradiction fun opp => c7 arg8 opp
  have u5 : P 11 := Classical.byContradiction fun opp => c20 u4 opp
  have u6 : ¬ P 63 := fun opp => c2322 opp u5 arg2
  have u7 : ¬ P 71 := fun opp => c2293 opp u5 arg2
  have u8 : P 20 := Classical.byContradiction fun opp => c19 u4 opp
  have u9 : P 21 := Classical.byContradiction fun opp => c41 u8 opp
  have u10 : ¬ P 72 := fun opp => c2291 opp u9 arg2
  have u11 : P 12 := Classical.byContradiction fun opp => c23 u5 opp
  have u12 : ¬ P 83 := fun opp => c2252 opp u11 arg7
  have u13 : ¬ P 91 := fun opp => c2216 opp u11 arg7
  have u14 : P 22 := Classical.byContradiction fun opp => c43 u9 opp
  have u15 : ¬ P 92 := fun opp => c2213 opp u14 arg7
  have u16 : P 6 := Classical.byContradiction fun opp => c11 u1 opp
  have u17 : ¬ P 75 := fun opp => c2280 opp u16 arg7
  have u18 : ¬ P 79 := fun opp => c2264 opp u16 arg7
  have u19 : ¬ P 87 := fun opp => c2237 opp u11 u16
  have u20 : ¬ P 67 := fun opp => c2309 opp u5 u1
  have u21 : ¬ P 66 := fun opp => c2313 opp u5 arg0
  have u22 : ¬ P 90 := fun opp => c2223 opp u11 arg0
  have u23 : ¬ P 89 := fun opp => c2229 opp u11 arg0
  have u24 : ¬ P 86 := fun opp => c2242 opp u11 arg0
  have u25 : ¬ P 85 := fun opp => c2246 opp u11 arg0
  have u26 : ¬ P 64 := fun opp => c2320 opp arg2 arg0
  have u27 : ¬ P 60 := fun opp => c2330 opp arg2 arg0
  have u28 : ¬ P 56 := fun opp => c2346 opp arg2 arg0
  have u29 : ¬ P 88 := fun opp => c2234 opp u16 arg0
  have u30 : ¬ P 70 := fun opp => c2299 opp u1 arg0
  have u31 : ¬ P 69 := fun opp => c2304 opp u1 arg0
  have u32 : ¬ P 65 := fun opp => c2317 opp u5 arg0
  have u33 : ¬ P 61 := fun opp => c2329 opp arg2 arg0
  have u34 : ¬ P 82 := fun opp => c2257 opp arg7 arg0
  have u35 : ¬ P 80 := fun opp => c2262 opp arg7 arg0
  have u36 : ¬ P 78 := fun opp => c2270 opp arg7 arg0
  have u37 : ¬ P 77 := fun opp => c2277 opp arg7 arg0
  have u38 : ¬ P 76 := fun opp => c2278 opp arg7 arg0
  have u39 : ¬ P 93 := fun opp => c3079 opp u33 u32 u31 u30 u28 u27 u26 u21 u2 u3 u6 u7 u10 arg3 arg4 arg5 u20
  have u40 : P 94 := Classical.byContradiction fun opp => c123 u17 u38 u37 u36 u18 u35 arg1 u34 u12 arg6 u25 u24 u19 u29 u23 u22 u13 u15 u39 opp
  have u41 : ¬ P 74 := fun opp => c825 u40 opp
  have u42 : ¬ P 73 := fun opp => c826 u40 opp
  exact c92 u2 u28 arg5 arg3 u3 u27 u33 u0 u6 u26 u32 u21 u20 arg4 u31 u30 u7 u10 u42 u41

private theorem r3084 (P : Nat → Prop)
    (c19 : C19 P)
    (c41 : C41 P)
    (c42 : C42 P)
    (c20 : C20 P)
    (c22 : C22 P)
    (c823 : C823 P)
    (c2177 : C2177 P)
    (c2187 : C2187 P)
    (c2151 : C2151 P)
    (c154 : C154 P)
    : C3084 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5 arg6 arg7 arg8 arg9 arg10 arg11 arg12 arg13 arg14 arg15 arg16 arg17 arg18
  have u0 : P 20 := Classical.byContradiction fun opp => c19 arg18 opp
  have u1 : P 21 := Classical.byContradiction fun opp => c41 u0 opp
  have u2 : P 23 := Classical.byContradiction fun opp => c42 u1 opp
  have u3 : P 11 := Classical.byContradiction fun opp => c20 arg18 opp
  have u4 : P 13 := Classical.byContradiction fun opp => c22 u3 opp
  have u5 : ¬ P 109 := fun opp => c823 opp arg0
  have u6 : ¬ P 105 := fun opp => c2177 opp arg0 u4
  have u7 : ¬ P 101 := fun opp => c2187 opp arg0 arg17
  have u8 : ¬ P 113 := fun opp => c2151 opp arg0 u2
  exact c154 arg16 arg15 arg1 arg14 arg13 arg12 u7 arg3 arg11 arg10 u6 arg2 arg9 arg8 u5 arg7 arg6 arg5 u8 arg4

private theorem r3088 (P : Nat → Prop)
    (c5 : C5 P)
    (c2250 : C2250 P)
    (c3080 : C3080 P)
    : C3088 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5 arg6
  have u0 : P 3 := Classical.byContradiction fun opp => c5 arg6 opp
  have u1 : ¬ P 84 := fun opp => c2250 opp u0 arg0
  exact c3080 arg0 arg1 arg6 arg3 arg4 arg5 u1 u0 arg2

private theorem r3091 (P : Nat → Prop)
    (c3001 : C3001 P)
    (c2999 : C2999 P)
    (c19 : C19 P)
    (c1631 : C1631 P)
    (c1610 : C1610 P)
    (c2 : C2 P)
    (c91 : C91 P)
    (c85 : C85 P)
    (c82 : C82 P)
    (c79 : C79 P)
    (c76 : C76 P)
    (c73 : C73 P)
    (c70 : C70 P)
    (c67 : C67 P)
    (c64 : C64 P)
    (c41 : C41 P)
    (c43 : C43 P)
    (c5 : C5 P)
    (c4 : C4 P)
    (c11 : C11 P)
    (c20 : C20 P)
    (c23 : C23 P)
    (c153 : C153 P)
    (c147 : C147 P)
    (c144 : C144 P)
    (c141 : C141 P)
    (c138 : C138 P)
    (c135 : C135 P)
    (c132 : C132 P)
    (c129 : C129 P)
    (c126 : C126 P)
    (c2366 : C2366 P)
    (c2354 : C2354 P)
    (c2376 : C2376 P)
    (c2356 : C2356 P)
    (c2392 : C2392 P)
    (c2384 : C2384 P)
    (c2237 : C2237 P)
    (c2252 : C2252 P)
    (c2216 : C2216 P)
    (c2213 : C2213 P)
    (c2280 : C2280 P)
    (c2264 : C2264 P)
    (c10 : C10 P)
    (c22 : C22 P)
    (c27 : C27 P)
    (c42 : C42 P)
    (c45 : C45 P)
    (c50 : C50 P)
    (c395 : C395 P)
    (c389 : C389 P)
    (c383 : C383 P)
    (c401 : C401 P)
    (c377 : C377 P)
    (c392 : C392 P)
    (c386 : C386 P)
    (c380 : C380 P)
    (c374 : C374 P)
    (c1581 : C1581 P)
    (c1619 : C1619 P)
    (c1583 : C1583 P)
    (c35 : C35 P)
    (c1599 : C1599 P)
    (c1668 : C1668 P)
    (c1642 : C1642 P)
    (c784 : C784 P)
    (c2327 : C2327 P)
    (c2786 : C2786 P)
    (c2792 : C2792 P)
    (c123 : C123 P)
    (c830 : C830 P)
    (c2210 : C2210 P)
    (c1660 : C1660 P)
    (c371 : C371 P)
    (c1578 : C1578 P)
    (c1579 : C1579 P)
    (c61 : C61 P)
    : C3091 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5 arg6 arg7
  have u0 : P 18 := Classical.byContradiction fun opp => c3001 opp
  have u1 : P 15 := Classical.byContradiction fun opp => c2999 opp
  have u2 : P 20 := Classical.byContradiction fun opp => c19 arg7 opp
  have u3 : ¬ P 241 := fun opp => c1631 opp arg1 u2
  have u4 : ¬ P 245 := fun opp => c1610 opp arg1 u2
  have u5 : P 4 := Classical.byContradiction fun opp => c2 arg5 opp
  have u6 : ¬ P 54 := fun opp => c91 opp arg4 arg5 u5 arg7 u2
  have u7 : ¬ P 50 := fun opp => c85 opp arg4 arg5 u5 arg7 u2
  have u8 : ¬ P 48 := fun opp => c82 opp arg4 arg5 u5 arg7 u2
  have u9 : ¬ P 46 := fun opp => c79 opp arg4 arg5 u5 arg7 u2
  have u10 : ¬ P 44 := fun opp => c76 opp arg4 arg5 u5 arg7 u2
  have u11 : ¬ P 42 := fun opp => c73 opp arg4 arg5 u5 arg7 u2
  have u12 : ¬ P 40 := fun opp => c70 opp arg4 arg5 u5 arg7 u2
  have u13 : ¬ P 38 := fun opp => c67 opp arg4 arg5 u5 arg7 u2
  have u14 : ¬ P 36 := fun opp => c64 opp arg4 arg5 u5 arg7 u2
  have u15 : P 21 := Classical.byContradiction fun opp => c41 u2 opp
  have u16 : P 22 := Classical.byContradiction fun opp => c43 u15 opp
  have u17 : P 3 := Classical.byContradiction fun opp => c5 arg6 opp
  have u18 : P 5 := Classical.byContradiction fun opp => c4 arg6 opp
  have u19 : P 6 := Classical.byContradiction fun opp => c11 u18 opp
  have u20 : P 11 := Classical.byContradiction fun opp => c20 arg7 opp
  have u21 : P 12 := Classical.byContradiction fun opp => c23 u20 opp
  have u22 : ¬ P 94 := fun opp => c153 opp arg4 u17 u19 u21 u16
  have u23 : ¬ P 90 := fun opp => c147 opp arg4 u17 u19 u21 u16
  have u24 : ¬ P 88 := fun opp => c144 opp arg4 u17 u19 u21 u16
  have u25 : ¬ P 86 := fun opp => c141 opp arg4 u17 u19 u21 u16
  have u26 : ¬ P 84 := fun opp => c138 opp arg4 u17 u19 u21 u16
  have u27 : ¬ P 82 := fun opp => c135 opp arg4 u17 u19 u21 u16
  have u28 : ¬ P 80 := fun opp => c132 opp arg4 u17 u19 u21 u16
  have u29 : ¬ P 78 := fun opp => c129 opp arg4 u17 u19 u21 u16
  have u30 : ¬ P 76 := fun opp => c126 opp arg4 u17 u19 u21 u16
  have u31 : ¬ P 47 := fun opp => c2366 opp arg7 u5
  have u32 : ¬ P 52 := fun opp => c2354 opp u2 arg5
  have u33 : ¬ P 43 := fun opp => c2376 opp arg7 arg5
  have u34 : ¬ P 51 := fun opp => c2356 opp arg7 arg5
  have u35 : ¬ P 35 := fun opp => c2392 opp u5 arg5
  have u36 : ¬ P 39 := fun opp => c2384 opp u5 arg5
  have u37 : ¬ P 87 := fun opp => c2237 opp u21 u19
  have u38 : ¬ P 83 := fun opp => c2252 opp u21 u17
  have u39 : ¬ P 91 := fun opp => c2216 opp u21 u17
  have u40 : ¬ P 92 := fun opp => c2213 opp u16 u17
  have u41 : ¬ P 75 := fun opp => c2280 opp u19 u17
  have u42 : ¬ P 79 := fun opp => c2264 opp u19 u17
  have u43 : P 7 := Classical.byContradiction fun opp => c10 u18 opp
  have u44 : P 13 := Classical.byContradiction fun opp => c22 u20 opp
  have u45 : P 16 := Classical.byContradiction fun opp => c27 u44 opp
  have u46 : P 23 := Classical.byContradiction fun opp => c42 u15 opp
  have u47 : P 26 := Classical.byContradiction fun opp => c45 u46 opp
  have u48 : P 30 := Classical.byContradiction fun opp => c50 u47 opp
  have u49 : ¬ P 250 := fun opp => c395 opp arg7 u20 u44 u45 u48
  have u50 : ¬ P 246 := fun opp => c389 opp arg7 u20 u44 u45 u48
  have u51 : ¬ P 242 := fun opp => c383 opp arg7 u20 u44 u45 u48
  have u52 : ¬ P 254 := fun opp => c401 opp arg7 u20 u44 u45 u48
  have u53 : ¬ P 238 := fun opp => c377 opp arg7 u20 u44 u45 u48
  have u54 : ¬ P 248 := fun opp => c392 opp arg7 u20 u44 u45 u48
  have u55 : ¬ P 244 := fun opp => c386 opp arg7 u20 u44 u45 u48
  have u56 : ¬ P 240 := fun opp => c380 opp arg7 u20 u44 u45 u48
  have u57 : ¬ P 236 := fun opp => c374 opp arg7 u20 u44 u45 u48
  have u58 : ¬ P 252 := fun opp => c1581 opp u48 u20
  have u59 : ¬ P 243 := fun opp => c1619 opp u45 u20
  have u60 : ¬ P 251 := fun opp => c1583 opp u45 u20
  have u61 : P 17 := Classical.byContradiction fun opp => c35 u45 opp
  have u62 : ¬ P 247 := fun opp => c1599 opp u45 u44
  have u63 : ¬ P 235 := fun opp => c1668 opp u44 u20
  have u64 : ¬ P 239 := fun opp => c1642 opp u44 u20
  have u65 : ¬ P 249 := fun opp => c784 opp arg0
  have u66 : ¬ P 41 := fun opp => c2327 arg0 opp u43
  have u67 : ¬ P 89 := fun opp => c2786 opp arg0 u0 u18
  have u68 : ¬ P 85 := fun opp => c2792 opp arg0 u1 arg6
  have u69 : P 93 := Classical.byContradiction fun opp => c123 u41 u30 arg2 u29 u42 u28 arg3 u27 u38 u26 u68 u25 u37 u24 u67 u23 u39 u40 opp u22
  have u70 : ¬ P 53 := fun opp => c830 u69 opp
  have u71 : ¬ P 49 := fun opp => c2210 u69 opp u61
  have u72 : ¬ P 237 := fun opp => c1660 opp arg1 u69
  have u73 : P 253 := Classical.byContradiction fun opp => c371 u63 u57 u72 u53 u64 u56 u3 u51 u59 u55 u4 u50 u62 u54 u65 u49 u60 u58 opp u52
  have u74 : ¬ P 45 := fun opp => c1578 u73 opp u15
  have u75 : ¬ P 37 := fun opp => c1579 u73 opp u43
  exact c61 u35 u14 u75 u13 u36 u12 u66 u11 u33 u10 u74 u9 u31 u8 u71 u7 u34 u32 u70 u6

theorem deriveD4 (P : Nat → Prop)
    (hB0 : B0 P)
    (hB1 : B1 P)
    (hB10 : B10 P)
    (hB11 : B11 P)
    (hB12 : B12 P)
    (hB13 : B13 P)
    (hB14 : B14 P)
    (hB15 : B15 P)
    (hB16 : B16 P)
    (hB17 : B17 P)
    (hB18 : B18 P)
    (hB19 : B19 P)
    (hB2 : B2 P)
    (hB20 : B20 P)
    (hB21 : B21 P)
    (hB22 : B22 P)
    (hB24 : B24 P)
    (hB25 : B25 P)
    (hB26 : B26 P)
    (hB27 : B27 P)
    (hB28 : B28 P)
    (hB29 : B29 P)
    (hB3 : B3 P)
    (hB33 : B33 P)
    (hB34 : B34 P)
    (hB35 : B35 P)
    (hB36 : B36 P)
    (hB37 : B37 P)
    (hB38 : B38 P)
    (hB39 : B39 P)
    (hB40 : B40 P)
    (hB41 : B41 P)
    (hB42 : B42 P)
    (hB43 : B43 P)
    (hB44 : B44 P)
    (hB47 : B47 P)
    (hB48 : B48 P)
    (hB49 : B49 P)
    (hB5 : B5 P)
    (hB50 : B50 P)
    (hB51 : B51 P)
    (hB52 : B52 P)
    (hB53 : B53 P)
    (hB54 : B54 P)
    (hB55 : B55 P)
    (hB56 : B56 P)
    (hB57 : B57 P)
    (hB58 : B58 P)
    (hB59 : B59 P)
    (hB6 : B6 P)
    (hB60 : B60 P)
    (hB61 : B61 P)
    (hB62 : B62 P)
    (hB63 : B63 P)
    (hB7 : B7 P)
    (hB8 : B8 P)
    (hB9 : B9 P)
    (hD1 : D1 P)
    (hD2 : D2 P)
    (hD3 : D3 P)
    : D4 P := by
  have c3039 := r3039 P hB36.c1629 hB36.c1658 hB8.c371
  have c3040 := r3040 P hD3.c3005 hD2.c3001 hB0.c10 hB0.c15 hB0.c11 hB42.c1909 hB42.c1891 hB60.c2710 hB60.c2716 hB6.c278
  have c3041 := r3041 P hD3.c3005 hB40.c1845 hB59.c2699 hB6.c278
  have c3044 := r3044 P hD2.c3001 hD3.c3005 hD1.c2944 hD3.c3009 hD2.c3003 hD3.c3010 hD3.c3006 hD3.c3007 hB0.c35 hB27.c1244 hB11.c519 hB11.c516 hB11.c513 hB11.c510 hB11.c508 hB11.c507 hB11.c504 hB11.c501 hB11.c498 hB11.c502 hB11.c496 hB11.c525 hB1.c51 hB19.c882 hB14.c653 hB14.c656 hB14.c659 hB14.c662 hB14.c663 hB14.c665 hB14.c668 hB14.c671 hB14.c674 hB14.c675 hB15.c680 hB14.c651 hB14.c657 hB16.c726 hB19.c878 hB20.c919 hB20.c938 hB28.c1261 hB14.c650 hB10.c495 hB16.c732
  have c3045 := r3045 P hB0.c42 hB0.c45 hB1.c50 hB1.c57 hB1.c51 hB1.c46 hB0.c43 hB12.c563 hB13.c587 hB12.c581 hB12.c578 hB12.c575 hB12.c572 hB12.c569 hB12.c566 hB12.c560 hB24.c1083 hB24.c1112 hB24.c1086 hB24.c1097 hB25.c1139 hB25.c1128 hB21.c988 hB21.c989 hB12.c557
  have c3050 := r3050 P hD2.c3000 hD2.c3003 hD1.c2943 hD3.c3009 hD3.c3014 hD1.c2944 hD3.c3010 hB0.c19 hB0.c41 hB0.c42 hB0.c45 hB1.c51 hB19.c882 hB1.c46 hB22.c997 hB21.c976 hB21.c975 hB14.c653 hB14.c656 hB14.c659 hB14.c662 hB14.c663 hB14.c665 hB14.c668 hB14.c671 hB14.c674 hB14.c675 hB15.c680 hB14.c651 hB14.c657 hB1.c50 hB13.c626 hB13.c620 hB14.c643 hB14.c640 hB14.c637 hB14.c634 hB14.c631 hB13.c628 hB13.c625 hB13.c622 hB14.c649 hB0.c43 hB0.c20 hB0.c22 hB16.c732 hB20.c933 hB22.c999 hB22.c1006 hD3.c3038 hB13.c619 hB20.c909 hB21.c987 c3045 hB16.c725 hB19.c866 hB14.c650
  have c3053 := r3053 P hD2.c3001 hD2.c3003 hD1.c2943 hD3.c3009 hD3.c3005 hB0.c8 hB0.c10 hB0.c15 hB0.c17 hB8.c370 hB8.c364 hB7.c358 hB7.c346 hB7.c355 hB0.c7 hB0.c19 hB0.c41 hB0.c42 hB57.c2571 hB37.c1695 hB37.c1683 hB37.c1709 hB28.c1300 hB8.c361 hB37.c1679 hB7.c343 hB38.c1732 hB7.c349 hB38.c1720 hB1.c46 hB29.c1347 hB7.c352 hB28.c1299 hB7.c340 hB38.c1715 hB0.c11 hB56.c2554 hB28.c1303 hB29.c1348 hB0.c45 hB1.c50 hB1.c57 hB29.c1345 hB17.c768 hB0.c20 hB0.c22 hB0.c27 hB8.c395 hB8.c389 hB8.c383 hB8.c401 hB8.c377 hB8.c392 hB8.c386 hB8.c380 hB8.c374 hB35.c1581 hB1.c51 hB0.c35 hB6.c302 hB6.c296 hB6.c308 hB6.c299 hB6.c297 hB6.c293 hB6.c290 hB6.c287 hB6.c284 hB6.c281 hB6.c305 hB41.c1878 hB40.c1837 hB6.c277 hB6.c271 hB5.c268 hB5.c265 hB5.c262 hB5.c259 hB5.c256 hB5.c253 hB5.c250 hB6.c274 hB43.c1945 hB43.c1959 hB42.c1927 hB35.c1619 hB35.c1583 hB35.c1599 hB37.c1668 hB36.c1642 hB42.c1909 hB42.c1891 hB44.c1986 hB43.c1970 c3040 hB6.c278 hB40.c1844 hB40.c1845 hB58.c2639 hB5.c247 c3039
  have c3054 := r3054 P hD2.c3001 hD2.c3003 hD3.c3005 hB0.c11 hB0.c10 hB0.c15 hB0.c17 hB7.c333 hB7.c327 hB7.c321 hB6.c315 hB7.c330 hB7.c324 hB7.c318 hB6.c312 hB7.c339 hB7.c316 hB6.c310 hB39.c1770 hB39.c1783 hB38.c1752 hB38.c1747 hB38.c1741 hB39.c1758 hB6.c309
  have c3055 := r3055 P hD3.c3009 hD1.c2943 hD2.c3001 hD2.c3003 hD3.c3005 hB0.c7 hB0.c19 hB0.c41 hB0.c42 hB57.c2571 hB1.c46 hB29.c1348 hB29.c1347 hB0.c45 hB1.c50 hB1.c57 hB29.c1345 hB17.c768 hB0.c20 hB0.c22 hB0.c27 hB8.c395 hB8.c389 hB8.c383 hB8.c401 hB8.c377 hB8.c392 hB8.c386 hB8.c380 hB8.c374 hB35.c1581 hB1.c51 hB0.c8 hB0.c11 hB0.c10 hB0.c15 hB0.c35 hB6.c302 hB6.c296 hB6.c308 hB6.c299 hB6.c297 hB6.c293 hB6.c290 hB6.c287 hB6.c284 hB6.c281 hB6.c305 hB41.c1878 hB40.c1837 hB0.c17 hB8.c364 hB7.c358 hB7.c352 hB7.c346 hB8.c361 hB7.c355 hB7.c349 hB7.c343 hB8.c370 hB37.c1695 hB6.c277 hB6.c271 hB5.c268 hB5.c265 hB5.c262 hB5.c259 hB5.c256 hB5.c253 hB5.c250 hB6.c274 hB43.c1945 hB43.c1959 hB42.c1927 hB35.c1619 hB35.c1583 hB38.c1732 hB38.c1720 hB37.c1709 hB37.c1683 hB37.c1679 hB35.c1599 hB37.c1668 hB36.c1642 hB42.c1909 hB42.c1891 hB44.c1986 hB43.c1970 hB28.c1299 hB28.c1300 hB28.c1301 hB28.c1302 hB28.c1303 hB56.c2553 hB56.c2554 hB7.c340 hB38.c1715 c3054 c3040 hB6.c278 c3053 hB40.c1844 hB40.c1845 hB58.c2639 hB5.c247 hB36.c1629 hB36.c1659 hB8.c371
  have c3056 := r3056 P hB0.c8 hB0.c10 hB0.c15 hB0.c17 hB0.c7 hB0.c19 hB0.c41 hB0.c42 hB0.c45 hB1.c50 hB1.c57 hB55.c2506 hB29.c1345 hB26.c1183 hB17.c768 hB12.c544 hB11.c538 hB12.c556 hB12.c547 hB12.c541 hB11.c535 hB11.c532 hB11.c529 hB12.c550 hB0.c20 hB0.c22 hB0.c27 hB8.c395 hB8.c389 hB8.c383 hB8.c401 hB8.c377 hB8.c392 hB8.c386 hB8.c380 hB8.c374 hB35.c1581 hB25.c1156 hB26.c1197 hB25.c1158 hB35.c1619 hB35.c1583 hB26.c1178 hB27.c1222 hB26.c1211 hB35.c1599 hB37.c1668 hB36.c1642 hB16.c758 hB27.c1217 hB36.c1629 hB36.c1659 hB11.c526 hB8.c371 hB25.c1145
  have c3057 := r3057 P hD3.c3009 hD1.c2943 hD3.c3005 hB0.c7 hB0.c19 hB0.c41 hB0.c42 hB57.c2571 hB1.c46 hB29.c1347 hB0.c45 hB1.c51 hB0.c8 hB0.c11 hB0.c10 hB0.c15 hB0.c20 hB0.c22 hB0.c27 hB0.c35 hB6.c302 hB6.c296 hB6.c308 hB6.c299 hB6.c297 hB6.c293 hB6.c290 hB6.c287 hB6.c284 hB6.c281 hB6.c305 hB41.c1878 hB40.c1837 hB1.c50 hB0.c17 hB8.c364 hB7.c358 hB7.c352 hB7.c346 hB8.c361 hB7.c355 hB7.c349 hB7.c343 hB8.c370 hB37.c1695 hB38.c1732 hB38.c1720 hB37.c1709 hB37.c1683 hB37.c1679 hB42.c1909 hB42.c1891 hB58.c2639 hB6.c278 hB37.c1700 hB38.c1715 hB63.c2880 hB7.c340
  have c3058 := r3058 P hD3.c3009 hD1.c2943 hD3.c3005 hB0.c8 hB0.c7 hB0.c19 hB0.c41 hB0.c42 hB0.c45 hB1.c51 hB0.c11 hB0.c10 hB0.c15 hB0.c20 hB0.c22 hB0.c27 hB0.c35 hB6.c305 hB40.c1837 hB41.c1878 hB6.c297 hB6.c281 hB6.c284 hB6.c287 hB6.c290 hB6.c293 hB6.c299 hB6.c308 hB6.c296 hB6.c302 c3040 hB57.c2571 hB1.c46 hB29.c1348 hB29.c1347 hB0.c17 hB8.c364 hB7.c358 hB7.c352 hB7.c346 hB8.c361 hB7.c355 hB7.c349 hB7.c343 hB8.c370 hB37.c1695 hB6.c277 hB6.c271 hB5.c268 hB5.c265 hB5.c262 hB5.c259 hB5.c256 hB5.c253 hB5.c250 hB6.c274 hB43.c1945 hB43.c1959 hB42.c1927 hB38.c1732 hB38.c1720 hB37.c1709 hB37.c1683 hB37.c1679 hB42.c1909 hB42.c1891 hB44.c1986 hB43.c1970 hB37.c1700 hB38.c1715 hB7.c340 c3041 hB63.c2868 hB5.c247
  have c3059 := r3059 P hD3.c3005 hB0.c7 hB0.c19 hB0.c41 hB0.c42 hB1.c46 hB29.c1348 hB0.c45 hB1.c51 hB0.c8 hB0.c11 hB0.c10 hB0.c15 hB0.c20 hB0.c22 hB0.c27 hB0.c35 hB6.c302 hB6.c296 hB6.c308 hB6.c299 hB6.c297 hB6.c293 hB6.c290 hB6.c287 hB6.c284 hB6.c281 hB6.c305 hB41.c1878 hB40.c1837 hB6.c277 hB6.c271 hB5.c268 hB5.c265 hB5.c262 hB5.c259 hB5.c256 hB5.c253 hB5.c250 hB6.c274 hB43.c1945 hB43.c1959 hB42.c1927 hB42.c1909 hB42.c1891 hB44.c1986 hB43.c1970 c3040 c3058 hB6.c278 hB40.c1844 hB40.c1845 hB5.c247
  have c3060 := r3060 P hD3.c3009 c3055 hB0.c7 hB0.c19 hB0.c41 hB0.c42 hB0.c45 hB1.c50 hB1.c57 hB27.c1230 hB0.c8 hB0.c10 hB0.c15 hB0.c17 hB0.c20 hB0.c22 hB0.c27 hB56.c2549 c3044
  have c3061 := r3061 P hD2.c3001 hD1.c2944 hD3.c3005 hD3.c3006 hD3.c3007 hB0.c35 hB27.c1244 hB11.c519 hB11.c516 hB11.c513 hB11.c510 hB11.c508 hB11.c507 hB11.c504 hB11.c501 hB11.c498 hB11.c502 hB11.c496 hB11.c525 hB16.c764 hB28.c1280 hB10.c495
  have c3062 := r3062 P hD2.c2999 hB0.c20 hB0.c22 hB0.c27 hB0.c35 hB0.c23 hB0.c28 hB0.c19 hB0.c41 hB0.c42 hB0.c45 hB1.c50 hB1.c57 hB9.c432 hB9.c426 hB9.c423 hB9.c420 hB9.c417 hB9.c414 hB9.c411 hB9.c408 hB8.c405 hB33.c1503 hB34.c1531 hB33.c1505 hB33.c1519 hB34.c1565 hB34.c1542 hB16.c763 hB27.c1255 hB27.c1257 hB8.c402
  have c3063 := r3063 P hD2.c3001 hD3.c3005 hD1.c2944 hD1.c2943 hD3.c3006 hD3.c3007 hB0.c7 hD2.c2970 hB0.c19 hB0.c41 hB0.c42 hB0.c45 hB1.c50 hB1.c57 hB27.c1230 hB0.c8 hB0.c10 hB0.c15 hB0.c17 hB54.c2436 hB54.c2454 c3055 c3050 hB29.c1343 hB0.c20 hB0.c22 hB0.c27 hB0.c35 hB27.c1244 hB11.c519 hB11.c516 hB11.c513 hB11.c510 hB11.c508 hB11.c507 hB11.c504 hB11.c501 hB11.c498 hB11.c502 hB11.c496 hB11.c525 hB0.c43 hB33.c1494 c3062 hB10.c495 hB17.c766 hB28.c1278 hB28.c1279 c3054
  have c3064 := r3064 P hD1.c2943 hB0.c7 hB0.c20 hB0.c22 hB0.c27 hB0.c19 hB0.c41 hB0.c42 hB0.c45 hB1.c50 hB8.c395 hB8.c389 hB8.c383 hB8.c401 hB8.c377 hB8.c392 hB8.c386 hB8.c380 hB8.c374 hB35.c1581 hB1.c57 hB35.c1619 hB35.c1583 hB0.c8 hB0.c10 hB0.c15 hB0.c17 hB35.c1599 hB37.c1668 hB36.c1642 hB17.c768 hD2.c2970 hB27.c1230 hB29.c1345 hB54.c2436 hB54.c2454 c3055 c3050 c3060 c3061 c3063 c3059 c3057 c3056 c3039
  have c3065 := r3065 P hD2.c3001 hD3.c3005 hB0.c7 hB0.c19 hB0.c41 hB0.c42 hB0.c45 hB1.c51 hB0.c8 hB0.c11 hB0.c10 hB0.c15 hB0.c20 hB0.c22 hB0.c27 hB0.c35 hB6.c302 hB6.c296 hB6.c308 hB6.c299 hB6.c297 hB6.c293 hB6.c290 hB6.c287 hB6.c284 hB6.c281 hB6.c305 hB41.c1878 hB40.c1837 hB42.c1909 hB42.c1891 hB59.c2656 hB63.c2864 hB6.c278
  have c3066 := r3066 P hD3.c3009 hD3.c3005 hB0.c7 hB0.c19 hB0.c41 hB0.c42 hB0.c45 hB1.c51 hB0.c8 hB0.c11 hB0.c10 hB0.c15 hB0.c20 hB0.c22 hB0.c27 hB0.c35 hB6.c302 hB6.c296 hB6.c308 hB6.c299 hB6.c297 hB6.c293 hB6.c290 hB6.c287 hB6.c284 hB6.c281 hB6.c305 hB41.c1878 hB40.c1837 hB0.c17 hB8.c364 hB7.c358 hB7.c352 hB7.c346 hB8.c361 hB7.c355 hB7.c349 hB7.c343 hB8.c370 hB37.c1695 hB38.c1732 hB38.c1720 hB37.c1709 hB37.c1683 hB37.c1679 hB42.c1909 hB42.c1891 hB58.c2648 hB6.c278 hB17.c792 hB37.c1675 hB37.c1700 hB38.c1715 hB63.c2863 hB7.c340
  have c3067 := r3067 P hD3.c3009 hD3.c3005 hB0.c7 hB0.c19 hB0.c41 hB0.c42 hB0.c45 hB1.c51 hB0.c8 hB0.c11 hB0.c10 hB0.c15 hB0.c20 hB0.c22 hB0.c27 hB0.c35 hB6.c302 hB6.c296 hB6.c308 hB6.c299 hB6.c297 hB6.c293 hB6.c290 hB6.c287 hB6.c284 hB6.c281 hB6.c305 hB41.c1878 hB40.c1837 hB1.c50 hB0.c17 hB8.c364 hB7.c358 hB7.c352 hB7.c346 hB8.c361 hB7.c355 hB7.c349 hB7.c343 hB8.c370 hB37.c1695 hB38.c1732 hB38.c1720 hB37.c1709 hB37.c1683 hB37.c1679 hB42.c1909 hB42.c1891 hB58.c2639 hB6.c278 hB17.c792 hB37.c1675 hB37.c1700 hB38.c1715 hB63.c2880 hB7.c340
  have c3068 := r3068 P hB0.c7 hB0.c20 hB0.c22 hB0.c27 hB0.c19 hB0.c41 hB0.c42 hB0.c45 hB1.c50 hB8.c395 hB8.c389 hB8.c383 hB8.c401 hB8.c377 hB8.c392 hB8.c386 hB8.c380 hB8.c374 hB35.c1581 hB35.c1619 hB35.c1583 hB35.c1599 hB37.c1668 hB36.c1642 hB36.c1629 hB8.c371 c3039 hB36.c1659
  have c3069 := r3069 P hD3.c3009 hD3.c3005 hD2.c3001 c3065 c3066 c3067 c3068 hB0.c8 hB0.c7 hB0.c19 hB0.c41 hB0.c42 hB0.c45 hB1.c51 hB0.c11 hB0.c10 hB0.c15 hB0.c20 hB0.c22 hB0.c27 hB0.c35 hB6.c305 hB40.c1837 hB41.c1878 hB6.c297 hB6.c281 hB6.c284 hB6.c287 hB6.c290 hB6.c293 hB6.c299 hB6.c308 hB6.c296 hB6.c302 c3040 hB0.c17 hB8.c364 hB7.c358 hB7.c352 hB7.c346 hB8.c361 hB7.c355 hB7.c349 hB7.c343 hB8.c370 hB37.c1695 hB6.c277 hB6.c271 hB5.c268 hB5.c265 hB5.c262 hB5.c259 hB5.c256 hB5.c253 hB5.c250 hB6.c274 hB43.c1945 hB43.c1959 hB42.c1927 hB38.c1732 hB38.c1720 hB37.c1709 hB37.c1683 hB37.c1679 hB42.c1909 hB42.c1891 hB44.c1986 hB43.c1970 hB17.c792 hB37.c1675 hB37.c1700 hB38.c1715 hB41.c1864 hB7.c340 c3041 hB63.c2868 hB5.c247
  have c3070 := r3070 P hD3.c3005 hB0.c7 hB0.c19 hB0.c41 hB0.c42 hB0.c45 hB1.c51 hB0.c8 hB0.c11 hB0.c10 hB0.c15 hB0.c20 hB0.c22 hB0.c27 hB0.c35 hB6.c302 hB6.c296 hB6.c308 hB6.c299 hB6.c297 hB6.c293 hB6.c290 hB6.c287 hB6.c284 hB6.c281 hB6.c305 hB41.c1878 hB40.c1837 hB6.c277 hB6.c271 hB5.c268 hB5.c265 hB5.c262 hB5.c259 hB5.c256 hB5.c253 hB5.c250 hB6.c274 hB43.c1945 hB43.c1959 hB42.c1927 hB42.c1909 hB42.c1891 hB44.c1986 hB43.c1970 c3040 c3065 c3066 c3067 c3068 c3069 hB6.c278 hB40.c1844 hB40.c1845 hB60.c2709 hB5.c247
  have c3073 := r3073 P hD2.c3003 hD1.c2944 hD3.c3009 hD3.c3010 hB20.c933 hB16.c732 hB1.c51 hB19.c882 hB14.c653 hB14.c656 hB14.c659 hB14.c662 hB14.c663 hB14.c665 hB14.c668 hB14.c671 hB14.c674 hB14.c675 hB15.c680 hB14.c651 hB14.c657 hB1.c50 hB19.c889 hB53.c2417 hB14.c650
  have c3074 := r3074 P hD1.c2944 hD2.c3003 hD3.c3009 hD3.c3010 hD2.c3000 hB26.c1202 hB16.c760 hB0.c41 hB0.c42 hB0.c45 hB20.c933 hB16.c732 hB1.c50 hB1.c57 hB0.c43 hB1.c46 hB1.c51 hB12.c563 hB13.c587 hB12.c584 hB12.c581 hB12.c578 hB12.c575 hB12.c572 hB12.c569 hB12.c566 hB12.c560 hB24.c1112 hB24.c1086 hB19.c882 hB12.c544 hB11.c538 hB12.c556 hB12.c547 hB12.c541 hB11.c535 hB11.c532 hB11.c529 hB12.c550 hB25.c1156 hB24.c1097 hB26.c1197 hB25.c1158 hB14.c653 hB14.c656 hB14.c659 hB14.c662 hB14.c663 hB14.c665 hB14.c668 hB14.c671 hB14.c674 hB14.c675 hB15.c680 hB14.c651 hB14.c657 hB25.c1139 hB25.c1128 hB26.c1178 hB27.c1222 hB26.c1211 hB16.c733 hB21.c962 hB21.c963 hB11.c526 hB16.c747 hB24.c1089 hB53.c2418 hB14.c650 hB16.c725 hB19.c891 hB12.c557
  have c3076 := r3076 P hD2.c3003 hD3.c3009 hD1.c2944 hD3.c3010 hD2.c3000 hB0.c41 hB0.c42 hB0.c45 hB20.c933 hB16.c732 hB1.c51 hB19.c882 hB14.c653 hB14.c656 hB14.c659 hB14.c662 hB14.c663 hB14.c665 hB14.c668 hB14.c671 hB14.c674 hB14.c675 hB15.c680 hB14.c651 hB14.c657 hB1.c50 hB20.c909 hB21.c987 hB14.c650 hB16.c725 hB19.c891 c3045
  have c3079 := r3079 P hD3.c3037 hB18.c828 hB18.c829 hB2.c92
  have c3080 := r3080 P hD3.c3037 hB0.c8 hB52.c2348 hB51.c2332 hB0.c7 hB0.c20 hB51.c2322 hB50.c2293 hB0.c19 hB0.c41 hB50.c2291 hB0.c23 hB50.c2252 hB49.c2216 hB0.c43 hB49.c2213 hB0.c11 hB50.c2280 hB50.c2264 hB49.c2237 hB51.c2309 hB51.c2313 hB49.c2223 hB49.c2229 hB49.c2242 hB49.c2246 hB51.c2320 hB51.c2330 hB52.c2346 hB49.c2234 hB51.c2299 hB51.c2304 hB51.c2317 hB51.c2329 hB50.c2257 hB50.c2262 hB50.c2270 hB50.c2277 hB50.c2278 c3079 hB2.c123 hB18.c825 hB18.c826 hB2.c92
  have c3084 := r3084 P hB0.c19 hB0.c41 hB0.c42 hB0.c20 hB0.c22 hB18.c823 hB48.c2177 hB48.c2187 hB47.c2151 hB3.c154
  have c3088 := r3088 P hB0.c5 hB49.c2250 c3080
  have c3091 := r3091 P hD2.c3001 hD2.c2999 hB0.c19 hB36.c1631 hB35.c1610 hB0.c2 hB2.c91 hB1.c85 hB1.c82 hB1.c79 hB1.c76 hB1.c73 hB1.c70 hB1.c67 hB1.c64 hB0.c41 hB0.c43 hB0.c5 hB0.c4 hB0.c11 hB0.c20 hB0.c23 hB3.c153 hB3.c147 hB3.c144 hB3.c141 hB3.c138 hB2.c135 hB2.c132 hB2.c129 hB2.c126 hB52.c2366 hB52.c2354 hB52.c2376 hB52.c2356 hB53.c2392 hB52.c2384 hB49.c2237 hB50.c2252 hB49.c2216 hB49.c2213 hB50.c2280 hB50.c2264 hB0.c10 hB0.c22 hB0.c27 hB0.c42 hB0.c45 hB1.c50 hB8.c395 hB8.c389 hB8.c383 hB8.c401 hB8.c377 hB8.c392 hB8.c386 hB8.c380 hB8.c374 hB35.c1581 hB35.c1619 hB35.c1583 hB0.c35 hB35.c1599 hB37.c1668 hB36.c1642 hB17.c784 hB51.c2327 hB61.c2786 hB62.c2792 hB2.c123 hB18.c830 hB49.c2210 hB36.c1660 hB8.c371 hB35.c1578 hB35.c1579 hB1.c61
  exact ⟨c3039, c3040, c3041, c3044, c3045, c3050, c3053, c3054, c3055, c3056, c3057, c3058, c3059, c3060, c3061, c3062, c3063, c3064, c3065, c3066, c3067, c3068, c3069, c3070, c3073, c3074, c3076, c3079, c3080, c3084, c3088, c3091⟩
end E827Upper.Ordinary.RUP
