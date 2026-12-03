module

public import Proof.E827UpperOrderGlobalRUPTypes

@[expose] public section

/-! Unit propagation, reconstructed from the LRAT hints. -/
namespace E827Upper.Ordinary.RUP
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option linter.unusedVariables false

private theorem r3251 (P : Nat → Prop)
    (c3005 : C3005 P)
    (c2999 : C2999 P)
    (c2943 : C2943 P)
    (c470 : C470 P)
    : C3251 P := by
  intro arg0 arg1 arg2
  have u0 : P 19 := Classical.byContradiction fun opp => c3005 opp
  have u1 : P 15 := Classical.byContradiction fun opp => c2999 opp
  have u2 : P 33 := Classical.byContradiction fun opp => c2943 opp
  exact c470 arg0 arg1 arg2 u1 u0 u2

private theorem r3252 (P : Nat → Prop)
    (c2999 : C2999 P)
    (c3005 : C3005 P)
    (c2943 : C2943 P)
    (c471 : C471 P)
    : C3252 P := by
  intro arg0 arg1 arg2
  have u0 : P 15 := Classical.byContradiction fun opp => c2999 opp
  have u1 : P 19 := Classical.byContradiction fun opp => c3005 opp
  have u2 : P 33 := Classical.byContradiction fun opp => c2943 opp
  exact c471 arg0 arg1 arg2 u0 u1 u2

private theorem r3253 (P : Nat → Prop)
    (c3005 : C3005 P)
    (c2999 : C2999 P)
    (c2943 : C2943 P)
    (c473 : C473 P)
    : C3253 P := by
  intro arg0 arg1 arg2
  have u0 : P 19 := Classical.byContradiction fun opp => c3005 opp
  have u1 : P 15 := Classical.byContradiction fun opp => c2999 opp
  have u2 : P 33 := Classical.byContradiction fun opp => c2943 opp
  exact c473 arg0 arg1 arg2 u1 u0 u2

private theorem r3254 (P : Nat → Prop)
    (c3005 : C3005 P)
    (c2999 : C2999 P)
    (c2943 : C2943 P)
    (c476 : C476 P)
    : C3254 P := by
  intro arg0 arg1 arg2
  have u0 : P 19 := Classical.byContradiction fun opp => c3005 opp
  have u1 : P 15 := Classical.byContradiction fun opp => c2999 opp
  have u2 : P 33 := Classical.byContradiction fun opp => c2943 opp
  exact c476 arg0 arg1 arg2 u1 u0 u2

private theorem r3256 (P : Nat → Prop)
    (c3005 : C3005 P)
    (c2999 : C2999 P)
    (c2943 : C2943 P)
    (c479 : C479 P)
    : C3256 P := by
  intro arg0 arg1 arg2
  have u0 : P 19 := Classical.byContradiction fun opp => c3005 opp
  have u1 : P 15 := Classical.byContradiction fun opp => c2999 opp
  have u2 : P 33 := Classical.byContradiction fun opp => c2943 opp
  exact c479 arg0 arg1 arg2 u1 u0 u2

private theorem r3257 (P : Nat → Prop)
    (c3005 : C3005 P)
    (c2999 : C2999 P)
    (c2943 : C2943 P)
    (c482 : C482 P)
    : C3257 P := by
  intro arg0 arg1 arg2
  have u0 : P 19 := Classical.byContradiction fun opp => c3005 opp
  have u1 : P 15 := Classical.byContradiction fun opp => c2999 opp
  have u2 : P 33 := Classical.byContradiction fun opp => c2943 opp
  exact c482 arg0 arg1 arg2 u1 u0 u2

private theorem r3258 (P : Nat → Prop)
    (c3005 : C3005 P)
    (c2999 : C2999 P)
    (c2943 : C2943 P)
    (c485 : C485 P)
    : C3258 P := by
  intro arg0 arg1 arg2
  have u0 : P 19 := Classical.byContradiction fun opp => c3005 opp
  have u1 : P 15 := Classical.byContradiction fun opp => c2999 opp
  have u2 : P 33 := Classical.byContradiction fun opp => c2943 opp
  exact c485 arg0 arg1 arg2 u1 u0 u2

private theorem r3259 (P : Nat → Prop)
    (c3005 : C3005 P)
    (c2999 : C2999 P)
    (c2943 : C2943 P)
    (c488 : C488 P)
    : C3259 P := by
  intro arg0 arg1 arg2
  have u0 : P 19 := Classical.byContradiction fun opp => c3005 opp
  have u1 : P 15 := Classical.byContradiction fun opp => c2999 opp
  have u2 : P 33 := Classical.byContradiction fun opp => c2943 opp
  exact c488 arg0 arg1 arg2 u1 u0 u2

private theorem r3261 (P : Nat → Prop)
    (c3005 : C3005 P)
    (c2999 : C2999 P)
    (c2943 : C2943 P)
    (c494 : C494 P)
    : C3261 P := by
  intro arg0 arg1 arg2
  have u0 : P 19 := Classical.byContradiction fun opp => c3005 opp
  have u1 : P 15 := Classical.byContradiction fun opp => c2999 opp
  have u2 : P 33 := Classical.byContradiction fun opp => c2943 opp
  exact c494 arg0 arg1 arg2 u1 u0 u2

private theorem r3262 (P : Nat → Prop)
    (c3007 : C3007 P)
    (c3006 : C3006 P)
    (c495 : C495 P)
    : C3262 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5 arg6 arg7 arg8 arg9 arg10 arg11 arg12 arg13 arg14 arg15 arg16 arg17
  have u0 : ¬ P 327 := fun opp => c3007 opp
  have u1 : ¬ P 331 := fun opp => c3006 opp
  exact c495 arg4 arg17 arg13 arg11 arg6 arg15 arg3 arg2 arg5 arg16 arg1 arg10 u0 arg8 arg0 arg14 u1 arg9 arg12 arg7

private theorem r3276 (P : Nat → Prop)
    (c3004 : C3004 P)
    (c588 : C588 P)
    : C3276 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5 arg6 arg7 arg8 arg9 arg10 arg11 arg12 arg13 arg14 arg15 arg16 arg17 arg18
  have u0 : ¬ P 387 := fun opp => c3004 opp
  exact c588 arg6 arg7 arg12 arg2 arg8 arg5 arg11 arg10 arg9 arg13 arg0 arg3 u0 arg18 arg1 arg15 arg16 arg17 arg14 arg4

private theorem r3277 (P : Nat → Prop)
    (c3000 : C3000 P)
    (c3003 : C3003 P)
    (c3008 : C3008 P)
    (c589 : C589 P)
    : C3277 P := by
  intro arg0 arg1 arg2
  have u0 : P 25 := Classical.byContradiction fun opp => c3000 opp
  have u1 : P 28 := Classical.byContradiction fun opp => c3003 opp
  have u2 : P 32 := Classical.byContradiction fun opp => c3008 opp
  exact c589 arg0 arg1 arg2 u0 u1 u2

private theorem r3278 (P : Nat → Prop)
    (c3000 : C3000 P)
    (c3003 : C3003 P)
    (c3008 : C3008 P)
    (c591 : C591 P)
    : C3278 P := by
  intro arg0 arg1 arg2
  have u0 : P 25 := Classical.byContradiction fun opp => c3000 opp
  have u1 : P 28 := Classical.byContradiction fun opp => c3003 opp
  have u2 : P 32 := Classical.byContradiction fun opp => c3008 opp
  exact c591 arg0 arg1 arg2 u0 u1 u2

private theorem r3279 (P : Nat → Prop)
    (c3000 : C3000 P)
    (c3003 : C3003 P)
    (c3008 : C3008 P)
    (c594 : C594 P)
    : C3279 P := by
  intro arg0 arg1 arg2
  have u0 : P 25 := Classical.byContradiction fun opp => c3000 opp
  have u1 : P 28 := Classical.byContradiction fun opp => c3003 opp
  have u2 : P 32 := Classical.byContradiction fun opp => c3008 opp
  exact c594 arg0 arg1 arg2 u0 u1 u2

private theorem r3280 (P : Nat → Prop)
    (c3000 : C3000 P)
    (c3003 : C3003 P)
    (c3008 : C3008 P)
    (c595 : C595 P)
    : C3280 P := by
  intro arg0 arg1 arg2
  have u0 : P 25 := Classical.byContradiction fun opp => c3000 opp
  have u1 : P 28 := Classical.byContradiction fun opp => c3003 opp
  have u2 : P 32 := Classical.byContradiction fun opp => c3008 opp
  exact c595 arg0 arg1 arg2 u0 u1 u2

private theorem r3281 (P : Nat → Prop)
    (c3000 : C3000 P)
    (c3003 : C3003 P)
    (c3008 : C3008 P)
    (c597 : C597 P)
    : C3281 P := by
  intro arg0 arg1 arg2
  have u0 : P 25 := Classical.byContradiction fun opp => c3000 opp
  have u1 : P 28 := Classical.byContradiction fun opp => c3003 opp
  have u2 : P 32 := Classical.byContradiction fun opp => c3008 opp
  exact c597 arg0 arg1 arg2 u0 u1 u2

private theorem r3282 (P : Nat → Prop)
    (c3000 : C3000 P)
    (c3003 : C3003 P)
    (c3008 : C3008 P)
    (c600 : C600 P)
    : C3282 P := by
  intro arg0 arg1 arg2
  have u0 : P 25 := Classical.byContradiction fun opp => c3000 opp
  have u1 : P 28 := Classical.byContradiction fun opp => c3003 opp
  have u2 : P 32 := Classical.byContradiction fun opp => c3008 opp
  exact c600 arg0 arg1 arg2 u0 u1 u2

private theorem r3284 (P : Nat → Prop)
    (c3000 : C3000 P)
    (c3003 : C3003 P)
    (c3008 : C3008 P)
    (c603 : C603 P)
    : C3284 P := by
  intro arg0 arg1 arg2
  have u0 : P 25 := Classical.byContradiction fun opp => c3000 opp
  have u1 : P 28 := Classical.byContradiction fun opp => c3003 opp
  have u2 : P 32 := Classical.byContradiction fun opp => c3008 opp
  exact c603 arg0 arg1 arg2 u0 u1 u2

private theorem r3285 (P : Nat → Prop)
    (c3000 : C3000 P)
    (c3003 : C3003 P)
    (c3008 : C3008 P)
    (c606 : C606 P)
    : C3285 P := by
  intro arg0 arg1 arg2
  have u0 : P 25 := Classical.byContradiction fun opp => c3000 opp
  have u1 : P 28 := Classical.byContradiction fun opp => c3003 opp
  have u2 : P 32 := Classical.byContradiction fun opp => c3008 opp
  exact c606 arg0 arg1 arg2 u0 u1 u2

private theorem r3286 (P : Nat → Prop)
    (c3000 : C3000 P)
    (c3003 : C3003 P)
    (c3008 : C3008 P)
    (c609 : C609 P)
    : C3286 P := by
  intro arg0 arg1 arg2
  have u0 : P 25 := Classical.byContradiction fun opp => c3000 opp
  have u1 : P 28 := Classical.byContradiction fun opp => c3003 opp
  have u2 : P 32 := Classical.byContradiction fun opp => c3008 opp
  exact c609 arg0 arg1 arg2 u0 u1 u2

private theorem r3287 (P : Nat → Prop)
    (c3000 : C3000 P)
    (c3003 : C3003 P)
    (c3008 : C3008 P)
    (c612 : C612 P)
    : C3287 P := by
  intro arg0 arg1 arg2
  have u0 : P 25 := Classical.byContradiction fun opp => c3000 opp
  have u1 : P 28 := Classical.byContradiction fun opp => c3003 opp
  have u2 : P 32 := Classical.byContradiction fun opp => c3008 opp
  exact c612 arg0 arg1 arg2 u0 u1 u2

private theorem r3290 (P : Nat → Prop)
    (c3000 : C3000 P)
    (c3003 : C3003 P)
    (c3008 : C3008 P)
    (c618 : C618 P)
    : C3290 P := by
  intro arg0 arg1 arg2
  have u0 : P 25 := Classical.byContradiction fun opp => c3000 opp
  have u1 : P 28 := Classical.byContradiction fun opp => c3003 opp
  have u2 : P 32 := Classical.byContradiction fun opp => c3008 opp
  exact c618 arg0 arg1 arg2 u0 u1 u2

private theorem r3291 (P : Nat → Prop)
    (c3014 : C3014 P)
    (c619 : C619 P)
    : C3291 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5 arg6 arg7 arg8 arg9 arg10 arg11 arg12 arg13 arg14 arg15 arg16 arg17 arg18
  have u0 : ¬ P 407 := fun opp => c3014 opp
  exact c619 arg6 arg7 arg13 arg2 arg4 arg5 arg0 arg3 arg8 arg9 arg1 arg17 u0 arg12 arg10 arg14 arg15 arg16 arg11 arg18

private theorem r3292 (P : Nat → Prop)
    (c3000 : C3000 P)
    (c3009 : C3009 P)
    (c2943 : C2943 P)
    (c620 : C620 P)
    : C3292 P := by
  intro arg0 arg1 arg2
  have u0 : P 25 := Classical.byContradiction fun opp => c3000 opp
  have u1 : P 29 := Classical.byContradiction fun opp => c3009 opp
  have u2 : P 33 := Classical.byContradiction fun opp => c2943 opp
  exact c620 arg0 arg1 arg2 u0 u1 u2

private theorem r3293 (P : Nat → Prop)
    (c3000 : C3000 P)
    (c3009 : C3009 P)
    (c2943 : C2943 P)
    (c622 : C622 P)
    : C3293 P := by
  intro arg0 arg1 arg2
  have u0 : P 25 := Classical.byContradiction fun opp => c3000 opp
  have u1 : P 29 := Classical.byContradiction fun opp => c3009 opp
  have u2 : P 33 := Classical.byContradiction fun opp => c2943 opp
  exact c622 arg0 arg1 arg2 u0 u1 u2

private theorem r3294 (P : Nat → Prop)
    (c3000 : C3000 P)
    (c3009 : C3009 P)
    (c2943 : C2943 P)
    (c625 : C625 P)
    : C3294 P := by
  intro arg0 arg1 arg2
  have u0 : P 25 := Classical.byContradiction fun opp => c3000 opp
  have u1 : P 29 := Classical.byContradiction fun opp => c3009 opp
  have u2 : P 33 := Classical.byContradiction fun opp => c2943 opp
  exact c625 arg0 arg1 arg2 u0 u1 u2

private theorem r3295 (P : Nat → Prop)
    (c3000 : C3000 P)
    (c3009 : C3009 P)
    (c2943 : C2943 P)
    (c626 : C626 P)
    : C3295 P := by
  intro arg0 arg1 arg2
  have u0 : P 25 := Classical.byContradiction fun opp => c3000 opp
  have u1 : P 29 := Classical.byContradiction fun opp => c3009 opp
  have u2 : P 33 := Classical.byContradiction fun opp => c2943 opp
  exact c626 arg0 arg1 arg2 u0 u1 u2

private theorem r3296 (P : Nat → Prop)
    (c3000 : C3000 P)
    (c3009 : C3009 P)
    (c2943 : C2943 P)
    (c628 : C628 P)
    : C3296 P := by
  intro arg0 arg1 arg2
  have u0 : P 25 := Classical.byContradiction fun opp => c3000 opp
  have u1 : P 29 := Classical.byContradiction fun opp => c3009 opp
  have u2 : P 33 := Classical.byContradiction fun opp => c2943 opp
  exact c628 arg0 arg1 arg2 u0 u1 u2

private theorem r3297 (P : Nat → Prop)
    (c3000 : C3000 P)
    (c3009 : C3009 P)
    (c2943 : C2943 P)
    (c631 : C631 P)
    : C3297 P := by
  intro arg0 arg1 arg2
  have u0 : P 25 := Classical.byContradiction fun opp => c3000 opp
  have u1 : P 29 := Classical.byContradiction fun opp => c3009 opp
  have u2 : P 33 := Classical.byContradiction fun opp => c2943 opp
  exact c631 arg0 arg1 arg2 u0 u1 u2

private theorem r3299 (P : Nat → Prop)
    (c3000 : C3000 P)
    (c3009 : C3009 P)
    (c2943 : C2943 P)
    (c634 : C634 P)
    : C3299 P := by
  intro arg0 arg1 arg2
  have u0 : P 25 := Classical.byContradiction fun opp => c3000 opp
  have u1 : P 29 := Classical.byContradiction fun opp => c3009 opp
  have u2 : P 33 := Classical.byContradiction fun opp => c2943 opp
  exact c634 arg0 arg1 arg2 u0 u1 u2

private theorem r3300 (P : Nat → Prop)
    (c3000 : C3000 P)
    (c3009 : C3009 P)
    (c2943 : C2943 P)
    (c637 : C637 P)
    : C3300 P := by
  intro arg0 arg1 arg2
  have u0 : P 25 := Classical.byContradiction fun opp => c3000 opp
  have u1 : P 29 := Classical.byContradiction fun opp => c3009 opp
  have u2 : P 33 := Classical.byContradiction fun opp => c2943 opp
  exact c637 arg0 arg1 arg2 u0 u1 u2

private theorem r3301 (P : Nat → Prop)
    (c3000 : C3000 P)
    (c3009 : C3009 P)
    (c2943 : C2943 P)
    (c640 : C640 P)
    : C3301 P := by
  intro arg0 arg1 arg2
  have u0 : P 25 := Classical.byContradiction fun opp => c3000 opp
  have u1 : P 29 := Classical.byContradiction fun opp => c3009 opp
  have u2 : P 33 := Classical.byContradiction fun opp => c2943 opp
  exact c640 arg0 arg1 arg2 u0 u1 u2

theorem deriveD8 (P : Nat → Prop)
    (hB10 : B10 P)
    (hB13 : B13 P)
    (hB14 : B14 P)
    (hD1 : D1 P)
    (hD2 : D2 P)
    (hD3 : D3 P)
    : D8 P := by
  have c3251 := r3251 P hD3.c3005 hD2.c2999 hD1.c2943 hB10.c470
  have c3252 := r3252 P hD2.c2999 hD3.c3005 hD1.c2943 hB10.c471
  have c3253 := r3253 P hD3.c3005 hD2.c2999 hD1.c2943 hB10.c473
  have c3254 := r3254 P hD3.c3005 hD2.c2999 hD1.c2943 hB10.c476
  have c3256 := r3256 P hD3.c3005 hD2.c2999 hD1.c2943 hB10.c479
  have c3257 := r3257 P hD3.c3005 hD2.c2999 hD1.c2943 hB10.c482
  have c3258 := r3258 P hD3.c3005 hD2.c2999 hD1.c2943 hB10.c485
  have c3259 := r3259 P hD3.c3005 hD2.c2999 hD1.c2943 hB10.c488
  have c3261 := r3261 P hD3.c3005 hD2.c2999 hD1.c2943 hB10.c494
  have c3262 := r3262 P hD3.c3007 hD3.c3006 hB10.c495
  have c3276 := r3276 P hD2.c3004 hB13.c588
  have c3277 := r3277 P hD2.c3000 hD2.c3003 hD3.c3008 hB13.c589
  have c3278 := r3278 P hD2.c3000 hD2.c3003 hD3.c3008 hB13.c591
  have c3279 := r3279 P hD2.c3000 hD2.c3003 hD3.c3008 hB13.c594
  have c3280 := r3280 P hD2.c3000 hD2.c3003 hD3.c3008 hB13.c595
  have c3281 := r3281 P hD2.c3000 hD2.c3003 hD3.c3008 hB13.c597
  have c3282 := r3282 P hD2.c3000 hD2.c3003 hD3.c3008 hB13.c600
  have c3284 := r3284 P hD2.c3000 hD2.c3003 hD3.c3008 hB13.c603
  have c3285 := r3285 P hD2.c3000 hD2.c3003 hD3.c3008 hB13.c606
  have c3286 := r3286 P hD2.c3000 hD2.c3003 hD3.c3008 hB13.c609
  have c3287 := r3287 P hD2.c3000 hD2.c3003 hD3.c3008 hB13.c612
  have c3290 := r3290 P hD2.c3000 hD2.c3003 hD3.c3008 hB13.c618
  have c3291 := r3291 P hD3.c3014 hB13.c619
  have c3292 := r3292 P hD2.c3000 hD3.c3009 hD1.c2943 hB13.c620
  have c3293 := r3293 P hD2.c3000 hD3.c3009 hD1.c2943 hB13.c622
  have c3294 := r3294 P hD2.c3000 hD3.c3009 hD1.c2943 hB13.c625
  have c3295 := r3295 P hD2.c3000 hD3.c3009 hD1.c2943 hB13.c626
  have c3296 := r3296 P hD2.c3000 hD3.c3009 hD1.c2943 hB13.c628
  have c3297 := r3297 P hD2.c3000 hD3.c3009 hD1.c2943 hB14.c631
  have c3299 := r3299 P hD2.c3000 hD3.c3009 hD1.c2943 hB14.c634
  have c3300 := r3300 P hD2.c3000 hD3.c3009 hD1.c2943 hB14.c637
  have c3301 := r3301 P hD2.c3000 hD3.c3009 hD1.c2943 hB14.c640
  exact ⟨c3251, c3252, c3253, c3254, c3256, c3257, c3258, c3259, c3261, c3262, c3276, c3277, c3278, c3279, c3280, c3281, c3282, c3284, c3285, c3286, c3287, c3290, c3291, c3292, c3293, c3294, c3295, c3296, c3297, c3299, c3300, c3301⟩
end E827Upper.Ordinary.RUP
