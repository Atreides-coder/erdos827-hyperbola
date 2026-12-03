module

public import Proof.E827UpperOrderGlobalRUPTypes

@[expose] public section

/-! Unit propagation, reconstructed from the LRAT hints. -/
namespace E827Upper.Ordinary.RUP
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option linter.unusedVariables false

private theorem r3302 (P : Nat → Prop)
    (c3000 : C3000 P)
    (c3009 : C3009 P)
    (c2943 : C2943 P)
    (c643 : C643 P)
    : C3302 P := by
  intro arg0 arg1 arg2
  have u0 : P 25 := Classical.byContradiction fun opp => c3000 opp
  have u1 : P 29 := Classical.byContradiction fun opp => c3009 opp
  have u2 : P 33 := Classical.byContradiction fun opp => c2943 opp
  exact c643 arg0 arg1 arg2 u0 u1 u2

private theorem r3305 (P : Nat → Prop)
    (c3000 : C3000 P)
    (c3009 : C3009 P)
    (c2943 : C2943 P)
    (c649 : C649 P)
    : C3305 P := by
  intro arg0 arg1 arg2
  have u0 : P 25 := Classical.byContradiction fun opp => c3000 opp
  have u1 : P 29 := Classical.byContradiction fun opp => c3009 opp
  have u2 : P 33 := Classical.byContradiction fun opp => c2943 opp
  exact c649 arg0 arg1 arg2 u0 u1 u2

private theorem r3306 (P : Nat → Prop)
    (c3010 : C3010 P)
    (c650 : C650 P)
    : C3306 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5 arg6 arg7 arg8 arg9 arg10 arg11 arg12 arg13 arg14 arg15 arg16 arg17 arg18
  have u0 : ¬ P 427 := fun opp => c3010 opp
  exact c650 arg6 arg7 arg11 arg2 arg4 arg5 arg0 arg15 arg18 arg8 arg9 arg10 u0 arg12 arg1 arg14 arg17 arg16 arg13 arg3

private theorem r3307 (P : Nat → Prop)
    (c3003 : C3003 P)
    (c3009 : C3009 P)
    (c2944 : C2944 P)
    (c651 : C651 P)
    : C3307 P := by
  intro arg0 arg1 arg2
  have u0 : P 28 := Classical.byContradiction fun opp => c3003 opp
  have u1 : P 29 := Classical.byContradiction fun opp => c3009 opp
  have u2 : P 34 := Classical.byContradiction fun opp => c2944 opp
  exact c651 arg0 arg1 arg2 u0 u1 u2

private theorem r3308 (P : Nat → Prop)
    (c3003 : C3003 P)
    (c3009 : C3009 P)
    (c2944 : C2944 P)
    (c653 : C653 P)
    : C3308 P := by
  intro arg0 arg1 arg2
  have u0 : P 28 := Classical.byContradiction fun opp => c3003 opp
  have u1 : P 29 := Classical.byContradiction fun opp => c3009 opp
  have u2 : P 34 := Classical.byContradiction fun opp => c2944 opp
  exact c653 arg0 arg1 arg2 u0 u1 u2

private theorem r3309 (P : Nat → Prop)
    (c3003 : C3003 P)
    (c3009 : C3009 P)
    (c2944 : C2944 P)
    (c656 : C656 P)
    : C3309 P := by
  intro arg0 arg1 arg2
  have u0 : P 28 := Classical.byContradiction fun opp => c3003 opp
  have u1 : P 29 := Classical.byContradiction fun opp => c3009 opp
  have u2 : P 34 := Classical.byContradiction fun opp => c2944 opp
  exact c656 arg0 arg1 arg2 u0 u1 u2

private theorem r3310 (P : Nat → Prop)
    (c3003 : C3003 P)
    (c3009 : C3009 P)
    (c2944 : C2944 P)
    (c657 : C657 P)
    : C3310 P := by
  intro arg0 arg1 arg2
  have u0 : P 28 := Classical.byContradiction fun opp => c3003 opp
  have u1 : P 29 := Classical.byContradiction fun opp => c3009 opp
  have u2 : P 34 := Classical.byContradiction fun opp => c2944 opp
  exact c657 arg1 arg0 arg2 u0 u1 u2

private theorem r3311 (P : Nat → Prop)
    (c3003 : C3003 P)
    (c3009 : C3009 P)
    (c2944 : C2944 P)
    (c659 : C659 P)
    : C3311 P := by
  intro arg0 arg1 arg2
  have u0 : P 28 := Classical.byContradiction fun opp => c3003 opp
  have u1 : P 29 := Classical.byContradiction fun opp => c3009 opp
  have u2 : P 34 := Classical.byContradiction fun opp => c2944 opp
  exact c659 arg0 arg1 arg2 u0 u1 u2

private theorem r3312 (P : Nat → Prop)
    (c3003 : C3003 P)
    (c3009 : C3009 P)
    (c2944 : C2944 P)
    (c662 : C662 P)
    : C3312 P := by
  intro arg0 arg1 arg2
  have u0 : P 28 := Classical.byContradiction fun opp => c3003 opp
  have u1 : P 29 := Classical.byContradiction fun opp => c3009 opp
  have u2 : P 34 := Classical.byContradiction fun opp => c2944 opp
  exact c662 arg0 arg1 arg2 u0 u1 u2

private theorem r3313 (P : Nat → Prop)
    (c3003 : C3003 P)
    (c3009 : C3009 P)
    (c2944 : C2944 P)
    (c663 : C663 P)
    : C3313 P := by
  intro arg0 arg1 arg2
  have u0 : P 28 := Classical.byContradiction fun opp => c3003 opp
  have u1 : P 29 := Classical.byContradiction fun opp => c3009 opp
  have u2 : P 34 := Classical.byContradiction fun opp => c2944 opp
  exact c663 arg0 arg1 arg2 u0 u1 u2

private theorem r3314 (P : Nat → Prop)
    (c3003 : C3003 P)
    (c3009 : C3009 P)
    (c2944 : C2944 P)
    (c665 : C665 P)
    : C3314 P := by
  intro arg0 arg1 arg2
  have u0 : P 28 := Classical.byContradiction fun opp => c3003 opp
  have u1 : P 29 := Classical.byContradiction fun opp => c3009 opp
  have u2 : P 34 := Classical.byContradiction fun opp => c2944 opp
  exact c665 arg0 arg1 arg2 u0 u1 u2

private theorem r3315 (P : Nat → Prop)
    (c3003 : C3003 P)
    (c3009 : C3009 P)
    (c2944 : C2944 P)
    (c668 : C668 P)
    : C3315 P := by
  intro arg0 arg1 arg2
  have u0 : P 28 := Classical.byContradiction fun opp => c3003 opp
  have u1 : P 29 := Classical.byContradiction fun opp => c3009 opp
  have u2 : P 34 := Classical.byContradiction fun opp => c2944 opp
  exact c668 arg0 arg1 arg2 u0 u1 u2

private theorem r3316 (P : Nat → Prop)
    (c3003 : C3003 P)
    (c3009 : C3009 P)
    (c2944 : C2944 P)
    (c671 : C671 P)
    : C3316 P := by
  intro arg0 arg1 arg2
  have u0 : P 28 := Classical.byContradiction fun opp => c3003 opp
  have u1 : P 29 := Classical.byContradiction fun opp => c3009 opp
  have u2 : P 34 := Classical.byContradiction fun opp => c2944 opp
  exact c671 arg0 arg1 arg2 u0 u1 u2

private theorem r3317 (P : Nat → Prop)
    (c3003 : C3003 P)
    (c3009 : C3009 P)
    (c2944 : C2944 P)
    (c674 : C674 P)
    : C3317 P := by
  intro arg0 arg1 arg2
  have u0 : P 28 := Classical.byContradiction fun opp => c3003 opp
  have u1 : P 29 := Classical.byContradiction fun opp => c3009 opp
  have u2 : P 34 := Classical.byContradiction fun opp => c2944 opp
  exact c674 arg0 arg1 arg2 u0 u1 u2

private theorem r3318 (P : Nat → Prop)
    (c3003 : C3003 P)
    (c3009 : C3009 P)
    (c2944 : C2944 P)
    (c675 : C675 P)
    : C3318 P := by
  intro arg0 arg1 arg2
  have u0 : P 28 := Classical.byContradiction fun opp => c3003 opp
  have u1 : P 29 := Classical.byContradiction fun opp => c3009 opp
  have u2 : P 34 := Classical.byContradiction fun opp => c2944 opp
  exact c675 arg0 arg1 arg2 u0 u1 u2

private theorem r3320 (P : Nat → Prop)
    (c3003 : C3003 P)
    (c3009 : C3009 P)
    (c2944 : C2944 P)
    (c680 : C680 P)
    : C3320 P := by
  intro arg0 arg1 arg2
  have u0 : P 28 := Classical.byContradiction fun opp => c3003 opp
  have u1 : P 29 := Classical.byContradiction fun opp => c3009 opp
  have u2 : P 34 := Classical.byContradiction fun opp => c2944 opp
  exact c680 arg0 arg1 arg2 u0 u1 u2

private theorem r3337 (P : Nat → Prop)
    (c3008 : C3008 P)
    (c3005 : C3005 P)
    (c2999 : C2999 P)
    (c3000 : C3000 P)
    (c3001 : C3001 P)
    (c3003 : C3003 P)
    (c3009 : C3009 P)
    (c2965 : C2965 P)
    : C3337 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5 arg6 arg7 arg8 arg9 arg10 arg11 arg12 arg13 arg14 arg15 arg16 arg17 arg18 arg19 arg20 arg21 arg22 arg23 arg24
  have u0 : P 32 := Classical.byContradiction fun opp => c3008 opp
  have u1 : P 19 := Classical.byContradiction fun opp => c3005 opp
  have u2 : P 15 := Classical.byContradiction fun opp => c2999 opp
  have u3 : P 25 := Classical.byContradiction fun opp => c3000 opp
  have u4 : P 18 := Classical.byContradiction fun opp => c3001 opp
  have u5 : P 28 := Classical.byContradiction fun opp => c3003 opp
  have u6 : P 29 := Classical.byContradiction fun opp => c3009 opp
  exact c2965 arg18 arg1 arg2 arg3 arg4 arg5 arg6 arg7 u0 arg8 arg9 arg10 arg11 arg12 arg13 arg14 arg15 arg16 u4 u1 u2 arg19 arg21 arg20 arg0 u3 arg17 arg22 u5 u6 arg23 arg24

private theorem r3338 (P : Nat → Prop)
    (c2999 : C2999 P)
    (c3001 : C3001 P)
    (c3005 : C3005 P)
    (c3000 : C3000 P)
    (c3003 : C3003 P)
    (c3009 : C3009 P)
    (c3008 : C3008 P)
    (c2943 : C2943 P)
    (c2944 : C2944 P)
    (c718 : C718 P)
    : C3338 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5 arg6 arg7 arg8 arg9 arg10 arg11 arg12 arg13 arg14 arg15 arg16 arg17 arg18 arg19 arg20 arg21 arg22 arg23 arg24 arg25
  have u0 : P 15 := Classical.byContradiction fun opp => c2999 opp
  have u1 : P 18 := Classical.byContradiction fun opp => c3001 opp
  have u2 : P 19 := Classical.byContradiction fun opp => c3005 opp
  have u3 : P 25 := Classical.byContradiction fun opp => c3000 opp
  have u4 : P 28 := Classical.byContradiction fun opp => c3003 opp
  have u5 : P 29 := Classical.byContradiction fun opp => c3009 opp
  have u6 : P 32 := Classical.byContradiction fun opp => c3008 opp
  have u7 : P 33 := Classical.byContradiction fun opp => c2943 opp
  have u8 : P 34 := Classical.byContradiction fun opp => c2944 opp
  exact c718 arg2 arg3 arg4 arg5 arg6 arg7 arg8 arg9 arg20 arg14 arg10 arg11 arg0 arg1 arg19 u0 arg12 arg16 u1 u2 arg17 arg18 arg13 arg24 arg21 u3 arg22 arg23 u4 u5 arg15 arg25 u6 u7 u8

private theorem r3339 (P : Nat → Prop)
    (c2999 : C2999 P)
    (c3001 : C3001 P)
    (c3005 : C3005 P)
    (c3000 : C3000 P)
    (c3003 : C3003 P)
    (c3009 : C3009 P)
    (c3008 : C3008 P)
    (c2943 : C2943 P)
    (c2944 : C2944 P)
    (c719 : C719 P)
    : C3339 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5 arg6 arg7 arg8 arg9 arg10 arg11 arg12 arg13 arg14 arg15 arg16 arg17 arg18 arg19 arg20 arg21 arg22 arg23 arg24 arg25
  have u0 : P 15 := Classical.byContradiction fun opp => c2999 opp
  have u1 : P 18 := Classical.byContradiction fun opp => c3001 opp
  have u2 : P 19 := Classical.byContradiction fun opp => c3005 opp
  have u3 : P 25 := Classical.byContradiction fun opp => c3000 opp
  have u4 : P 28 := Classical.byContradiction fun opp => c3003 opp
  have u5 : P 29 := Classical.byContradiction fun opp => c3009 opp
  have u6 : P 32 := Classical.byContradiction fun opp => c3008 opp
  have u7 : P 33 := Classical.byContradiction fun opp => c2943 opp
  have u8 : P 34 := Classical.byContradiction fun opp => c2944 opp
  exact c719 arg2 arg3 arg4 arg5 arg6 arg7 arg8 arg9 arg14 arg13 arg10 arg11 arg0 arg19 arg15 u0 arg1 arg16 u1 u2 arg17 arg18 arg12 arg20 arg21 u3 arg22 arg23 u4 u5 arg24 arg25 u6 u7 u8

private theorem r3349 (P : Nat → Prop)
    (c3000 : C3000 P)
    (c870 : C870 P)
    : C3349 P := by
  intro arg0 arg1
  have u0 : P 25 := Classical.byContradiction fun opp => c3000 opp
  exact c870 arg1 arg0 u0

private theorem r3350 (P : Nat → Prop)
    (c3000 : C3000 P)
    (c877 : C877 P)
    : C3350 P := by
  intro arg0 arg1
  have u0 : P 25 := Classical.byContradiction fun opp => c3000 opp
  exact c877 arg0 arg1 u0

private theorem r3352 (P : Nat → Prop)
    (c2944 : C2944 P)
    (c882 : C882 P)
    : C3352 P := by
  intro arg0 arg1
  have u0 : P 34 := Classical.byContradiction fun opp => c2944 opp
  exact c882 arg1 u0 arg0

private theorem r3355 (P : Nat → Prop)
    (c3000 : C3000 P)
    (c891 : C891 P)
    : C3355 P := by
  intro arg0 arg1
  have u0 : P 25 := Classical.byContradiction fun opp => c3000 opp
  exact c891 arg1 arg0 u0

private theorem r3356 (P : Nat → Prop)
    (c3000 : C3000 P)
    (c895 : C895 P)
    : C3356 P := by
  intro arg0 arg1
  have u0 : P 25 := Classical.byContradiction fun opp => c3000 opp
  exact c895 arg0 arg1 u0

private theorem r3360 (P : Nat → Prop)
    (c3000 : C3000 P)
    (c910 : C910 P)
    : C3360 P := by
  intro arg0 arg1
  have u0 : P 25 := Classical.byContradiction fun opp => c3000 opp
  exact c910 arg1 arg0 u0

private theorem r3366 (P : Nat → Prop)
    (c3003 : C3003 P)
    (c931 : C931 P)
    : C3366 P := by
  intro arg0 arg1
  have u0 : P 28 := Classical.byContradiction fun opp => c3003 opp
  exact c931 arg0 arg1 u0

private theorem r3371 (P : Nat → Prop)
    (c3003 : C3003 P)
    (c962 : C962 P)
    : C3371 P := by
  intro arg0 arg1
  have u0 : P 28 := Classical.byContradiction fun opp => c3003 opp
  exact c962 arg1 arg0 u0

private theorem r3372 (P : Nat → Prop)
    (c2943 : C2943 P)
    (c975 : C975 P)
    : C3372 P := by
  intro arg0 arg1
  have u0 : P 33 := Classical.byContradiction fun opp => c2943 opp
  exact c975 arg0 u0 arg1

private theorem r3373 (P : Nat → Prop)
    (c3009 : C3009 P)
    (c976 : C976 P)
    : C3373 P := by
  intro arg0 arg1
  have u0 : P 29 := Classical.byContradiction fun opp => c3009 opp
  exact c976 arg0 u0 arg1

private theorem r3375 (P : Nat → Prop)
    (c3000 : C3000 P)
    (c982 : C982 P)
    : C3375 P := by
  intro arg0 arg1
  have u0 : P 25 := Classical.byContradiction fun opp => c3000 opp
  exact c982 arg0 u0 arg1

private theorem r3378 (P : Nat → Prop)
    (c3009 : C3009 P)
    (c997 : C997 P)
    : C3378 P := by
  intro arg0 arg1
  have u0 : P 29 := Classical.byContradiction fun opp => c3009 opp
  exact c997 arg0 u0 arg1

private theorem r3383 (P : Nat → Prop)
    (c3009 : C3009 P)
    (c1019 : C1019 P)
    : C3383 P := by
  intro arg0 arg1
  have u0 : P 29 := Classical.byContradiction fun opp => c3009 opp
  exact c1019 arg0 arg1 u0

theorem deriveD9 (P : Nat → Prop)
    (hB14 : B14 P)
    (hB15 : B15 P)
    (hB19 : B19 P)
    (hB20 : B20 P)
    (hB21 : B21 P)
    (hB22 : B22 P)
    (hD1 : D1 P)
    (hD2 : D2 P)
    (hD3 : D3 P)
    : D9 P := by
  have c3302 := r3302 P hD2.c3000 hD3.c3009 hD1.c2943 hB14.c643
  have c3305 := r3305 P hD2.c3000 hD3.c3009 hD1.c2943 hB14.c649
  have c3306 := r3306 P hD3.c3010 hB14.c650
  have c3307 := r3307 P hD2.c3003 hD3.c3009 hD1.c2944 hB14.c651
  have c3308 := r3308 P hD2.c3003 hD3.c3009 hD1.c2944 hB14.c653
  have c3309 := r3309 P hD2.c3003 hD3.c3009 hD1.c2944 hB14.c656
  have c3310 := r3310 P hD2.c3003 hD3.c3009 hD1.c2944 hB14.c657
  have c3311 := r3311 P hD2.c3003 hD3.c3009 hD1.c2944 hB14.c659
  have c3312 := r3312 P hD2.c3003 hD3.c3009 hD1.c2944 hB14.c662
  have c3313 := r3313 P hD2.c3003 hD3.c3009 hD1.c2944 hB14.c663
  have c3314 := r3314 P hD2.c3003 hD3.c3009 hD1.c2944 hB14.c665
  have c3315 := r3315 P hD2.c3003 hD3.c3009 hD1.c2944 hB14.c668
  have c3316 := r3316 P hD2.c3003 hD3.c3009 hD1.c2944 hB14.c671
  have c3317 := r3317 P hD2.c3003 hD3.c3009 hD1.c2944 hB14.c674
  have c3318 := r3318 P hD2.c3003 hD3.c3009 hD1.c2944 hB14.c675
  have c3320 := r3320 P hD2.c3003 hD3.c3009 hD1.c2944 hB15.c680
  have c3337 := r3337 P hD3.c3008 hD3.c3005 hD2.c2999 hD2.c3000 hD2.c3001 hD2.c3003 hD3.c3009 hD2.c2965
  have c3338 := r3338 P hD2.c2999 hD2.c3001 hD3.c3005 hD2.c3000 hD2.c3003 hD3.c3009 hD3.c3008 hD1.c2943 hD1.c2944 hB15.c718
  have c3339 := r3339 P hD2.c2999 hD2.c3001 hD3.c3005 hD2.c3000 hD2.c3003 hD3.c3009 hD3.c3008 hD1.c2943 hD1.c2944 hB15.c719
  have c3349 := r3349 P hD2.c3000 hB19.c870
  have c3350 := r3350 P hD2.c3000 hB19.c877
  have c3352 := r3352 P hD1.c2944 hB19.c882
  have c3355 := r3355 P hD2.c3000 hB19.c891
  have c3356 := r3356 P hD2.c3000 hB19.c895
  have c3360 := r3360 P hD2.c3000 hB20.c910
  have c3366 := r3366 P hD2.c3003 hB20.c931
  have c3371 := r3371 P hD2.c3003 hB21.c962
  have c3372 := r3372 P hD1.c2943 hB21.c975
  have c3373 := r3373 P hD3.c3009 hB21.c976
  have c3375 := r3375 P hD2.c3000 hB21.c982
  have c3378 := r3378 P hD3.c3009 hB22.c997
  have c3383 := r3383 P hD3.c3009 hB22.c1019
  exact ⟨c3302, c3305, c3306, c3307, c3308, c3309, c3310, c3311, c3312, c3313, c3314, c3315, c3316, c3317, c3318, c3320, c3337, c3338, c3339, c3349, c3350, c3352, c3355, c3356, c3360, c3366, c3371, c3372, c3373, c3375, c3378, c3383⟩
end E827Upper.Ordinary.RUP
