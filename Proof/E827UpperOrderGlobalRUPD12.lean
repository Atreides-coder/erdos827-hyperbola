module

public import Proof.E827UpperOrderGlobalRUPTypes

@[expose] public section

/-! Unit propagation, reconstructed from the LRAT hints. -/
namespace E827Upper.Ordinary.RUP
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option linter.unusedVariables false

private theorem r3572 (P : Nat → Prop)
    (c2999 : C2999 P)
    (c1997 : C1997 P)
    : C3572 P := by
  intro arg0 arg1
  have u0 : P 15 := Classical.byContradiction fun opp => c2999 opp
  exact c1997 arg0 u0 arg1

private theorem r3597 (P : Nat → Prop)
    (c3000 : C3000 P)
    (c2043 : C2043 P)
    : C3597 P := by
  intro arg0 arg1
  have u0 : P 25 := Classical.byContradiction fun opp => c3000 opp
  exact c2043 arg0 u0 arg1

private theorem r3598 (P : Nat → Prop)
    (c3000 : C3000 P)
    (c2046 : C2046 P)
    : C3598 P := by
  intro arg0 arg1
  have u0 : P 25 := Classical.byContradiction fun opp => c3000 opp
  exact c2046 arg0 u0 arg1

private theorem r3599 (P : Nat → Prop)
    (c2999 : C2999 P)
    (c2052 : C2052 P)
    : C3599 P := by
  intro arg0 arg1
  have u0 : P 15 := Classical.byContradiction fun opp => c2999 opp
  exact c2052 arg0 u0 arg1

private theorem r3601 (P : Nat → Prop)
    (c2999 : C2999 P)
    (c2056 : C2056 P)
    : C3601 P := by
  intro arg0 arg1
  have u0 : P 15 := Classical.byContradiction fun opp => c2999 opp
  exact c2056 arg0 u0 arg1

private theorem r3616 (P : Nat → Prop)
    (c2999 : C2999 P)
    (c2409 : C2409 P)
    : C3616 P := by
  intro arg0 arg1 arg2
  have u0 : P 15 := Classical.byContradiction fun opp => c2999 opp
  exact c2409 arg1 arg0 u0 arg2

private theorem r3617 (P : Nat → Prop)
    (c2944 : C2944 P)
    (c3000 : C3000 P)
    (c2410 : C2410 P)
    : C3617 P := by
  intro arg0 arg1
  have u0 : P 34 := Classical.byContradiction fun opp => c2944 opp
  have u1 : P 25 := Classical.byContradiction fun opp => c3000 opp
  exact c2410 arg0 arg1 u0 u1

private theorem r3622 (P : Nat → Prop)
    (c3001 : C3001 P)
    (c2430 : C2430 P)
    : C3622 P := by
  intro arg0 arg1 arg2
  have u0 : P 18 := Classical.byContradiction fun opp => c3001 opp
  exact c2430 arg1 arg0 u0 arg2

private theorem r3624 (P : Nat → Prop)
    (c2943 : C2943 P)
    (c2436 : C2436 P)
    : C3624 P := by
  intro arg0 arg1 arg2
  have u0 : P 33 := Classical.byContradiction fun opp => c2943 opp
  exact c2436 arg0 arg2 u0 arg1

private theorem r3637 (P : Nat → Prop)
    (c3008 : C3008 P)
    (c2488 : C2488 P)
    : C3637 P := by
  intro arg0 arg1 arg2
  have u0 : P 32 := Classical.byContradiction fun opp => c3008 opp
  exact c2488 arg0 arg1 u0 arg2

private theorem r3640 (P : Nat → Prop)
    (c2999 : C2999 P)
    (c2491 : C2491 P)
    : C3640 P := by
  intro arg0 arg1 arg2
  have u0 : P 15 := Classical.byContradiction fun opp => c2999 opp
  exact c2491 arg0 u0 arg2 arg1

private theorem r3642 (P : Nat → Prop)
    (c3005 : C3005 P)
    (c2508 : C2508 P)
    : C3642 P := by
  intro arg0 arg1 arg2
  have u0 : P 19 := Classical.byContradiction fun opp => c3005 opp
  exact c2508 arg0 arg2 u0 arg1

private theorem r3659 (P : Nat → Prop)
    (c2999 : C2999 P)
    (c3005 : C3005 P)
    (c2551 : C2551 P)
    : C3659 P := by
  intro arg0 arg1
  have u0 : P 15 := Classical.byContradiction fun opp => c2999 opp
  have u1 : P 19 := Classical.byContradiction fun opp => c3005 opp
  exact c2551 arg0 arg1 u1 u0

private theorem r3660 (P : Nat → Prop)
    (c3008 : C3008 P)
    (c2552 : C2552 P)
    : C3660 P := by
  intro arg0 arg1 arg2
  have u0 : P 32 := Classical.byContradiction fun opp => c3008 opp
  exact c2552 arg0 arg1 u0 arg2

private theorem r3662 (P : Nat → Prop)
    (c3001 : C3001 P)
    (c2999 : C2999 P)
    (c2557 : C2557 P)
    : C3662 P := by
  intro arg0 arg1
  have u0 : P 18 := Classical.byContradiction fun opp => c3001 opp
  have u1 : P 15 := Classical.byContradiction fun opp => c2999 opp
  exact c2557 arg0 arg1 u0 u1

private theorem r3665 (P : Nat → Prop)
    (c2943 : C2943 P)
    (c2570 : C2570 P)
    : C3665 P := by
  intro arg0 arg1 arg2
  have u0 : P 33 := Classical.byContradiction fun opp => c2943 opp
  exact c2570 arg0 arg1 u0 arg2

private theorem r3666 (P : Nat → Prop)
    (c2943 : C2943 P)
    (c2571 : C2571 P)
    : C3666 P := by
  intro arg0 arg1 arg2
  have u0 : P 33 := Classical.byContradiction fun opp => c2943 opp
  exact c2571 arg0 arg1 u0 arg2

private theorem r3668 (P : Nat → Prop)
    (c3005 : C3005 P)
    (c2579 : C2579 P)
    : C3668 P := by
  intro arg0 arg1 arg2
  have u0 : P 19 := Classical.byContradiction fun opp => c3005 opp
  exact c2579 arg0 arg1 u0 arg2

private theorem r3669 (P : Nat → Prop)
    (c2999 : C2999 P)
    (c2585 : C2585 P)
    : C3669 P := by
  intro arg0 arg1 arg2
  have u0 : P 15 := Classical.byContradiction fun opp => c2999 opp
  exact c2585 arg0 arg1 u0 arg2

private theorem r3679 (P : Nat → Prop)
    (c2999 : C2999 P)
    (c2621 : C2621 P)
    : C3679 P := by
  intro arg0 arg1 arg2
  have u0 : P 15 := Classical.byContradiction fun opp => c2999 opp
  exact c2621 arg2 arg0 arg1 u0

private theorem r3698 (P : Nat → Prop)
    (c2999 : C2999 P)
    (c2683 : C2683 P)
    : C3698 P := by
  intro arg0 arg1 arg2
  have u0 : P 15 := Classical.byContradiction fun opp => c2999 opp
  exact c2683 arg1 arg0 arg2 u0

private theorem r3703 (P : Nat → Prop)
    (c3000 : C3000 P)
    (c2694 : C2694 P)
    : C3703 P := by
  intro arg0 arg1 arg2
  have u0 : P 25 := Classical.byContradiction fun opp => c3000 opp
  exact c2694 arg0 u0 arg1 arg2

private theorem r3717 (P : Nat → Prop)
    (c2944 : C2944 P)
    (c2714 : C2714 P)
    : C3717 P := by
  intro arg0 arg1 arg2
  have u0 : P 34 := Classical.byContradiction fun opp => c2944 opp
  exact c2714 arg0 arg1 u0 arg2

private theorem r3718 (P : Nat → Prop)
    (c3001 : C3001 P)
    (c2715 : C2715 P)
    : C3718 P := by
  intro arg0 arg1 arg2
  have u0 : P 18 := Classical.byContradiction fun opp => c3001 opp
  exact c2715 arg0 arg1 u0 arg2

private theorem r3720 (P : Nat → Prop)
    (c3005 : C3005 P)
    (c2719 : C2719 P)
    : C3720 P := by
  intro arg0 arg1 arg2
  have u0 : P 19 := Classical.byContradiction fun opp => c3005 opp
  exact c2719 arg0 arg1 u0 arg2

private theorem r3739 (P : Nat → Prop)
    (c3001 : C3001 P)
    (c2794 : C2794 P)
    : C3739 P := by
  intro arg0 arg1 arg2
  have u0 : P 18 := Classical.byContradiction fun opp => c3001 opp
  exact c2794 arg0 arg1 u0 arg2

private theorem r3740 (P : Nat → Prop)
    (c3005 : C3005 P)
    (c2845 : C2845 P)
    : C3740 P := by
  intro arg0 arg1 arg2 arg3
  have u0 : P 19 := Classical.byContradiction fun opp => c3005 opp
  exact c2845 arg0 arg1 u0 arg2 arg3

private theorem r3757 (P : Nat → Prop)
    (c3037 : C3037 P)
    (c2890 : C2890 P)
    : C3757 P := by
  intro arg0 arg1 arg2 arg3
  have u0 : ¬ P 62 := fun opp => c3037 opp
  exact c2890 arg0 arg1 u0 arg2 arg3

private theorem r3758 (P : Nat → Prop)
    (c3037 : C3037 P)
    (c2896 : C2896 P)
    : C3758 P := by
  intro arg0 arg1 arg2 arg3 arg4
  have u0 : ¬ P 62 := fun opp => c3037 opp
  exact c2896 arg0 u0 arg2 arg3 arg1 arg4

private theorem r3760 (P : Nat → Prop)
    (c3001 : C3001 P)
    (c2917 : C2917 P)
    : C3760 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5 arg6 arg7 arg8 arg9 arg10 arg11 arg12 arg13 arg14 arg15 arg16 arg17 arg18 arg19
  have u0 : P 18 := Classical.byContradiction fun opp => c3001 opp
  exact c2917 arg1 arg3 arg7 u0 arg19 arg4 arg5 arg6 arg0 arg8 arg9 arg10 arg11 arg12 arg13 arg14 arg15 arg16 arg17 arg18 arg2

private theorem r3761 (P : Nat → Prop)
    (c3001 : C3001 P)
    (c2919 : C2919 P)
    : C3761 P := by
  intro arg0 arg1 arg2 arg3
  have u0 : P 18 := Classical.byContradiction fun opp => c3001 opp
  exact c2919 arg0 arg2 arg1 u0 arg3

private theorem r3767 (P : Nat → Prop)
    (c3008 : C3008 P)
    (c2949 : C2949 P)
    : C3767 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5 arg6 arg7 arg8 arg9 arg10 arg11
  have u0 : P 32 := Classical.byContradiction fun opp => c3008 opp
  exact c2949 arg0 arg6 arg3 arg1 arg4 arg5 arg7 arg9 arg8 arg2 arg10 arg11 u0

theorem deriveD12 (P : Nat → Prop)
    (hB44 : B44 P)
    (hB45 : B45 P)
    (hB53 : B53 P)
    (hB54 : B54 P)
    (hB55 : B55 P)
    (hB56 : B56 P)
    (hB57 : B57 P)
    (hB58 : B58 P)
    (hB59 : B59 P)
    (hB60 : B60 P)
    (hB62 : B62 P)
    (hB63 : B63 P)
    (hD0 : D0 P)
    (hD1 : D1 P)
    (hD2 : D2 P)
    (hD3 : D3 P)
    : D12 P := by
  have c3572 := r3572 P hD2.c2999 hB44.c1997
  have c3597 := r3597 P hD2.c3000 hB45.c2043
  have c3598 := r3598 P hD2.c3000 hB45.c2046
  have c3599 := r3599 P hD2.c2999 hB45.c2052
  have c3601 := r3601 P hD2.c2999 hB45.c2056
  have c3616 := r3616 P hD2.c2999 hB53.c2409
  have c3617 := r3617 P hD1.c2944 hD2.c3000 hB53.c2410
  have c3622 := r3622 P hD2.c3001 hB53.c2430
  have c3624 := r3624 P hD1.c2943 hB54.c2436
  have c3637 := r3637 P hD3.c3008 hB55.c2488
  have c3640 := r3640 P hD2.c2999 hB55.c2491
  have c3642 := r3642 P hD3.c3005 hB55.c2508
  have c3659 := r3659 P hD2.c2999 hD3.c3005 hB56.c2551
  have c3660 := r3660 P hD3.c3008 hB56.c2552
  have c3662 := r3662 P hD2.c3001 hD2.c2999 hB56.c2557
  have c3665 := r3665 P hD1.c2943 hB57.c2570
  have c3666 := r3666 P hD1.c2943 hB57.c2571
  have c3668 := r3668 P hD3.c3005 hB57.c2579
  have c3669 := r3669 P hD2.c2999 hB57.c2585
  have c3679 := r3679 P hD2.c2999 hB58.c2621
  have c3698 := r3698 P hD2.c2999 hB59.c2683
  have c3703 := r3703 P hD2.c3000 hB59.c2694
  have c3717 := r3717 P hD1.c2944 hB60.c2714
  have c3718 := r3718 P hD2.c3001 hB60.c2715
  have c3720 := r3720 P hD3.c3005 hB60.c2719
  have c3739 := r3739 P hD2.c3001 hB62.c2794
  have c3740 := r3740 P hD3.c3005 hB63.c2845
  have c3757 := r3757 P hD3.c3037 hD0.c2890
  have c3758 := r3758 P hD3.c3037 hD0.c2896
  have c3760 := r3760 P hD2.c3001 hD0.c2917
  have c3761 := r3761 P hD2.c3001 hD0.c2919
  have c3767 := r3767 P hD3.c3008 hD1.c2949
  exact ⟨c3572, c3597, c3598, c3599, c3601, c3616, c3617, c3622, c3624, c3637, c3640, c3642, c3659, c3660, c3662, c3665, c3666, c3668, c3669, c3679, c3698, c3703, c3717, c3718, c3720, c3739, c3740, c3757, c3758, c3760, c3761, c3767⟩
end E827Upper.Ordinary.RUP
