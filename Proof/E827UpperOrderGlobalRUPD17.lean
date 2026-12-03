module

public import Proof.E827UpperOrderGlobalRUPTypes

@[expose] public section

/-! Unit propagation, reconstructed from the LRAT hints. -/
namespace E827Upper.Ordinary.RUP
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option linter.unusedVariables false

private theorem r3969 (P : Nat → Prop)
    (c3900 : C3900 P)
    (c3864 : C3864 P)
    (c1506 : C1506 P)
    : C3969 P := by
  intro arg0
  have u0 : ¬ P 12 := fun opp => c3900 opp
  have u1 : ¬ P 17 := fun opp => c3864 opp
  exact c1506 arg0 u0 u1

private theorem r3970 (P : Nat → Prop)
    (c3900 : C3900 P)
    (c3864 : C3864 P)
    (c1530 : C1530 P)
    : C3970 P := by
  intro arg0
  have u0 : ¬ P 12 := fun opp => c3900 opp
  have u1 : ¬ P 17 := fun opp => c3864 opp
  exact c1530 arg0 u0 u1

private theorem r3971 (P : Nat → Prop)
    (c3901 : C3901 P)
    (c3438 : C3438 P)
    : C3971 P := by
  intro arg0
  have u0 : ¬ P 13 := fun opp => c3901 opp
  exact c3438 arg0 u0

private theorem r3972 (P : Nat → Prop)
    (c3901 : C3901 P)
    (c3439 : C3439 P)
    : C3972 P := by
  intro arg0
  have u0 : ¬ P 13 := fun opp => c3901 opp
  exact c3439 arg0 u0

private theorem r3973 (P : Nat → Prop)
    (c3901 : C3901 P)
    (c3440 : C3440 P)
    : C3973 P := by
  intro arg0
  have u0 : ¬ P 13 := fun opp => c3901 opp
  exact c3440 arg0 u0

private theorem r3974 (P : Nat → Prop)
    (c3901 : C3901 P)
    (c3455 : C3455 P)
    : C3974 P := by
  intro arg0
  have u0 : ¬ P 13 := fun opp => c3901 opp
  exact c3455 arg0 u0

private theorem r3975 (P : Nat → Prop)
    (c3901 : C3901 P)
    (c3457 : C3457 P)
    : C3975 P := by
  intro arg0
  have u0 : ¬ P 13 := fun opp => c3901 opp
  exact c3457 arg0 u0

private theorem r3976 (P : Nat → Prop)
    (c3901 : C3901 P)
    (c3939 : C3939 P)
    (c2156 : C2156 P)
    : C3976 P := by
  intro arg0
  have u0 : ¬ P 13 := fun opp => c3901 opp
  have u1 : ¬ P 7 := fun opp => c3939 opp
  exact c2156 arg0 u1 u0

private theorem r3977 (P : Nat → Prop)
    (c3901 : C3901 P)
    (c3939 : C3939 P)
    (c2172 : C2172 P)
    : C3977 P := by
  intro arg0
  have u0 : ¬ P 13 := fun opp => c3901 opp
  have u1 : ¬ P 7 := fun opp => c3939 opp
  exact c2172 arg0 u1 u0

private theorem r3980 (P : Nat → Prop)
    (c3901 : C3901 P)
    (c3801 : C3801 P)
    (c2173 : C2173 P)
    : C3980 P := by
  intro arg0
  have u0 : ¬ P 13 := fun opp => c3901 opp
  have u1 : ¬ P 1 := fun opp => c3801 opp
  exact c2173 arg0 u1 u0

private theorem r3981 (P : Nat → Prop)
    (c3901 : C3901 P)
    (c3801 : C3801 P)
    (c2183 : C2183 P)
    : C3981 P := by
  intro arg0
  have u0 : ¬ P 13 := fun opp => c3901 opp
  have u1 : ¬ P 1 := fun opp => c3801 opp
  exact c2183 arg0 u1 u0

private theorem r3982 (P : Nat → Prop)
    (c3901 : C3901 P)
    (c3797 : C3797 P)
    (c1643 : C1643 P)
    : C3982 P := by
  intro arg0
  have u0 : ¬ P 13 := fun opp => c3901 opp
  have u1 : ¬ P 10 := fun opp => c3797 opp
  exact c1643 arg0 u1 u0

private theorem r3983 (P : Nat → Prop)
    (c3901 : C3901 P)
    (c3797 : C3797 P)
    (c1669 : C1669 P)
    : C3983 P := by
  intro arg0
  have u0 : ¬ P 13 := fun opp => c3901 opp
  have u1 : ¬ P 10 := fun opp => c3797 opp
  exact c1669 arg0 u1 u0

private theorem r3984 (P : Nat → Prop)
    (c3926 : C3926 P)
    (c41 : C41 P)
    : C3984 P := by
  intro arg0
  have u0 : ¬ P 21 := fun opp => c3926 opp
  exact c41 arg0 u0

private theorem r3991 (P : Nat → Prop)
    (c3938 : C3938 P)
    (c6 : C6 P)
    : C3991 P := by
  intro arg0
  have u0 : ¬ P 6 := fun opp => c3938 opp
  exact c6 arg0 u0

private theorem r3992 (P : Nat → Prop)
    (c3938 : C3938 P)
    (c11 : C11 P)
    : C3992 P := by
  intro arg0
  have u0 : ¬ P 6 := fun opp => c3938 opp
  exact c11 arg0 u0

private theorem r4006 (P : Nat → Prop)
    (c3938 : C3938 P)
    (c3991 : C3991 P)
    (c3804 : C3804 P)
    (c3889 : C3889 P)
    (c3900 : C3900 P)
    (c128 : C128 P)
    : C4006 P := by
  intro arg0
  have u0 : ¬ P 6 := fun opp => c3938 opp
  have u1 : ¬ P 3 := fun opp => c3991 opp
  have u2 : ¬ P 0 := fun opp => c3804 opp
  have u3 : ¬ P 22 := fun opp => c3889 opp
  have u4 : ¬ P 12 := fun opp => c3900 opp
  exact c128 arg0 u2 u1 u0 u4 u3

private theorem r4007 (P : Nat → Prop)
    (c3938 : C3938 P)
    (c3991 : C3991 P)
    (c3804 : C3804 P)
    (c3889 : C3889 P)
    (c3900 : C3900 P)
    (c134 : C134 P)
    : C4007 P := by
  intro arg0
  have u0 : ¬ P 6 := fun opp => c3938 opp
  have u1 : ¬ P 3 := fun opp => c3991 opp
  have u2 : ¬ P 0 := fun opp => c3804 opp
  have u3 : ¬ P 22 := fun opp => c3889 opp
  have u4 : ¬ P 12 := fun opp => c3900 opp
  exact c134 arg0 u2 u1 u0 u4 u3

private theorem r4008 (P : Nat → Prop)
    (c3938 : C3938 P)
    (c3991 : C3991 P)
    (c3804 : C3804 P)
    (c3889 : C3889 P)
    (c3900 : C3900 P)
    (c140 : C140 P)
    : C4008 P := by
  intro arg0
  have u0 : ¬ P 6 := fun opp => c3938 opp
  have u1 : ¬ P 3 := fun opp => c3991 opp
  have u2 : ¬ P 0 := fun opp => c3804 opp
  have u3 : ¬ P 22 := fun opp => c3889 opp
  have u4 : ¬ P 12 := fun opp => c3900 opp
  exact c140 arg0 u2 u1 u0 u4 u3

private theorem r4009 (P : Nat → Prop)
    (c3938 : C3938 P)
    (c3991 : C3991 P)
    (c3804 : C3804 P)
    (c3889 : C3889 P)
    (c3900 : C3900 P)
    (c146 : C146 P)
    : C4009 P := by
  intro arg0
  have u0 : ¬ P 6 := fun opp => c3938 opp
  have u1 : ¬ P 3 := fun opp => c3991 opp
  have u2 : ¬ P 0 := fun opp => c3804 opp
  have u3 : ¬ P 22 := fun opp => c3889 opp
  have u4 : ¬ P 12 := fun opp => c3900 opp
  exact c146 arg0 u2 u1 u0 u4 u3

private theorem r4010 (P : Nat → Prop)
    (c3938 : C3938 P)
    (c3991 : C3991 P)
    (c3804 : C3804 P)
    (c3889 : C3889 P)
    (c3900 : C3900 P)
    (c152 : C152 P)
    : C4010 P := by
  intro arg0
  have u0 : ¬ P 6 := fun opp => c3938 opp
  have u1 : ¬ P 3 := fun opp => c3991 opp
  have u2 : ¬ P 0 := fun opp => c3804 opp
  have u3 : ¬ P 22 := fun opp => c3889 opp
  have u4 : ¬ P 12 := fun opp => c3900 opp
  exact c152 arg0 u2 u1 u0 u4 u3

private theorem r4015 (P : Nat → Prop)
    (c3939 : C3939 P)
    (c3801 : C3801 P)
    (c2191 : C2191 P)
    : C4015 P := by
  intro arg0
  have u0 : ¬ P 7 := fun opp => c3939 opp
  have u1 : ¬ P 1 := fun opp => c3801 opp
  exact c2191 arg0 u1 u0

private theorem r4016 (P : Nat → Prop)
    (c3939 : C3939 P)
    (c3801 : C3801 P)
    (c2199 : C2199 P)
    : C4016 P := by
  intro arg0
  have u0 : ¬ P 7 := fun opp => c3939 opp
  have u1 : ¬ P 1 := fun opp => c3801 opp
  exact c2199 arg0 u1 u0

private theorem r4026 (P : Nat → Prop)
    (c3960 : C3960 P)
    (c3992 : C3992 P)
    (c2292 : C2292 P)
    : C4026 P := by
  intro arg0
  have u0 : ¬ P 11 := fun opp => c3960 opp
  have u1 : ¬ P 5 := fun opp => c3992 opp
  exact c2292 arg0 u1 u0

private theorem r4027 (P : Nat → Prop)
    (c3960 : C3960 P)
    (c3992 : C3992 P)
    (c2308 : C2308 P)
    : C4027 P := by
  intro arg0
  have u0 : ¬ P 11 := fun opp => c3960 opp
  have u1 : ¬ P 5 := fun opp => c3992 opp
  exact c2308 arg0 u1 u0

private theorem r4028 (P : Nat → Prop)
    (c3960 : C3960 P)
    (c3804 : C3804 P)
    (c2310 : C2310 P)
    : C4028 P := by
  intro arg0
  have u0 : ¬ P 11 := fun opp => c3960 opp
  have u1 : ¬ P 0 := fun opp => c3804 opp
  exact c2310 arg0 u1 u0

private theorem r4029 (P : Nat → Prop)
    (c3960 : C3960 P)
    (c3804 : C3804 P)
    (c2323 : C2323 P)
    : C4029 P := by
  intro arg0
  have u0 : ¬ P 11 := fun opp => c3960 opp
  have u1 : ¬ P 0 := fun opp => c3804 opp
  exact c2323 arg0 u1 u0

private theorem r4030 (P : Nat → Prop)
    (c3960 : C3960 P)
    (c3874 : C3874 P)
    (c1584 : C1584 P)
    : C4030 P := by
  intro arg0
  have u0 : ¬ P 11 := fun opp => c3960 opp
  have u1 : ¬ P 16 := fun opp => c3874 opp
  exact c1584 arg0 u0 u1

private theorem r4031 (P : Nat → Prop)
    (c3960 : C3960 P)
    (c3874 : C3874 P)
    (c1618 : C1618 P)
    : C4031 P := by
  intro arg0
  have u0 : ¬ P 11 := fun opp => c3960 opp
  have u1 : ¬ P 16 := fun opp => c3874 opp
  exact c1618 arg0 u0 u1

private theorem r4032 (P : Nat → Prop)
    (c3960 : C3960 P)
    (c3874 : C3874 P)
    (c3640 : C3640 P)
    : C4032 P := by
  intro arg0
  have u0 : ¬ P 11 := fun opp => c3960 opp
  have u1 : ¬ P 16 := fun opp => c3874 opp
  exact c3640 arg0 u1 u0

private theorem r4034 (P : Nat → Prop)
    (c3984 : C3984 P)
    (c3804 : C3804 P)
    (c3801 : C3801 P)
    (c3798 : C3798 P)
    (c3797 : C3797 P)
    (c72 : C72 P)
    : C4034 P := by
  intro arg0
  have u0 : ¬ P 20 := fun opp => c3984 opp
  have u1 : ¬ P 0 := fun opp => c3804 opp
  have u2 : ¬ P 1 := fun opp => c3801 opp
  have u3 : ¬ P 4 := fun opp => c3798 opp
  have u4 : ¬ P 10 := fun opp => c3797 opp
  exact c72 arg0 u1 u2 u3 u4 u0

private theorem r4035 (P : Nat → Prop)
    (c3984 : C3984 P)
    (c3804 : C3804 P)
    (c3801 : C3801 P)
    (c3798 : C3798 P)
    (c3797 : C3797 P)
    (c78 : C78 P)
    : C4035 P := by
  intro arg0
  have u0 : ¬ P 20 := fun opp => c3984 opp
  have u1 : ¬ P 0 := fun opp => c3804 opp
  have u2 : ¬ P 1 := fun opp => c3801 opp
  have u3 : ¬ P 4 := fun opp => c3798 opp
  have u4 : ¬ P 10 := fun opp => c3797 opp
  exact c78 arg0 u1 u2 u3 u4 u0

theorem deriveD17 (P : Nat → Prop)
    (hB0 : B0 P)
    (hB1 : B1 P)
    (hB2 : B2 P)
    (hB3 : B3 P)
    (hB33 : B33 P)
    (hB35 : B35 P)
    (hB36 : B36 P)
    (hB37 : B37 P)
    (hB47 : B47 P)
    (hB48 : B48 P)
    (hB50 : B50 P)
    (hB51 : B51 P)
    (hD10 : D10 P)
    (hD11 : D11 P)
    (hD12 : D12 P)
    (hD13 : D13 P)
    (hD14 : D14 P)
    (hD15 : D15 P)
    (hD16 : D16 P)
    : D17 P := by
  have c3969 := r3969 P hD15.c3900 hD15.c3864 hB33.c1506
  have c3970 := r3970 P hD15.c3900 hD15.c3864 hB33.c1530
  have c3971 := r3971 P hD15.c3901 hD10.c3438
  have c3972 := r3972 P hD15.c3901 hD10.c3439
  have c3973 := r3973 P hD15.c3901 hD10.c3440
  have c3974 := r3974 P hD15.c3901 hD11.c3455
  have c3975 := r3975 P hD15.c3901 hD11.c3457
  have c3976 := r3976 P hD15.c3901 hD16.c3939 hB47.c2156
  have c3977 := r3977 P hD15.c3901 hD16.c3939 hB48.c2172
  have c3980 := r3980 P hD15.c3901 hD14.c3801 hB48.c2173
  have c3981 := r3981 P hD15.c3901 hD14.c3801 hB48.c2183
  have c3982 := r3982 P hD15.c3901 hD13.c3797 hB36.c1643
  have c3983 := r3983 P hD15.c3901 hD13.c3797 hB37.c1669
  have c3984 := r3984 P hD16.c3926 hB0.c41
  have c3991 := r3991 P hD16.c3938 hB0.c6
  have c3992 := r3992 P hD16.c3938 hB0.c11
  have c4006 := r4006 P hD16.c3938 c3991 hD14.c3804 hD15.c3889 hD15.c3900 hB2.c128
  have c4007 := r4007 P hD16.c3938 c3991 hD14.c3804 hD15.c3889 hD15.c3900 hB2.c134
  have c4008 := r4008 P hD16.c3938 c3991 hD14.c3804 hD15.c3889 hD15.c3900 hB3.c140
  have c4009 := r4009 P hD16.c3938 c3991 hD14.c3804 hD15.c3889 hD15.c3900 hB3.c146
  have c4010 := r4010 P hD16.c3938 c3991 hD14.c3804 hD15.c3889 hD15.c3900 hB3.c152
  have c4015 := r4015 P hD16.c3939 hD14.c3801 hB48.c2191
  have c4016 := r4016 P hD16.c3939 hD14.c3801 hB48.c2199
  have c4026 := r4026 P hD16.c3960 c3992 hB50.c2292
  have c4027 := r4027 P hD16.c3960 c3992 hB51.c2308
  have c4028 := r4028 P hD16.c3960 hD14.c3804 hB51.c2310
  have c4029 := r4029 P hD16.c3960 hD14.c3804 hB51.c2323
  have c4030 := r4030 P hD16.c3960 hD15.c3874 hB35.c1584
  have c4031 := r4031 P hD16.c3960 hD15.c3874 hB35.c1618
  have c4032 := r4032 P hD16.c3960 hD15.c3874 hD12.c3640
  have c4034 := r4034 P c3984 hD14.c3804 hD14.c3801 hD13.c3798 hD13.c3797 hB1.c72
  have c4035 := r4035 P c3984 hD14.c3804 hD14.c3801 hD13.c3798 hD13.c3797 hB1.c78
  exact ⟨c3969, c3970, c3971, c3972, c3973, c3974, c3975, c3976, c3977, c3980, c3981, c3982, c3983, c3984, c3991, c3992, c4006, c4007, c4008, c4009, c4010, c4015, c4016, c4026, c4027, c4028, c4029, c4030, c4031, c4032, c4034, c4035⟩
end E827Upper.Ordinary.RUP
