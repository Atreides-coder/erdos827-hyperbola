module

public import Proof.E827UpperOrderGlobalRUPTypes

@[expose] public section

/-! Unit propagation, reconstructed from the LRAT hints. -/
namespace E827Upper.Ordinary.RUP
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option linter.unusedVariables false

private theorem r4036 (P : Nat → Prop)
    (c3984 : C3984 P)
    (c3804 : C3804 P)
    (c3801 : C3801 P)
    (c3798 : C3798 P)
    (c3797 : C3797 P)
    (c84 : C84 P)
    : C4036 P := by
  intro arg0
  have u0 : ¬ P 20 := fun opp => c3984 opp
  have u1 : ¬ P 0 := fun opp => c3804 opp
  have u2 : ¬ P 1 := fun opp => c3801 opp
  have u3 : ¬ P 4 := fun opp => c3798 opp
  have u4 : ¬ P 10 := fun opp => c3797 opp
  exact c84 arg0 u1 u2 u3 u4 u0

private theorem r4037 (P : Nat → Prop)
    (c3984 : C3984 P)
    (c3804 : C3804 P)
    (c3801 : C3801 P)
    (c3798 : C3798 P)
    (c3797 : C3797 P)
    (c90 : C90 P)
    : C4037 P := by
  intro arg0
  have u0 : ¬ P 20 := fun opp => c3984 opp
  have u1 : ¬ P 0 := fun opp => c3804 opp
  have u2 : ¬ P 1 := fun opp => c3801 opp
  have u3 : ¬ P 4 := fun opp => c3798 opp
  have u4 : ¬ P 10 := fun opp => c3797 opp
  exact c90 arg0 u1 u2 u3 u4 u0

private theorem r4038 (P : Nat → Prop)
    (c3984 : C3984 P)
    (c3804 : C3804 P)
    (c3801 : C3801 P)
    (c3798 : C3798 P)
    (c3797 : C3797 P)
    (c66 : C66 P)
    : C4038 P := by
  intro arg0
  have u0 : ¬ P 20 := fun opp => c3984 opp
  have u1 : ¬ P 0 := fun opp => c3804 opp
  have u2 : ¬ P 1 := fun opp => c3801 opp
  have u3 : ¬ P 4 := fun opp => c3798 opp
  have u4 : ¬ P 10 := fun opp => c3797 opp
  exact c66 arg0 u1 u2 u3 u4 u0

private theorem r4047 (P : Nat → Prop)
    (c3991 : C3991 P)
    (c5 : C5 P)
    : C4047 P := by
  intro arg0
  have u0 : ¬ P 3 := fun opp => c3991 opp
  exact c5 arg0 u0

private theorem r4055 (P : Nat → Prop)
    (c3991 : C3991 P)
    (c3899 : C3899 P)
    (c2125 : C2125 P)
    : C4055 P := by
  intro arg0
  have u0 : ¬ P 3 := fun opp => c3991 opp
  have u1 : ¬ P 8 := fun opp => c3899 opp
  exact c2125 arg0 u0 u1

private theorem r4056 (P : Nat → Prop)
    (c3991 : C3991 P)
    (c3899 : C3899 P)
    (c2141 : C2141 P)
    : C4056 P := by
  intro arg0
  have u0 : ¬ P 3 := fun opp => c3991 opp
  have u1 : ¬ P 8 := fun opp => c3899 opp
  exact c2141 arg0 u0 u1

private theorem r4057 (P : Nat → Prop)
    (c3991 : C3991 P)
    (c3873 : C3873 P)
    (c2081 : C2081 P)
    : C4057 P := by
  intro arg0
  have u0 : ¬ P 3 := fun opp => c3991 opp
  have u1 : ¬ P 14 := fun opp => c3873 opp
  exact c2081 arg0 u0 u1

private theorem r4058 (P : Nat → Prop)
    (c3991 : C3991 P)
    (c3873 : C3873 P)
    (c2113 : C2113 P)
    : C4058 P := by
  intro arg0
  have u0 : ¬ P 3 := fun opp => c3991 opp
  have u1 : ¬ P 14 := fun opp => c3873 opp
  exact c2113 arg0 u0 u1

private theorem r4059 (P : Nat → Prop)
    (c3991 : C3991 P)
    (c3899 : C3899 P)
    (c3801 : C3801 P)
    (c3865 : C3865 P)
    (c3873 : C3873 P)
    (c190 : C190 P)
    : C4059 P := by
  intro arg0
  have u0 : ¬ P 3 := fun opp => c3991 opp
  have u1 : ¬ P 8 := fun opp => c3899 opp
  have u2 : ¬ P 1 := fun opp => c3801 opp
  have u3 : ¬ P 24 := fun opp => c3865 opp
  have u4 : ¬ P 14 := fun opp => c3873 opp
  exact c190 arg0 u2 u0 u1 u4 u3

private theorem r4060 (P : Nat → Prop)
    (c3991 : C3991 P)
    (c3873 : C3873 P)
    (c3865 : C3865 P)
    (c3899 : C3899 P)
    (c3801 : C3801 P)
    (c196 : C196 P)
    : C4060 P := by
  intro arg0
  have u0 : ¬ P 3 := fun opp => c3991 opp
  have u1 : ¬ P 14 := fun opp => c3873 opp
  have u2 : ¬ P 24 := fun opp => c3865 opp
  have u3 : ¬ P 8 := fun opp => c3899 opp
  have u4 : ¬ P 1 := fun opp => c3801 opp
  exact c196 arg0 u4 u0 u3 u1 u2

private theorem r4061 (P : Nat → Prop)
    (c3991 : C3991 P)
    (c3873 : C3873 P)
    (c3865 : C3865 P)
    (c3899 : C3899 P)
    (c3801 : C3801 P)
    (c202 : C202 P)
    : C4061 P := by
  intro arg0
  have u0 : ¬ P 3 := fun opp => c3991 opp
  have u1 : ¬ P 14 := fun opp => c3873 opp
  have u2 : ¬ P 24 := fun opp => c3865 opp
  have u3 : ¬ P 8 := fun opp => c3899 opp
  have u4 : ¬ P 1 := fun opp => c3801 opp
  exact c202 arg0 u4 u0 u3 u1 u2

private theorem r4062 (P : Nat → Prop)
    (c3991 : C3991 P)
    (c3873 : C3873 P)
    (c3865 : C3865 P)
    (c3899 : C3899 P)
    (c3801 : C3801 P)
    (c208 : C208 P)
    : C4062 P := by
  intro arg0
  have u0 : ¬ P 3 := fun opp => c3991 opp
  have u1 : ¬ P 14 := fun opp => c3873 opp
  have u2 : ¬ P 24 := fun opp => c3865 opp
  have u3 : ¬ P 8 := fun opp => c3899 opp
  have u4 : ¬ P 1 := fun opp => c3801 opp
  exact c208 arg0 u4 u0 u3 u1 u2

private theorem r4063 (P : Nat → Prop)
    (c3991 : C3991 P)
    (c3873 : C3873 P)
    (c3865 : C3865 P)
    (c3899 : C3899 P)
    (c3801 : C3801 P)
    (c214 : C214 P)
    : C4063 P := by
  intro arg0
  have u0 : ¬ P 3 := fun opp => c3991 opp
  have u1 : ¬ P 14 := fun opp => c3873 opp
  have u2 : ¬ P 24 := fun opp => c3865 opp
  have u3 : ¬ P 8 := fun opp => c3899 opp
  have u4 : ¬ P 1 := fun opp => c3801 opp
  exact c214 arg0 u4 u0 u3 u1 u2

private theorem r4068 (P : Nat → Prop)
    (c3992 : C3992 P)
    (c4047 : C4047 P)
    (c2331 : C2331 P)
    : C4068 P := by
  intro arg0
  have u0 : ¬ P 5 := fun opp => c3992 opp
  have u1 : ¬ P 2 := fun opp => c4047 opp
  exact c2331 arg0 u1 u0

private theorem r4069 (P : Nat → Prop)
    (c3992 : C3992 P)
    (c4047 : C4047 P)
    (c2347 : C2347 P)
    : C4069 P := by
  intro arg0
  have u0 : ¬ P 5 := fun opp => c3992 opp
  have u1 : ¬ P 2 := fun opp => c4047 opp
  exact c2347 arg0 u1 u0

private theorem r4070 (P : Nat → Prop)
    (c3992 : C3992 P)
    (c3804 : C3804 P)
    (c2333 : C2333 P)
    : C4070 P := by
  intro arg0
  have u0 : ¬ P 5 := fun opp => c3992 opp
  have u1 : ¬ P 0 := fun opp => c3804 opp
  exact c2333 arg0 u1 u0

private theorem r4071 (P : Nat → Prop)
    (c3992 : C3992 P)
    (c3804 : C3804 P)
    (c2349 : C2349 P)
    : C4071 P := by
  intro arg0
  have u0 : ¬ P 5 := fun opp => c3992 opp
  have u1 : ¬ P 0 := fun opp => c3804 opp
  exact c2349 arg0 u1 u0

private theorem r4072 (P : Nat → Prop)
    (c3992 : C3992 P)
    (c3798 : C3798 P)
    (c3866 : C3866 P)
    (c3939 : C3939 P)
    (c3874 : C3874 P)
    (c258 : C258 P)
    : C4072 P := by
  intro arg0
  have u0 : ¬ P 5 := fun opp => c3992 opp
  have u1 : ¬ P 4 := fun opp => c3798 opp
  have u2 : ¬ P 26 := fun opp => c3866 opp
  have u3 : ¬ P 7 := fun opp => c3939 opp
  have u4 : ¬ P 16 := fun opp => c3874 opp
  exact c258 arg0 u1 u0 u3 u4 u2

private theorem r4073 (P : Nat → Prop)
    (c3992 : C3992 P)
    (c3798 : C3798 P)
    (c3866 : C3866 P)
    (c3939 : C3939 P)
    (c3874 : C3874 P)
    (c264 : C264 P)
    : C4073 P := by
  intro arg0
  have u0 : ¬ P 5 := fun opp => c3992 opp
  have u1 : ¬ P 4 := fun opp => c3798 opp
  have u2 : ¬ P 26 := fun opp => c3866 opp
  have u3 : ¬ P 7 := fun opp => c3939 opp
  have u4 : ¬ P 16 := fun opp => c3874 opp
  exact c264 arg0 u1 u0 u3 u4 u2

private theorem r4074 (P : Nat → Prop)
    (c3992 : C3992 P)
    (c3798 : C3798 P)
    (c3866 : C3866 P)
    (c3939 : C3939 P)
    (c3874 : C3874 P)
    (c270 : C270 P)
    : C4074 P := by
  intro arg0
  have u0 : ¬ P 5 := fun opp => c3992 opp
  have u1 : ¬ P 4 := fun opp => c3798 opp
  have u2 : ¬ P 26 := fun opp => c3866 opp
  have u3 : ¬ P 7 := fun opp => c3939 opp
  have u4 : ¬ P 16 := fun opp => c3874 opp
  exact c270 arg0 u1 u0 u3 u4 u2

private theorem r4075 (P : Nat → Prop)
    (c3992 : C3992 P)
    (c3798 : C3798 P)
    (c3866 : C3866 P)
    (c3939 : C3939 P)
    (c3874 : C3874 P)
    (c276 : C276 P)
    : C4075 P := by
  intro arg0
  have u0 : ¬ P 5 := fun opp => c3992 opp
  have u1 : ¬ P 4 := fun opp => c3798 opp
  have u2 : ¬ P 26 := fun opp => c3866 opp
  have u3 : ¬ P 7 := fun opp => c3939 opp
  have u4 : ¬ P 16 := fun opp => c3874 opp
  exact c276 arg0 u1 u0 u3 u4 u2

private theorem r4076 (P : Nat → Prop)
    (c3992 : C3992 P)
    (c3798 : C3798 P)
    (c3866 : C3866 P)
    (c3939 : C3939 P)
    (c3874 : C3874 P)
    (c252 : C252 P)
    : C4076 P := by
  intro arg0
  have u0 : ¬ P 5 := fun opp => c3992 opp
  have u1 : ¬ P 4 := fun opp => c3798 opp
  have u2 : ¬ P 26 := fun opp => c3866 opp
  have u3 : ¬ P 7 := fun opp => c3939 opp
  have u4 : ¬ P 16 := fun opp => c3874 opp
  exact c252 arg0 u1 u0 u3 u4 u2

private theorem r4079 (P : Nat → Prop)
    (c4047 : C4047 P)
    (c3939 : C3939 P)
    (c2190 : C2190 P)
    : C4079 P := by
  intro arg0
  have u0 : ¬ P 2 := fun opp => c4047 opp
  have u1 : ¬ P 7 := fun opp => c3939 opp
  exact c2190 arg0 u0 u1

private theorem r4080 (P : Nat → Prop)
    (c4047 : C4047 P)
    (c3939 : C3939 P)
    (c2198 : C2198 P)
    : C4080 P := by
  intro arg0
  have u0 : ¬ P 2 := fun opp => c4047 opp
  have u1 : ¬ P 7 := fun opp => c3939 opp
  exact c2198 arg0 u0 u1

private theorem r4081 (P : Nat → Prop)
    (c4047 : C4047 P)
    (c3801 : C3801 P)
    (c3890 : C3890 P)
    (c3939 : C3939 P)
    (c3901 : C3901 P)
    (c165 : C165 P)
    : C4081 P := by
  intro arg0
  have u0 : ¬ P 2 := fun opp => c4047 opp
  have u1 : ¬ P 1 := fun opp => c3801 opp
  have u2 : ¬ P 23 := fun opp => c3890 opp
  have u3 : ¬ P 7 := fun opp => c3939 opp
  have u4 : ¬ P 13 := fun opp => c3901 opp
  exact c165 arg0 u1 u0 u3 u4 u2

private theorem r4082 (P : Nat → Prop)
    (c4047 : C4047 P)
    (c3801 : C3801 P)
    (c3890 : C3890 P)
    (c3939 : C3939 P)
    (c3901 : C3901 P)
    (c171 : C171 P)
    : C4082 P := by
  intro arg0
  have u0 : ¬ P 2 := fun opp => c4047 opp
  have u1 : ¬ P 1 := fun opp => c3801 opp
  have u2 : ¬ P 23 := fun opp => c3890 opp
  have u3 : ¬ P 7 := fun opp => c3939 opp
  have u4 : ¬ P 13 := fun opp => c3901 opp
  exact c171 arg0 u1 u0 u3 u4 u2

private theorem r4083 (P : Nat → Prop)
    (c4047 : C4047 P)
    (c3801 : C3801 P)
    (c3890 : C3890 P)
    (c3939 : C3939 P)
    (c3901 : C3901 P)
    (c177 : C177 P)
    : C4083 P := by
  intro arg0
  have u0 : ¬ P 2 := fun opp => c4047 opp
  have u1 : ¬ P 1 := fun opp => c3801 opp
  have u2 : ¬ P 23 := fun opp => c3890 opp
  have u3 : ¬ P 7 := fun opp => c3939 opp
  have u4 : ¬ P 13 := fun opp => c3901 opp
  exact c177 arg0 u1 u0 u3 u4 u2

private theorem r4084 (P : Nat → Prop)
    (c4047 : C4047 P)
    (c3801 : C3801 P)
    (c3890 : C3890 P)
    (c3939 : C3939 P)
    (c3901 : C3901 P)
    (c183 : C183 P)
    : C4084 P := by
  intro arg0
  have u0 : ¬ P 2 := fun opp => c4047 opp
  have u1 : ¬ P 1 := fun opp => c3801 opp
  have u2 : ¬ P 23 := fun opp => c3890 opp
  have u3 : ¬ P 7 := fun opp => c3939 opp
  have u4 : ¬ P 13 := fun opp => c3901 opp
  exact c183 arg0 u1 u0 u3 u4 u2

private theorem r4085 (P : Nat → Prop)
    (c4047 : C4047 P)
    (c3801 : C3801 P)
    (c3890 : C3890 P)
    (c3939 : C3939 P)
    (c3901 : C3901 P)
    (c170 : C170 P)
    : C4085 P := by
  intro arg0
  have u0 : ¬ P 2 := fun opp => c4047 opp
  have u1 : ¬ P 1 := fun opp => c3801 opp
  have u2 : ¬ P 23 := fun opp => c3890 opp
  have u3 : ¬ P 7 := fun opp => c3939 opp
  have u4 : ¬ P 13 := fun opp => c3901 opp
  exact c170 arg0 u1 u0 u3 u4 u2

private theorem r4086 (P : Nat → Prop)
    (c4047 : C4047 P)
    (c3801 : C3801 P)
    (c3890 : C3890 P)
    (c3939 : C3939 P)
    (c3901 : C3901 P)
    (c180 : C180 P)
    : C4086 P := by
  intro arg0
  have u0 : ¬ P 2 := fun opp => c4047 opp
  have u1 : ¬ P 1 := fun opp => c3801 opp
  have u2 : ¬ P 23 := fun opp => c3890 opp
  have u3 : ¬ P 7 := fun opp => c3939 opp
  have u4 : ¬ P 13 := fun opp => c3901 opp
  exact c180 arg0 u1 u0 u3 u4 u2

private theorem r4087 (P : Nat → Prop)
    (c4047 : C4047 P)
    (c3801 : C3801 P)
    (c3890 : C3890 P)
    (c3939 : C3939 P)
    (c3901 : C3901 P)
    (c159 : C159 P)
    : C4087 P := by
  intro arg0
  have u0 : ¬ P 2 := fun opp => c4047 opp
  have u1 : ¬ P 1 := fun opp => c3801 opp
  have u2 : ¬ P 23 := fun opp => c3890 opp
  have u3 : ¬ P 7 := fun opp => c3939 opp
  have u4 : ¬ P 13 := fun opp => c3901 opp
  exact c159 arg0 u1 u0 u3 u4 u2

private theorem r4088 (P : Nat → Prop)
    (c4047 : C4047 P)
    (c3804 : C3804 P)
    (c3926 : C3926 P)
    (c3992 : C3992 P)
    (c3960 : C3960 P)
    (c97 : C97 P)
    : C4088 P := by
  intro arg0
  have u0 : ¬ P 2 := fun opp => c4047 opp
  have u1 : ¬ P 0 := fun opp => c3804 opp
  have u2 : ¬ P 21 := fun opp => c3926 opp
  have u3 : ¬ P 5 := fun opp => c3992 opp
  have u4 : ¬ P 11 := fun opp => c3960 opp
  exact c97 arg0 u1 u0 u3 u4 u2

theorem deriveD18 (P : Nat → Prop)
    (hB0 : B0 P)
    (hB1 : B1 P)
    (hB2 : B2 P)
    (hB3 : B3 P)
    (hB4 : B4 P)
    (hB46 : B46 P)
    (hB47 : B47 P)
    (hB48 : B48 P)
    (hB5 : B5 P)
    (hB51 : B51 P)
    (hB52 : B52 P)
    (hB6 : B6 P)
    (hD13 : D13 P)
    (hD14 : D14 P)
    (hD15 : D15 P)
    (hD16 : D16 P)
    (hD17 : D17 P)
    : D18 P := by
  have c4036 := r4036 P hD17.c3984 hD14.c3804 hD14.c3801 hD13.c3798 hD13.c3797 hB1.c84
  have c4037 := r4037 P hD17.c3984 hD14.c3804 hD14.c3801 hD13.c3798 hD13.c3797 hB1.c90
  have c4038 := r4038 P hD17.c3984 hD14.c3804 hD14.c3801 hD13.c3798 hD13.c3797 hB1.c66
  have c4047 := r4047 P hD17.c3991 hB0.c5
  have c4055 := r4055 P hD17.c3991 hD15.c3899 hB47.c2125
  have c4056 := r4056 P hD17.c3991 hD15.c3899 hB47.c2141
  have c4057 := r4057 P hD17.c3991 hD15.c3873 hB46.c2081
  have c4058 := r4058 P hD17.c3991 hD15.c3873 hB46.c2113
  have c4059 := r4059 P hD17.c3991 hD15.c3899 hD14.c3801 hD15.c3865 hD15.c3873 hB4.c190
  have c4060 := r4060 P hD17.c3991 hD15.c3873 hD15.c3865 hD15.c3899 hD14.c3801 hB4.c196
  have c4061 := r4061 P hD17.c3991 hD15.c3873 hD15.c3865 hD15.c3899 hD14.c3801 hB4.c202
  have c4062 := r4062 P hD17.c3991 hD15.c3873 hD15.c3865 hD15.c3899 hD14.c3801 hB4.c208
  have c4063 := r4063 P hD17.c3991 hD15.c3873 hD15.c3865 hD15.c3899 hD14.c3801 hB4.c214
  have c4068 := r4068 P hD17.c3992 c4047 hB51.c2331
  have c4069 := r4069 P hD17.c3992 c4047 hB52.c2347
  have c4070 := r4070 P hD17.c3992 hD14.c3804 hB51.c2333
  have c4071 := r4071 P hD17.c3992 hD14.c3804 hB52.c2349
  have c4072 := r4072 P hD17.c3992 hD13.c3798 hD15.c3866 hD16.c3939 hD15.c3874 hB5.c258
  have c4073 := r4073 P hD17.c3992 hD13.c3798 hD15.c3866 hD16.c3939 hD15.c3874 hB5.c264
  have c4074 := r4074 P hD17.c3992 hD13.c3798 hD15.c3866 hD16.c3939 hD15.c3874 hB5.c270
  have c4075 := r4075 P hD17.c3992 hD13.c3798 hD15.c3866 hD16.c3939 hD15.c3874 hB6.c276
  have c4076 := r4076 P hD17.c3992 hD13.c3798 hD15.c3866 hD16.c3939 hD15.c3874 hB5.c252
  have c4079 := r4079 P c4047 hD16.c3939 hB48.c2190
  have c4080 := r4080 P c4047 hD16.c3939 hB48.c2198
  have c4081 := r4081 P c4047 hD14.c3801 hD15.c3890 hD16.c3939 hD15.c3901 hB3.c165
  have c4082 := r4082 P c4047 hD14.c3801 hD15.c3890 hD16.c3939 hD15.c3901 hB3.c171
  have c4083 := r4083 P c4047 hD14.c3801 hD15.c3890 hD16.c3939 hD15.c3901 hB3.c177
  have c4084 := r4084 P c4047 hD14.c3801 hD15.c3890 hD16.c3939 hD15.c3901 hB4.c183
  have c4085 := r4085 P c4047 hD14.c3801 hD15.c3890 hD16.c3939 hD15.c3901 hB3.c170
  have c4086 := r4086 P c4047 hD14.c3801 hD15.c3890 hD16.c3939 hD15.c3901 hB3.c180
  have c4087 := r4087 P c4047 hD14.c3801 hD15.c3890 hD16.c3939 hD15.c3901 hB3.c159
  have c4088 := r4088 P c4047 hD14.c3804 hD16.c3926 hD17.c3992 hD16.c3960 hB2.c97
  exact ⟨c4036, c4037, c4038, c4047, c4055, c4056, c4057, c4058, c4059, c4060, c4061, c4062, c4063, c4068, c4069, c4070, c4071, c4072, c4073, c4074, c4075, c4076, c4079, c4080, c4081, c4082, c4083, c4084, c4085, c4086, c4087, c4088⟩
end E827Upper.Ordinary.RUP
