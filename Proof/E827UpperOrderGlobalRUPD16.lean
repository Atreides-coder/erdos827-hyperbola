module

public import Proof.E827UpperOrderGlobalRUPTypes

@[expose] public section

/-! Unit propagation, reconstructed from the LRAT hints. -/
namespace E827Upper.Ordinary.RUP
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option linter.unusedVariables false

private theorem r3904 (P : Nat → Prop)
    (c3873 : C3873 P)
    (c3448 : C3448 P)
    : C3904 P := by
  intro arg0
  have u0 : ¬ P 14 := fun opp => c3873 opp
  exact c3448 arg0 u0

private theorem r3905 (P : Nat → Prop)
    (c3873 : C3873 P)
    (c3452 : C3452 P)
    : C3905 P := by
  intro arg0
  have u0 : ¬ P 14 := fun opp => c3873 opp
  exact c3452 arg0 u0

private theorem r3906 (P : Nat → Prop)
    (c3873 : C3873 P)
    (c3437 : C3437 P)
    : C3906 P := by
  intro arg0
  have u0 : ¬ P 14 := fun opp => c3873 opp
  exact c3437 arg0 u0

private theorem r3907 (P : Nat → Prop)
    (c3873 : C3873 P)
    (c3899 : C3899 P)
    (c2075 : C2075 P)
    : C3907 P := by
  intro arg0
  have u0 : ¬ P 14 := fun opp => c3873 opp
  have u1 : ¬ P 8 := fun opp => c3899 opp
  exact c2075 arg0 u1 u0

private theorem r3908 (P : Nat → Prop)
    (c3873 : C3873 P)
    (c3899 : C3899 P)
    (c2095 : C2095 P)
    : C3908 P := by
  intro arg0
  have u0 : ¬ P 14 := fun opp => c3873 opp
  have u1 : ¬ P 8 := fun opp => c3899 opp
  exact c2095 arg0 u1 u0

private theorem r3909 (P : Nat → Prop)
    (c3873 : C3873 P)
    (c3900 : C3900 P)
    (c1541 : C1541 P)
    : C3909 P := by
  intro arg0
  have u0 : ¬ P 14 := fun opp => c3873 opp
  have u1 : ¬ P 12 := fun opp => c3900 opp
  exact c1541 arg0 u1 u0

private theorem r3910 (P : Nat → Prop)
    (c3873 : C3873 P)
    (c3900 : C3900 P)
    (c1564 : C1564 P)
    : C3910 P := by
  intro arg0
  have u0 : ¬ P 14 := fun opp => c3873 opp
  have u1 : ¬ P 12 := fun opp => c3900 opp
  exact c1564 arg0 u1 u0

private theorem r3911 (P : Nat → Prop)
    (c3873 : C3873 P)
    (c3801 : C3801 P)
    (c2100 : C2100 P)
    : C3911 P := by
  intro arg0
  have u0 : ¬ P 14 := fun opp => c3873 opp
  have u1 : ¬ P 1 := fun opp => c3801 opp
  exact c2100 arg0 u1 u0

private theorem r3912 (P : Nat → Prop)
    (c3873 : C3873 P)
    (c3801 : C3801 P)
    (c2117 : C2117 P)
    : C3912 P := by
  intro arg0
  have u0 : ¬ P 14 := fun opp => c3873 opp
  have u1 : ¬ P 1 := fun opp => c3801 opp
  exact c2117 arg0 u1 u0

private theorem r3913 (P : Nat → Prop)
    (c3873 : C3873 P)
    (c3797 : C3797 P)
    (c1543 : C1543 P)
    : C3913 P := by
  intro arg0
  have u0 : ¬ P 14 := fun opp => c3873 opp
  have u1 : ¬ P 10 := fun opp => c3797 opp
  exact c1543 arg0 u1 u0

private theorem r3914 (P : Nat → Prop)
    (c3873 : C3873 P)
    (c3797 : C3797 P)
    (c1566 : C1566 P)
    : C3914 P := by
  intro arg0
  have u0 : ¬ P 14 := fun opp => c3873 opp
  have u1 : ¬ P 10 := fun opp => c3797 opp
  exact c1566 arg0 u1 u0

private theorem r3915 (P : Nat → Prop)
    (c3874 : C3874 P)
    (c3411 : C3411 P)
    : C3915 P := by
  intro arg0
  have u0 : ¬ P 16 := fun opp => c3874 opp
  exact c3411 arg0 u0

private theorem r3916 (P : Nat → Prop)
    (c3874 : C3874 P)
    (c3413 : C3413 P)
    : C3916 P := by
  intro arg0
  have u0 : ¬ P 16 := fun opp => c3874 opp
  exact c3413 arg0 u0

private theorem r3917 (P : Nat → Prop)
    (c3874 : C3874 P)
    (c3414 : C3414 P)
    : C3917 P := by
  intro arg0
  have u0 : ¬ P 16 := fun opp => c3874 opp
  exact c3414 arg0 u0

private theorem r3918 (P : Nat → Prop)
    (c3874 : C3874 P)
    (c3430 : C3430 P)
    : C3918 P := by
  intro arg0
  have u0 : ¬ P 16 := fun opp => c3874 opp
  exact c3430 arg0 u0

private theorem r3919 (P : Nat → Prop)
    (c3874 : C3874 P)
    (c3431 : C3431 P)
    : C3919 P := by
  intro arg0
  have u0 : ¬ P 16 := fun opp => c3874 opp
  exact c3431 arg0 u0

private theorem r3920 (P : Nat → Prop)
    (c3874 : C3874 P)
    (c3901 : C3901 P)
    (c1582 : C1582 P)
    : C3920 P := by
  intro arg0
  have u0 : ¬ P 16 := fun opp => c3874 opp
  have u1 : ¬ P 13 := fun opp => c3901 opp
  exact c1582 arg0 u1 u0

private theorem r3921 (P : Nat → Prop)
    (c3874 : C3874 P)
    (c3901 : C3901 P)
    (c1598 : C1598 P)
    : C3921 P := by
  intro arg0
  have u0 : ¬ P 16 := fun opp => c3874 opp
  have u1 : ¬ P 13 := fun opp => c3901 opp
  exact c1598 arg0 u1 u0

private theorem r3924 (P : Nat → Prop)
    (c3874 : C3874 P)
    (c3797 : C3797 P)
    (c1600 : C1600 P)
    : C3924 P := by
  intro arg0
  have u0 : ¬ P 16 := fun opp => c3874 opp
  have u1 : ¬ P 10 := fun opp => c3797 opp
  exact c1600 arg0 u1 u0

private theorem r3925 (P : Nat → Prop)
    (c3874 : C3874 P)
    (c3797 : C3797 P)
    (c1620 : C1620 P)
    : C3925 P := by
  intro arg0
  have u0 : ¬ P 16 := fun opp => c3874 opp
  have u1 : ¬ P 10 := fun opp => c3797 opp
  exact c1620 arg0 u1 u0

private theorem r3926 (P : Nat → Prop)
    (c3889 : C3889 P)
    (c43 : C43 P)
    : C3926 P := by
  intro arg0
  have u0 : ¬ P 22 := fun opp => c3889 opp
  exact c43 arg0 u0

private theorem r3930 (P : Nat → Prop)
    (c3889 : C3889 P)
    (c3863 : C3863 P)
    (c3703 : C3703 P)
    : C3930 P := by
  intro arg0
  have u0 : ¬ P 22 := fun opp => c3889 opp
  have u1 : ¬ P 27 := fun opp => c3863 opp
  exact c3703 arg0 u0 u1

private theorem r3938 (P : Nat → Prop)
    (c3899 : C3899 P)
    (c13 : C13 P)
    : C3938 P := by
  intro arg0
  have u0 : ¬ P 8 := fun opp => c3899 opp
  exact c13 arg0 u0

private theorem r3939 (P : Nat → Prop)
    (c3899 : C3899 P)
    (c15 : C15 P)
    : C3939 P := by
  intro arg0
  have u0 : ¬ P 8 := fun opp => c3899 opp
  exact c15 arg0 u0

private theorem r3949 (P : Nat → Prop)
    (c3899 : C3899 P)
    (c3801 : C3801 P)
    (c2127 : C2127 P)
    : C3949 P := by
  intro arg0
  have u0 : ¬ P 8 := fun opp => c3899 opp
  have u1 : ¬ P 1 := fun opp => c3801 opp
  exact c2127 arg0 u1 u0

private theorem r3950 (P : Nat → Prop)
    (c3899 : C3899 P)
    (c3801 : C3801 P)
    (c2143 : C2143 P)
    : C3950 P := by
  intro arg0
  have u0 : ¬ P 8 := fun opp => c3899 opp
  have u1 : ¬ P 1 := fun opp => c3801 opp
  exact c2143 arg0 u1 u0

private theorem r3953 (P : Nat → Prop)
    (c3899 : C3899 P)
    (c3938 : C3938 P)
    (c3798 : C3798 P)
    (c3863 : C3863 P)
    (c3864 : C3864 P)
    (c289 : C289 P)
    : C3953 P := by
  intro arg0
  have u0 : ¬ P 8 := fun opp => c3899 opp
  have u1 : ¬ P 6 := fun opp => c3938 opp
  have u2 : ¬ P 4 := fun opp => c3798 opp
  have u3 : ¬ P 27 := fun opp => c3863 opp
  have u4 : ¬ P 17 := fun opp => c3864 opp
  exact c289 arg0 u2 u1 u0 u4 u3

private theorem r3954 (P : Nat → Prop)
    (c3899 : C3899 P)
    (c3938 : C3938 P)
    (c3798 : C3798 P)
    (c3863 : C3863 P)
    (c3864 : C3864 P)
    (c295 : C295 P)
    : C3954 P := by
  intro arg0
  have u0 : ¬ P 8 := fun opp => c3899 opp
  have u1 : ¬ P 6 := fun opp => c3938 opp
  have u2 : ¬ P 4 := fun opp => c3798 opp
  have u3 : ¬ P 27 := fun opp => c3863 opp
  have u4 : ¬ P 17 := fun opp => c3864 opp
  exact c295 arg0 u2 u1 u0 u4 u3

private theorem r3955 (P : Nat → Prop)
    (c3899 : C3899 P)
    (c3938 : C3938 P)
    (c3798 : C3798 P)
    (c3863 : C3863 P)
    (c3864 : C3864 P)
    (c301 : C301 P)
    : C3955 P := by
  intro arg0
  have u0 : ¬ P 8 := fun opp => c3899 opp
  have u1 : ¬ P 6 := fun opp => c3938 opp
  have u2 : ¬ P 4 := fun opp => c3798 opp
  have u3 : ¬ P 27 := fun opp => c3863 opp
  have u4 : ¬ P 17 := fun opp => c3864 opp
  exact c301 arg0 u2 u1 u0 u4 u3

private theorem r3956 (P : Nat → Prop)
    (c3899 : C3899 P)
    (c3938 : C3938 P)
    (c3798 : C3798 P)
    (c3863 : C3863 P)
    (c3864 : C3864 P)
    (c307 : C307 P)
    : C3956 P := by
  intro arg0
  have u0 : ¬ P 8 := fun opp => c3899 opp
  have u1 : ¬ P 6 := fun opp => c3938 opp
  have u2 : ¬ P 4 := fun opp => c3798 opp
  have u3 : ¬ P 27 := fun opp => c3863 opp
  have u4 : ¬ P 17 := fun opp => c3864 opp
  exact c307 arg0 u2 u1 u0 u4 u3

private theorem r3957 (P : Nat → Prop)
    (c3899 : C3899 P)
    (c3938 : C3938 P)
    (c3798 : C3798 P)
    (c3863 : C3863 P)
    (c3864 : C3864 P)
    (c283 : C283 P)
    : C3957 P := by
  intro arg0
  have u0 : ¬ P 8 := fun opp => c3899 opp
  have u1 : ¬ P 6 := fun opp => c3938 opp
  have u2 : ¬ P 4 := fun opp => c3798 opp
  have u3 : ¬ P 27 := fun opp => c3863 opp
  have u4 : ¬ P 17 := fun opp => c3864 opp
  exact c283 arg0 u2 u1 u0 u4 u3

private theorem r3960 (P : Nat → Prop)
    (c3900 : C3900 P)
    (c23 : C23 P)
    : C3960 P := by
  intro arg0
  have u0 : ¬ P 12 := fun opp => c3900 opp
  exact c23 arg0 u0

theorem deriveD16 (P : Nat → Prop)
    (hB0 : B0 P)
    (hB34 : B34 P)
    (hB35 : B35 P)
    (hB46 : B46 P)
    (hB47 : B47 P)
    (hB6 : B6 P)
    (hD10 : D10 P)
    (hD11 : D11 P)
    (hD12 : D12 P)
    (hD13 : D13 P)
    (hD14 : D14 P)
    (hD15 : D15 P)
    : D16 P := by
  have c3904 := r3904 P hD15.c3873 hD11.c3448
  have c3905 := r3905 P hD15.c3873 hD11.c3452
  have c3906 := r3906 P hD15.c3873 hD10.c3437
  have c3907 := r3907 P hD15.c3873 hD15.c3899 hB46.c2075
  have c3908 := r3908 P hD15.c3873 hD15.c3899 hB46.c2095
  have c3909 := r3909 P hD15.c3873 hD15.c3900 hB34.c1541
  have c3910 := r3910 P hD15.c3873 hD15.c3900 hB34.c1564
  have c3911 := r3911 P hD15.c3873 hD14.c3801 hB46.c2100
  have c3912 := r3912 P hD15.c3873 hD14.c3801 hB47.c2117
  have c3913 := r3913 P hD15.c3873 hD13.c3797 hB34.c1543
  have c3914 := r3914 P hD15.c3873 hD13.c3797 hB34.c1566
  have c3915 := r3915 P hD15.c3874 hD10.c3411
  have c3916 := r3916 P hD15.c3874 hD10.c3413
  have c3917 := r3917 P hD15.c3874 hD10.c3414
  have c3918 := r3918 P hD15.c3874 hD10.c3430
  have c3919 := r3919 P hD15.c3874 hD10.c3431
  have c3920 := r3920 P hD15.c3874 hD15.c3901 hB35.c1582
  have c3921 := r3921 P hD15.c3874 hD15.c3901 hB35.c1598
  have c3924 := r3924 P hD15.c3874 hD13.c3797 hB35.c1600
  have c3925 := r3925 P hD15.c3874 hD13.c3797 hB35.c1620
  have c3926 := r3926 P hD15.c3889 hB0.c43
  have c3930 := r3930 P hD15.c3889 hD15.c3863 hD12.c3703
  have c3938 := r3938 P hD15.c3899 hB0.c13
  have c3939 := r3939 P hD15.c3899 hB0.c15
  have c3949 := r3949 P hD15.c3899 hD14.c3801 hB47.c2127
  have c3950 := r3950 P hD15.c3899 hD14.c3801 hB47.c2143
  have c3953 := r3953 P hD15.c3899 c3938 hD13.c3798 hD15.c3863 hD15.c3864 hB6.c289
  have c3954 := r3954 P hD15.c3899 c3938 hD13.c3798 hD15.c3863 hD15.c3864 hB6.c295
  have c3955 := r3955 P hD15.c3899 c3938 hD13.c3798 hD15.c3863 hD15.c3864 hB6.c301
  have c3956 := r3956 P hD15.c3899 c3938 hD13.c3798 hD15.c3863 hD15.c3864 hB6.c307
  have c3957 := r3957 P hD15.c3899 c3938 hD13.c3798 hD15.c3863 hD15.c3864 hB6.c283
  have c3960 := r3960 P hD15.c3900 hB0.c23
  exact ⟨c3904, c3905, c3906, c3907, c3908, c3909, c3910, c3911, c3912, c3913, c3914, c3915, c3916, c3917, c3918, c3919, c3920, c3921, c3924, c3925, c3926, c3930, c3938, c3939, c3949, c3950, c3953, c3954, c3955, c3956, c3957, c3960⟩
end E827Upper.Ordinary.RUP
