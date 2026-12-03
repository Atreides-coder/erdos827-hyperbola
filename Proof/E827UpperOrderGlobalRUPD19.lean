module

public import Proof.E827UpperOrderGlobalRUPTypes

@[expose] public section

/-! Unit propagation, reconstructed from the LRAT hints. -/
namespace E827Upper.Ordinary.RUP
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option linter.unusedVariables false

private theorem r4089 (P : Nat → Prop)
    (c4047 : C4047 P)
    (c3804 : C3804 P)
    (c3926 : C3926 P)
    (c3992 : C3992 P)
    (c3960 : C3960 P)
    (c121 : C121 P)
    : C4089 P := by
  intro arg0
  have u0 : ¬ P 2 := fun opp => c4047 opp
  have u1 : ¬ P 0 := fun opp => c3804 opp
  have u2 : ¬ P 21 := fun opp => c3926 opp
  have u3 : ¬ P 5 := fun opp => c3992 opp
  have u4 : ¬ P 11 := fun opp => c3960 opp
  exact c121 arg0 u1 u0 u3 u4 u2

private theorem r4090 (P : Nat → Prop)
    (c4047 : C4047 P)
    (c3804 : C3804 P)
    (c3926 : C3926 P)
    (c3992 : C3992 P)
    (c3960 : C3960 P)
    (c108 : C108 P)
    : C4090 P := by
  intro arg0
  have u0 : ¬ P 2 := fun opp => c4047 opp
  have u1 : ¬ P 0 := fun opp => c3804 opp
  have u2 : ¬ P 21 := fun opp => c3926 opp
  have u3 : ¬ P 5 := fun opp => c3992 opp
  have u4 : ¬ P 11 := fun opp => c3960 opp
  exact c108 arg0 u1 u0 u3 u4 u2

private theorem r4091 (P : Nat → Prop)
    (c4047 : C4047 P)
    (c3804 : C3804 P)
    (c3926 : C3926 P)
    (c3992 : C3992 P)
    (c3960 : C3960 P)
    (c118 : C118 P)
    : C4091 P := by
  intro arg0
  have u0 : ¬ P 2 := fun opp => c4047 opp
  have u1 : ¬ P 0 := fun opp => c3804 opp
  have u2 : ¬ P 21 := fun opp => c3926 opp
  have u3 : ¬ P 5 := fun opp => c3992 opp
  have u4 : ¬ P 11 := fun opp => c3960 opp
  exact c118 arg0 u1 u0 u3 u4 u2

private theorem r4092 (P : Nat → Prop)
    (c4047 : C4047 P)
    (c3804 : C3804 P)
    (c3960 : C3960 P)
    (c3992 : C3992 P)
    (c2994 : C2994 P)
    : C4092 P := by
  intro arg0
  have u0 : ¬ P 2 := fun opp => c4047 opp
  have u1 : ¬ P 0 := fun opp => c3804 opp
  have u2 : ¬ P 11 := fun opp => c3960 opp
  have u3 : ¬ P 5 := fun opp => c3992 opp
  exact c2994 arg0 u2 u1 u0 u3

private theorem r4093 (P : Nat → Prop)
    (c4047 : C4047 P)
    (c3804 : C3804 P)
    (c3960 : C3960 P)
    (c3992 : C3992 P)
    (c2995 : C2995 P)
    : C4093 P := by
  intro arg0
  have u0 : ¬ P 2 := fun opp => c4047 opp
  have u1 : ¬ P 0 := fun opp => c3804 opp
  have u2 : ¬ P 11 := fun opp => c3960 opp
  have u3 : ¬ P 5 := fun opp => c3992 opp
  exact c2995 arg0 u2 u1 u0 u3

private theorem r4094 (P : Nat → Prop)
    (c4047 : C4047 P)
    (c3804 : C3804 P)
    (c3960 : C3960 P)
    (c3992 : C3992 P)
    (c2996 : C2996 P)
    : C4094 P := by
  intro arg0
  have u0 : ¬ P 2 := fun opp => c4047 opp
  have u1 : ¬ P 0 := fun opp => c3804 opp
  have u2 : ¬ P 11 := fun opp => c3960 opp
  have u3 : ¬ P 5 := fun opp => c3992 opp
  exact c2996 arg0 u2 u1 u0 u3

private theorem r4095 (P : Nat → Prop)
    (c3939 : C3939 P)
    (c3899 : C3899 P)
    (c3938 : C3938 P)
    (c3900 : C3900 P)
    (c4006 : C4006 P)
    (c4007 : C4007 P)
    (c4008 : C4008 P)
    (c4009 : C4009 P)
    (c4010 : C4010 P)
    (c4088 : C4088 P)
    (c4089 : C4089 P)
    (c4090 : C4090 P)
    (c4091 : C4091 P)
    (c3874 : C3874 P)
    (c3984 : C3984 P)
    (c3930 : C3930 P)
    (c3901 : C3901 P)
    (c3924 : C3924 P)
    (c3920 : C3920 P)
    (c4030 : C4030 P)
    (c3921 : C3921 P)
    (c3960 : C3960 P)
    (c4031 : C4031 P)
    (c3925 : C3925 P)
    (c3863 : C3863 P)
    (c3797 : C3797 P)
    (c3879 : C3879 P)
    (c3757 : C3757 P)
    (c1571 : C1571 P)
    (c2268 : C2268 P)
    (c3841 : C3841 P)
    (c1585 : C1585 P)
    (c2664 : C2664 P)
    (c3767 : C3767 P)
    (c2959 : C2959 P)
    (c2951 : C2951 P)
    (c3481 : C3481 P)
    (c3761 : C3761 P)
    : C4095 P := by
  intro arg0 arg1 arg2
  have u0 : ¬ P 7 := fun opp => c3939 opp
  have u1 : ¬ P 8 := fun opp => c3899 opp
  have u2 : ¬ P 6 := fun opp => c3938 opp
  have u3 : ¬ P 12 := fun opp => c3900 opp
  have u4 : ¬ P 77 := fun opp => c4006 opp
  have u5 : ¬ P 81 := fun opp => c4007 opp
  have u6 : ¬ P 85 := fun opp => c4008 opp
  have u7 : ¬ P 89 := fun opp => c4009 opp
  have u8 : ¬ P 93 := fun opp => c4010 opp
  have u9 : ¬ P 57 := fun opp => c4088 opp
  have u10 : ¬ P 73 := fun opp => c4089 opp
  have u11 : ¬ P 64 := fun opp => c4090 opp
  have u12 : ¬ P 71 := fun opp => c4091 opp
  have u13 : ¬ P 16 := fun opp => c3874 opp
  have u14 : ¬ P 20 := fun opp => c3984 opp
  have u15 : ¬ P 237 := fun opp => c3930 opp
  have u16 : ¬ P 13 := fun opp => c3901 opp
  have u17 : ¬ P 247 := fun opp => c3924 opp
  have u18 : ¬ P 252 := fun opp => c3920 opp
  have u19 : ¬ P 251 := fun opp => c4030 opp
  have u20 : ¬ P 248 := fun opp => c3921 opp
  have u21 : ¬ P 11 := fun opp => c3960 opp
  have u22 : ¬ P 244 := fun opp => c4031 opp
  have u23 : ¬ P 243 := fun opp => c3925 opp
  have u24 : ¬ P 27 := fun opp => c3863 opp
  have u25 : ¬ P 10 := fun opp => c3797 opp
  have u26 : ¬ P 58 := fun opp => c3879 opp
  have u27 : ¬ P 246 := fun opp => c3757 opp arg1 u26 u24
  have u28 : ¬ P 254 := fun opp => c1571 opp arg0 u0
  have u29 : ¬ P 78 := fun opp => c2268 opp arg0 u1
  have u30 : P 82 := Classical.byContradiction fun opp => c3841 u29 opp arg1 u24 u26 u13 u12 u11 u10 u9 u8 u7 u6 u5 u4 u3 u2
  have u31 : ¬ P 250 := fun opp => c1585 opp u30 arg2
  have u32 : ¬ P 242 := fun opp => c2664 opp u30 arg2 u14
  have u33 : ¬ P 257 := fun opp => c3767 opp u22 u20 u17 u19 u32 u23 u27 u21 u31 u18 u16
  have u34 : P 238 := Classical.byContradiction fun opp => c2959 opp u15 u23 u22 u17 u20 u19 u18 u27 u28 u32 u31 u16 u21 u25
  have u35 : ¬ P 31 := fun opp => c2951 u24 u33 u25 opp
  have u36 : ¬ P 258 := fun opp => c3481 opp u34
  exact c3761 arg0 u26 u36 u35

private theorem r4096 (P : Nat → Prop)
    (c3874 : C3874 P)
    (c3926 : C3926 P)
    (c3984 : C3984 P)
    (c3797 : C3797 P)
    (c3930 : C3930 P)
    (c3901 : C3901 P)
    (c3924 : C3924 P)
    (c3920 : C3920 P)
    (c4030 : C4030 P)
    (c3921 : C3921 P)
    (c3960 : C3960 P)
    (c4031 : C4031 P)
    (c3925 : C3925 P)
    (c4085 : C4085 P)
    (c3977 : C3977 P)
    (c3976 : C3976 P)
    (c4015 : C4015 P)
    (c3981 : C3981 P)
    (c4083 : C4083 P)
    (c4087 : C4087 P)
    (c4082 : C4082 P)
    (c4079 : C4079 P)
    (c4086 : C4086 P)
    (c3980 : C3980 P)
    (c4016 : C4016 P)
    (c4080 : C4080 P)
    (c4084 : C4084 P)
    (c4081 : C4081 P)
    (c1570 : C1570 P)
    (c2161 : C2161 P)
    (c2145 : C2145 P)
    (c1585 : C1585 P)
    (c2664 : C2664 P)
    (c2772 : C2772 P)
    (c2777 : C2777 P)
    (c2959 : C2959 P)
    (c154 : C154 P)
    (c1649 : C1649 P)
    : C4096 P := by
  intro arg0 arg1 arg2 arg3 arg4
  have u0 : ¬ P 16 := fun opp => c3874 opp
  have u1 : ¬ P 21 := fun opp => c3926 opp
  have u2 : ¬ P 20 := fun opp => c3984 opp
  have u3 : ¬ P 10 := fun opp => c3797 opp
  have u4 : ¬ P 237 := fun opp => c3930 opp
  have u5 : ¬ P 13 := fun opp => c3901 opp
  have u6 : ¬ P 247 := fun opp => c3924 opp
  have u7 : ¬ P 252 := fun opp => c3920 opp
  have u8 : ¬ P 251 := fun opp => c4030 opp
  have u9 : ¬ P 248 := fun opp => c3921 opp
  have u10 : ¬ P 11 := fun opp => c3960 opp
  have u11 : ¬ P 244 := fun opp => c4031 opp
  have u12 : ¬ P 243 := fun opp => c3925 opp
  have u13 : ¬ P 104 := fun opp => c4085 opp
  have u14 : ¬ P 108 := fun opp => c3977 opp
  have u15 : ¬ P 112 := fun opp => c3976 opp
  have u16 : ¬ P 99 := fun opp => c4015 opp
  have u17 : ¬ P 103 := fun opp => c3981 opp
  have u18 : ¬ P 109 := fun opp => c4083 opp
  have u19 : ¬ P 97 := fun opp => c4087 opp
  have u20 : ¬ P 105 := fun opp => c4082 opp
  have u21 : ¬ P 100 := fun opp => c4079 opp
  have u22 : ¬ P 111 := fun opp => c4086 opp
  have u23 : ¬ P 107 := fun opp => c3980 opp
  have u24 : ¬ P 95 := fun opp => c4016 opp
  have u25 : ¬ P 96 := fun opp => c4080 opp
  have u26 : ¬ P 113 := fun opp => c4084 opp
  have u27 : ¬ P 101 := fun opp => c4081 opp
  have u28 : ¬ P 254 := fun opp => c1570 opp arg1 u1
  have u29 : ¬ P 110 := fun opp => c2161 opp arg2 u0
  have u30 : ¬ P 114 := fun opp => c2145 opp arg2 u0
  have u31 : ¬ P 250 := fun opp => c1585 opp arg0 arg4
  have u32 : ¬ P 242 := fun opp => c2664 opp arg0 arg4 u2
  have u33 : ¬ P 102 := fun opp => c2772 opp arg0 arg4 u2
  have u34 : ¬ P 98 := fun opp => c2777 opp arg0 arg1 arg4
  have u35 : P 238 := Classical.byContradiction fun opp => c2959 opp u4 u12 u11 u6 u9 u8 u7 arg3 u28 u32 u31 u5 u10 u3
  have u36 : P 106 := Classical.byContradiction fun opp => c154 u24 u25 u19 u34 u16 u21 u27 u33 u17 u13 u20 opp u23 u14 u18 u29 u22 u15 u26 u30
  exact c1649 u35 u36 arg2

private theorem r4097 (P : Nat → Prop)
    (c3874 : C3874 P)
    (c3926 : C3926 P)
    (c3863 : C3863 P)
    (c3801 : C3801 P)
    (c3804 : C3804 P)
    (c4085 : C4085 P)
    (c3977 : C3977 P)
    (c3976 : C3976 P)
    (c4015 : C4015 P)
    (c3981 : C3981 P)
    (c4083 : C4083 P)
    (c4087 : C4087 P)
    (c4082 : C4082 P)
    (c4079 : C4079 P)
    (c4086 : C4086 P)
    (c3980 : C3980 P)
    (c4016 : C4016 P)
    (c4080 : C4080 P)
    (c4084 : C4084 P)
    (c4081 : C4081 P)
    (c3984 : C3984 P)
    (c3797 : C3797 P)
    (c3930 : C3930 P)
    (c3901 : C3901 P)
    (c3924 : C3924 P)
    (c3920 : C3920 P)
    (c4030 : C4030 P)
    (c3921 : C3921 P)
    (c3960 : C3960 P)
    (c4031 : C4031 P)
    (c3925 : C3925 P)
    (c2161 : C2161 P)
    (c2145 : C2145 P)
    (c1570 : C1570 P)
    (c4096 : C4096 P)
    (c2916 : C2916 P)
    (c2876 : C2876 P)
    (c2778 : C2778 P)
    (c2644 : C2644 P)
    (c154 : C154 P)
    (c1622 : C1622 P)
    (c1649 : C1649 P)
    (c2959 : C2959 P)
    : C4097 P := by
  intro arg0 arg1 arg2 arg3
  have u0 : ¬ P 16 := fun opp => c3874 opp
  have u1 : ¬ P 21 := fun opp => c3926 opp
  have u2 : ¬ P 27 := fun opp => c3863 opp
  have u3 : ¬ P 1 := fun opp => c3801 opp
  have u4 : ¬ P 0 := fun opp => c3804 opp
  have u5 : ¬ P 104 := fun opp => c4085 opp
  have u6 : ¬ P 108 := fun opp => c3977 opp
  have u7 : ¬ P 112 := fun opp => c3976 opp
  have u8 : ¬ P 99 := fun opp => c4015 opp
  have u9 : ¬ P 103 := fun opp => c3981 opp
  have u10 : ¬ P 109 := fun opp => c4083 opp
  have u11 : ¬ P 97 := fun opp => c4087 opp
  have u12 : ¬ P 105 := fun opp => c4082 opp
  have u13 : ¬ P 100 := fun opp => c4079 opp
  have u14 : ¬ P 111 := fun opp => c4086 opp
  have u15 : ¬ P 107 := fun opp => c3980 opp
  have u16 : ¬ P 95 := fun opp => c4016 opp
  have u17 : ¬ P 96 := fun opp => c4080 opp
  have u18 : ¬ P 113 := fun opp => c4084 opp
  have u19 : ¬ P 101 := fun opp => c4081 opp
  have u20 : ¬ P 20 := fun opp => c3984 opp
  have u21 : ¬ P 10 := fun opp => c3797 opp
  have u22 : ¬ P 237 := fun opp => c3930 opp
  have u23 : ¬ P 13 := fun opp => c3901 opp
  have u24 : ¬ P 247 := fun opp => c3924 opp
  have u25 : ¬ P 252 := fun opp => c3920 opp
  have u26 : ¬ P 251 := fun opp => c4030 opp
  have u27 : ¬ P 248 := fun opp => c3921 opp
  have u28 : ¬ P 11 := fun opp => c3960 opp
  have u29 : ¬ P 244 := fun opp => c4031 opp
  have u30 : ¬ P 243 := fun opp => c3925 opp
  have u31 : ¬ P 110 := fun opp => c2161 opp arg1 u0
  have u32 : ¬ P 114 := fun opp => c2145 opp arg1 u0
  have u33 : ¬ P 254 := fun opp => c1570 opp arg0 u1
  have u34 : ¬ P 82 := fun opp => c4096 opp arg0 arg1 arg2 arg3
  have u35 : P 78 := Classical.byContradiction fun opp => c2916 arg1 u34 opp u2
  have u36 : ¬ P 102 := fun opp => c2876 opp u35 u3 arg3 u21
  have u37 : ¬ P 98 := fun opp => c2778 opp u35 arg3 u21
  have u38 : ¬ P 250 := fun opp => c2644 opp u35 u4 arg3
  have u39 : P 106 := Classical.byContradiction fun opp => c154 u16 u17 u11 u37 u8 u13 u19 u36 u9 u5 u12 opp u15 u6 u10 u31 u14 u7 u18 u32
  have u40 : ¬ P 242 := fun opp => c1622 opp u39 u20
  have u41 : ¬ P 238 := fun opp => c1649 opp u39 arg1
  exact c2959 u41 u22 u30 u29 u24 u27 u26 u25 arg2 u33 u40 u38 u23 u28 u21

private theorem r4098 (P : Nat → Prop)
    (c3804 : C3804 P)
    (c3899 : C3899 P)
    (c3879 : C3879 P)
    (c3863 : C3863 P)
    (c4037 : C4037 P)
    (c4035 : C4035 P)
    (c3802 : C3802 P)
    (c3809 : C3809 P)
    (c3805 : C3805 P)
    (c3799 : C3799 P)
    (c3800 : C3800 P)
    (c3808 : C3808 P)
    (c4034 : C4034 P)
    (c3803 : C3803 P)
    (c4036 : C4036 P)
    (c4038 : C4038 P)
    (c3806 : C3806 P)
    (c3810 : C3810 P)
    (c3807 : C3807 P)
    (c61 : C61 P)
    (c3758 : C3758 P)
    (c2798 : C2798 P)
    : C4098 P := by
  intro arg0 arg1 arg2 arg3
  have u0 : ¬ P 0 := fun opp => c3804 opp
  have u1 : ¬ P 8 := fun opp => c3899 opp
  have u2 : ¬ P 58 := fun opp => c3879 opp
  have u3 : ¬ P 27 := fun opp => c3863 opp
  have u4 : ¬ P 53 := fun opp => c4037 opp
  have u5 : ¬ P 45 := fun opp => c4035 opp
  have u6 : ¬ P 40 := fun opp => c3802 opp
  have u7 : ¬ P 39 := fun opp => c3809 opp
  have u8 : ¬ P 51 := fun opp => c3805 opp
  have u9 : ¬ P 52 := fun opp => c3799 opp
  have u10 : ¬ P 48 := fun opp => c3800 opp
  have u11 : ¬ P 43 := fun opp => c3808 opp
  have u12 : ¬ P 41 := fun opp => c4034 opp
  have u13 : ¬ P 36 := fun opp => c3803 opp
  have u14 : ¬ P 49 := fun opp => c4036 opp
  have u15 : ¬ P 37 := fun opp => c4038 opp
  have u16 : ¬ P 44 := fun opp => c3806 opp
  have u17 : ¬ P 35 := fun opp => c3810 opp
  have u18 : ¬ P 47 := fun opp => c3807 opp
  have u19 : P 42 := Classical.byContradiction fun opp => c61 u17 u13 u15 arg3 u7 u6 u12 opp u11 u16 u5 arg0 u18 u10 u14 arg1 u8 u9 u4 arg2
  have u20 : P 78 := Classical.byContradiction fun opp => c3758 arg0 arg3 u2 opp u3
  exact c2798 u20 u19 u0 u1

private theorem r4099 (P : Nat → Prop)
    (c3879 : C3879 P)
    (c3863 : C3863 P)
    (c3874 : C3874 P)
    (c4095 : C4095 P)
    (c3757 : C3757 P)
    (c834 : C834 P)
    (c2282 : C2282 P)
    (c4097 : C4097 P)
    (c4098 : C4098 P)
    : C4099 P := by
  intro arg0 arg1 arg2
  have u0 : ¬ P 58 := fun opp => c3879 opp
  have u1 : ¬ P 27 := fun opp => c3863 opp
  have u2 : ¬ P 16 := fun opp => c3874 opp
  have u3 : ¬ P 38 := fun opp => c4095 opp arg1 arg2
  have u4 : ¬ P 246 := fun opp => c3757 opp arg1 u0 u1
  have u5 : ¬ P 54 := fun opp => c834 arg0 opp
  have u6 : ¬ P 50 := fun opp => c2282 arg0 opp u2
  have u7 : ¬ P 46 := fun opp => c4097 opp arg0 u4 arg2
  exact c4098 u7 u6 u5 u3

private theorem r4100 (P : Nat → Prop)
    (c3863 : C3863 P)
    (c3960 : C3960 P)
    (c3901 : C3901 P)
    (c4092 : C4092 P)
    (c4094 : C4094 P)
    (c4090 : C4090 P)
    (c4069 : C4069 P)
    (c4068 : C4068 P)
    (c4070 : C4070 P)
    (c4093 : C4093 P)
    (c4089 : C4089 P)
    (c4071 : C4071 P)
    (c4028 : C4028 P)
    (c3879 : C3879 P)
    (c4088 : C4088 P)
    (c4091 : C4091 P)
    (c4029 : C4029 P)
    (c4026 : C4026 P)
    (c4027 : C4027 P)
    (c4095 : C4095 P)
    (c4099 : C4099 P)
    (c3187 : C3187 P)
    (c2803 : C2803 P)
    (c2892 : C2892 P)
    : C4100 P := by
  intro arg0 arg1
  have u0 : ¬ P 27 := fun opp => c3863 opp
  have u1 : ¬ P 11 := fun opp => c3960 opp
  have u2 : ¬ P 13 := fun opp => c3901 opp
  have u3 : ¬ P 61 := fun opp => c4092 opp
  have u4 : ¬ P 69 := fun opp => c4094 opp
  have u5 : ¬ P 64 := fun opp => c4090 opp
  have u6 : ¬ P 56 := fun opp => c4069 opp
  have u7 : ¬ P 60 := fun opp => c4068 opp
  have u8 : ¬ P 59 := fun opp => c4070 opp
  have u9 : ¬ P 65 := fun opp => c4093 opp
  have u10 : ¬ P 73 := fun opp => c4089 opp
  have u11 : ¬ P 55 := fun opp => c4071 opp
  have u12 : ¬ P 67 := fun opp => c4028 opp
  have u13 : ¬ P 58 := fun opp => c3879 opp
  have u14 : ¬ P 57 := fun opp => c4088 opp
  have u15 : ¬ P 71 := fun opp => c4091 opp
  have u16 : ¬ P 63 := fun opp => c4029 opp
  have u17 : ¬ P 72 := fun opp => c4026 opp
  have u18 : ¬ P 68 := fun opp => c4027 opp
  have u19 : ¬ P 38 := fun opp => c4095 opp arg0 arg1
  have u20 : ¬ P 74 := fun opp => c4099 opp arg0 arg1
  have u21 : P 70 := Classical.byContradiction fun opp => c3187 u17 u16 u3 u14 u4 u18 u6 u7 u8 u9 u20 u11 u12 arg0 opp u15 u5 u13 u10
  have u22 : ¬ P 46 := fun opp => c2803 u21 opp u1 u2
  exact c2892 u21 u22 u19 u0

private theorem r4101 (P : Nat → Prop)
    (c3901 : C3901 P)
    (c3874 : C3874 P)
    (c3899 : C3899 P)
    (c3956 : C3956 P)
    (c4059 : C4059 P)
    (c3955 : C3955 P)
    (c3954 : C3954 P)
    (c3864 : C3864 P)
    (c3953 : C3953 P)
    (c3797 : C3797 P)
    (c3879 : C3879 P)
    (c3926 : C3926 P)
    (c4100 : C4100 P)
    (c3553 : C3553 P)
    (c1814 : C1814 P)
    (c3718 : C3718 P)
    (c3720 : C3720 P)
    (c3023 : C3023 P)
    (c2981 : C2981 P)
    (c2918 : C2918 P)
    : C4101 P := by
  intro arg0
  have u0 : ¬ P 13 := fun opp => c3901 opp
  have u1 : ¬ P 16 := fun opp => c3874 opp
  have u2 : ¬ P 8 := fun opp => c3899 opp
  have u3 : ¬ P 193 := fun opp => c3956 opp
  have u4 : ¬ P 117 := fun opp => c4059 opp
  have u5 : ¬ P 189 := fun opp => c3955 opp
  have u6 : ¬ P 185 := fun opp => c3954 opp
  have u7 : ¬ P 17 := fun opp => c3864 opp
  have u8 : ¬ P 181 := fun opp => c3953 opp
  have u9 : ¬ P 10 := fun opp => c3797 opp
  have u10 : ¬ P 58 := fun opp => c3879 opp
  have u11 : ¬ P 21 := fun opp => c3926 opp
  have u12 : P 66 := Classical.byContradiction fun opp => c4100 opp arg0
  have u13 : ¬ P 190 := fun opp => c3553 opp u12
  have u14 : ¬ P 194 := fun opp => c1814 opp u12 u0
  have u15 : ¬ P 186 := fun opp => c3718 opp u12 u1
  have u16 : ¬ P 182 := fun opp => c3720 opp u12 u2
  have u17 : ¬ P 31 := fun opp => c3023 u7 u4 u9 u8 u16 u6 u15 u5 u13 u3 u14 u2 opp
  have u18 : ¬ P 254 := fun opp => c2981 opp u17 u11 u10 arg0
  exact c2918 u12 u18 u17

private theorem r4116 (P : Nat → Prop)
    (c4101 : C4101 P)
    (c3901 : C3901 P)
    (c4047 : C4047 P)
    (c2483 : C2483 P)
    : C4116 P := by
  intro arg0
  have u0 : P 9 := Classical.byContradiction fun opp => c4101 opp
  have u1 : ¬ P 13 := fun opp => c3901 opp
  have u2 : ¬ P 2 := fun opp => c4047 opp
  exact c2483 arg0 u0 u2 u1

private theorem r4118 (P : Nat → Prop)
    (c4101 : C4101 P)
    (c3992 : C3992 P)
    (c3874 : C3874 P)
    (c2486 : C2486 P)
    : C4118 P := by
  intro arg0
  have u0 : P 9 := Classical.byContradiction fun opp => c4101 opp
  have u1 : ¬ P 5 := fun opp => c3992 opp
  have u2 : ¬ P 16 := fun opp => c3874 opp
  exact c2486 arg0 u0 u1 u2

private theorem r4119 (P : Nat → Prop)
    (c3901 : C3901 P)
    (c3874 : C3874 P)
    (c4059 : C4059 P)
    (c3797 : C3797 P)
    (c3798 : C3798 P)
    (c3938 : C3938 P)
    (c3957 : C3957 P)
    (c3954 : C3954 P)
    (c3953 : C3953 P)
    (c3955 : C3955 P)
    (c3899 : C3899 P)
    (c3956 : C3956 P)
    (c3864 : C3864 P)
    (c3863 : C3863 P)
    (c3879 : C3879 P)
    (c3991 : C3991 P)
    (c3553 : C3553 P)
    (c1814 : C1814 P)
    (c2311 : C2311 P)
    (c3718 : C3718 P)
    (c3720 : C3720 P)
    (c3023 : C3023 P)
    (c2927 : C2927 P)
    (c2894 : C2894 P)
    (c3761 : C3761 P)
    (c1549 : C1549 P)
    : C4119 P := by
  intro arg0
  have u0 : ¬ P 13 := fun opp => c3901 opp
  have u1 : ¬ P 16 := fun opp => c3874 opp
  have u2 : ¬ P 117 := fun opp => c4059 opp
  have u3 : ¬ P 10 := fun opp => c3797 opp
  have u4 : ¬ P 4 := fun opp => c3798 opp
  have u5 : ¬ P 6 := fun opp => c3938 opp
  have u6 : ¬ P 177 := fun opp => c3957 opp
  have u7 : ¬ P 185 := fun opp => c3954 opp
  have u8 : ¬ P 181 := fun opp => c3953 opp
  have u9 : ¬ P 189 := fun opp => c3955 opp
  have u10 : ¬ P 8 := fun opp => c3899 opp
  have u11 : ¬ P 193 := fun opp => c3956 opp
  have u12 : ¬ P 17 := fun opp => c3864 opp
  have u13 : ¬ P 27 := fun opp => c3863 opp
  have u14 : ¬ P 58 := fun opp => c3879 opp
  have u15 : ¬ P 3 := fun opp => c3991 opp
  have u16 : ¬ P 190 := fun opp => c3553 opp arg0
  have u17 : ¬ P 194 := fun opp => c1814 opp arg0 u0
  have u18 : ¬ P 46 := fun opp => c2311 arg0 opp u0
  have u19 : ¬ P 186 := fun opp => c3718 opp arg0 u1
  have u20 : ¬ P 182 := fun opp => c3720 opp arg0 u10
  have u21 : ¬ P 31 := fun opp => c3023 u12 u2 u3 u8 u20 u7 u19 u9 u16 u11 u17 u10 opp
  have u22 : P 178 := Classical.byContradiction fun opp => c2927 u12 u9 u16 u11 u17 u10 u6 opp u8 u20 u7 u19 u5 u4
  have u23 : P 38 := Classical.byContradiction fun opp => c2894 arg0 u18 opp u13
  have u24 : P 258 := Classical.byContradiction fun opp => c3761 u23 u14 opp u21
  exact c1549 u24 u22 u15

private theorem r4120 (P : Nat → Prop)
    (c4119 : C4119 P)
    (c3879 : C3879 P)
    (c3863 : C3863 P)
    (c3757 : C3757 P)
    : C4120 P := by
  intro arg0
  have u0 : ¬ P 66 := fun opp => c4119 opp
  have u1 : ¬ P 58 := fun opp => c3879 opp
  have u2 : ¬ P 27 := fun opp => c3863 opp
  exact c3757 arg0 u0 u1 u2

private theorem r4121 (P : Nat → Prop)
    (c4010 : C4010 P)
    (c4009 : C4009 P)
    (c4008 : C4008 P)
    (c4007 : C4007 P)
    (c4006 : C4006 P)
    (c3900 : C3900 P)
    (c4092 : C4092 P)
    (c4119 : C4119 P)
    (c4094 : C4094 P)
    (c4090 : C4090 P)
    (c4069 : C4069 P)
    (c4068 : C4068 P)
    (c4070 : C4070 P)
    (c4093 : C4093 P)
    (c4089 : C4089 P)
    (c4071 : C4071 P)
    (c4028 : C4028 P)
    (c4088 : C4088 P)
    (c4091 : C4091 P)
    (c4029 : C4029 P)
    (c4026 : C4026 P)
    (c4027 : C4027 P)
    (c3874 : C3874 P)
    (c3984 : C3984 P)
    (c3960 : C3960 P)
    (c4085 : C4085 P)
    (c3977 : C3977 P)
    (c3976 : C3976 P)
    (c4015 : C4015 P)
    (c3981 : C3981 P)
    (c4083 : C4083 P)
    (c4087 : C4087 P)
    (c4082 : C4082 P)
    (c4079 : C4079 P)
    (c4086 : C4086 P)
    (c3980 : C3980 P)
    (c4016 : C4016 P)
    (c4080 : C4080 P)
    (c4084 : C4084 P)
    (c4081 : C4081 P)
    (c4101 : C4101 P)
    (c3863 : C3863 P)
    (c3797 : C3797 P)
    (c3879 : C3879 P)
    (c3991 : C3991 P)
    (c4057 : C4057 P)
    (c3911 : C3911 P)
    (c3907 : C3907 P)
    (c4063 : C4063 P)
    (c3912 : C3912 P)
    (c4058 : C4058 P)
    (c4059 : C4059 P)
    (c4056 : C4056 P)
    (c4055 : C4055 P)
    (c3950 : C3950 P)
    (c4061 : C4061 P)
    (c4062 : C4062 P)
    (c3949 : C3949 P)
    (c4060 : C4060 P)
    (c3908 : C3908 P)
    (c3889 : C3889 P)
    (c3798 : C3798 P)
    (c3938 : C3938 P)
    (c3957 : C3957 P)
    (c3954 : C3954 P)
    (c3953 : C3953 P)
    (c3955 : C3955 P)
    (c3899 : C3899 P)
    (c3956 : C3956 P)
    (c3864 : C3864 P)
    (c2268 : C2268 P)
    (c3841 : C3841 P)
    (c3739 : C3739 P)
    (c3187 : C3187 P)
    (c2161 : C2161 P)
    (c2145 : C2145 P)
    (c2083 : C2083 P)
    (c2119 : C2119 P)
    (c1881 : C1881 P)
    (c1622 : C1622 P)
    (c1623 : C1623 P)
    (c1626 : C1626 P)
    (c154 : C154 P)
    (c3482 : C3482 P)
    (c2128 : C2128 P)
    (c2951 : C2951 P)
    (c3761 : C3761 P)
    (c1549 : C1549 P)
    (c1548 : C1548 P)
    (c1550 : C1550 P)
    (c185 : C185 P)
    (c1812 : C1812 P)
    (c1547 : C1547 P)
    (c2927 : C2927 P)
    : C4121 P := by
  intro arg0 arg1
  have u0 : ¬ P 93 := fun opp => c4010 opp
  have u1 : ¬ P 89 := fun opp => c4009 opp
  have u2 : ¬ P 85 := fun opp => c4008 opp
  have u3 : ¬ P 81 := fun opp => c4007 opp
  have u4 : ¬ P 77 := fun opp => c4006 opp
  have u5 : ¬ P 12 := fun opp => c3900 opp
  have u6 : ¬ P 61 := fun opp => c4092 opp
  have u7 : ¬ P 66 := fun opp => c4119 opp
  have u8 : ¬ P 69 := fun opp => c4094 opp
  have u9 : ¬ P 64 := fun opp => c4090 opp
  have u10 : ¬ P 56 := fun opp => c4069 opp
  have u11 : ¬ P 60 := fun opp => c4068 opp
  have u12 : ¬ P 59 := fun opp => c4070 opp
  have u13 : ¬ P 65 := fun opp => c4093 opp
  have u14 : ¬ P 73 := fun opp => c4089 opp
  have u15 : ¬ P 55 := fun opp => c4071 opp
  have u16 : ¬ P 67 := fun opp => c4028 opp
  have u17 : ¬ P 57 := fun opp => c4088 opp
  have u18 : ¬ P 71 := fun opp => c4091 opp
  have u19 : ¬ P 63 := fun opp => c4029 opp
  have u20 : ¬ P 72 := fun opp => c4026 opp
  have u21 : ¬ P 68 := fun opp => c4027 opp
  have u22 : ¬ P 16 := fun opp => c3874 opp
  have u23 : ¬ P 20 := fun opp => c3984 opp
  have u24 : ¬ P 11 := fun opp => c3960 opp
  have u25 : ¬ P 104 := fun opp => c4085 opp
  have u26 : ¬ P 108 := fun opp => c3977 opp
  have u27 : ¬ P 112 := fun opp => c3976 opp
  have u28 : ¬ P 99 := fun opp => c4015 opp
  have u29 : ¬ P 103 := fun opp => c3981 opp
  have u30 : ¬ P 109 := fun opp => c4083 opp
  have u31 : ¬ P 97 := fun opp => c4087 opp
  have u32 : ¬ P 105 := fun opp => c4082 opp
  have u33 : ¬ P 100 := fun opp => c4079 opp
  have u34 : ¬ P 111 := fun opp => c4086 opp
  have u35 : ¬ P 107 := fun opp => c3980 opp
  have u36 : ¬ P 95 := fun opp => c4016 opp
  have u37 : ¬ P 96 := fun opp => c4080 opp
  have u38 : ¬ P 113 := fun opp => c4084 opp
  have u39 : ¬ P 101 := fun opp => c4081 opp
  have u40 : P 9 := Classical.byContradiction fun opp => c4101 opp
  have u41 : ¬ P 27 := fun opp => c3863 opp
  have u42 : ¬ P 10 := fun opp => c3797 opp
  have u43 : ¬ P 58 := fun opp => c3879 opp
  have u44 : ¬ P 3 := fun opp => c3991 opp
  have u45 : ¬ P 131 := fun opp => c4057 opp
  have u46 : ¬ P 127 := fun opp => c3911 opp
  have u47 : ¬ P 132 := fun opp => c3907 opp
  have u48 : ¬ P 133 := fun opp => c4063 opp
  have u49 : ¬ P 123 := fun opp => c3912 opp
  have u50 : ¬ P 124 := fun opp => c4058 opp
  have u51 : ¬ P 117 := fun opp => c4059 opp
  have u52 : ¬ P 116 := fun opp => c4056 opp
  have u53 : ¬ P 120 := fun opp => c4055 opp
  have u54 : ¬ P 115 := fun opp => c3950 opp
  have u55 : ¬ P 125 := fun opp => c4061 opp
  have u56 : ¬ P 129 := fun opp => c4062 opp
  have u57 : ¬ P 119 := fun opp => c3949 opp
  have u58 : ¬ P 121 := fun opp => c4060 opp
  have u59 : ¬ P 128 := fun opp => c3908 opp
  have u60 : ¬ P 22 := fun opp => c3889 opp
  have u61 : ¬ P 4 := fun opp => c3798 opp
  have u62 : ¬ P 6 := fun opp => c3938 opp
  have u63 : ¬ P 177 := fun opp => c3957 opp
  have u64 : ¬ P 185 := fun opp => c3954 opp
  have u65 : ¬ P 181 := fun opp => c3953 opp
  have u66 : ¬ P 189 := fun opp => c3955 opp
  have u67 : ¬ P 8 := fun opp => c3899 opp
  have u68 : ¬ P 193 := fun opp => c3956 opp
  have u69 : ¬ P 17 := fun opp => c3864 opp
  have u70 : ¬ P 78 := fun opp => c2268 opp arg1 u67
  have u71 : P 82 := Classical.byContradiction fun opp => c3841 u70 opp u7 u41 u43 u22 u18 u9 u14 u17 u0 u1 u2 u3 u4 u5 u62
  have u72 : ¬ P 70 := fun opp => c3739 u71 opp u62
  have u73 : P 74 := Classical.byContradiction fun opp => c3187 u20 u19 u6 u17 u8 u21 u10 u11 u12 u13 opp u15 u16 u7 u72 u18 u9 u43 u14
  have u74 : ¬ P 110 := fun opp => c2161 opp u73 u22
  have u75 : ¬ P 114 := fun opp => c2145 opp u73 u22
  have u76 : ¬ P 130 := fun opp => c2083 opp u73 u69
  have u77 : ¬ P 122 := fun opp => c2119 opp u71 u23
  have u78 : ¬ P 182 := fun opp => c1881 opp u71 u23
  have u79 : ¬ P 106 := fun opp => c1622 arg0 opp u23
  have u80 : ¬ P 102 := fun opp => c1623 arg0 opp u24
  have u81 : ¬ P 30 := fun opp => c1626 arg0 opp u24
  have u82 : P 98 := Classical.byContradiction fun opp => c154 u36 u37 u31 opp u28 u33 u39 u80 u29 u25 u32 u79 u35 u26 u30 u74 u34 u27 u38 u75
  have u83 : ¬ P 257 := fun opp => c3482 opp u81
  have u84 : ¬ P 118 := fun opp => c2128 opp u82 u40
  have u85 : ¬ P 31 := fun opp => c2951 u41 u83 u42 opp
  have u86 : P 258 := Classical.byContradiction fun opp => c3761 arg1 u43 opp u85
  have u87 : ¬ P 178 := fun opp => c1549 u86 opp u44
  have u88 : ¬ P 186 := fun opp => c1548 u86 opp u73
  have u89 : ¬ P 126 := fun opp => c1550 u86 opp u73
  have u90 : P 134 := Classical.byContradiction fun opp => c185 u54 u52 u51 u84 u57 u53 u58 u77 u49 u50 u55 u89 u46 u59 u56 u76 u45 u47 u48 opp
  have u91 : ¬ P 194 := fun opp => c1812 opp u90 u60
  have u92 : ¬ P 190 := fun opp => c1547 u86 opp u90
  exact c2927 u69 u66 u92 u68 u91 u67 u63 u87 u65 u78 u64 u88 u62 u61

private theorem r4122 (P : Nat → Prop)
    (c3991 : C3991 P)
    (c3889 : C3889 P)
    (c3798 : C3798 P)
    (c3938 : C3938 P)
    (c3957 : C3957 P)
    (c3954 : C3954 P)
    (c3953 : C3953 P)
    (c3955 : C3955 P)
    (c3899 : C3899 P)
    (c3956 : C3956 P)
    (c3864 : C3864 P)
    (c1549 : C1549 P)
    (c1812 : C1812 P)
    (c1547 : C1547 P)
    (c2927 : C2927 P)
    : C4122 P := by
  intro arg0 arg1 arg2 arg3
  have u0 : ¬ P 3 := fun opp => c3991 opp
  have u1 : ¬ P 22 := fun opp => c3889 opp
  have u2 : ¬ P 4 := fun opp => c3798 opp
  have u3 : ¬ P 6 := fun opp => c3938 opp
  have u4 : ¬ P 177 := fun opp => c3957 opp
  have u5 : ¬ P 185 := fun opp => c3954 opp
  have u6 : ¬ P 181 := fun opp => c3953 opp
  have u7 : ¬ P 189 := fun opp => c3955 opp
  have u8 : ¬ P 8 := fun opp => c3899 opp
  have u9 : ¬ P 193 := fun opp => c3956 opp
  have u10 : ¬ P 17 := fun opp => c3864 opp
  have u11 : ¬ P 178 := fun opp => c1549 arg2 opp u0
  have u12 : ¬ P 194 := fun opp => c1812 opp arg0 u1
  have u13 : ¬ P 190 := fun opp => c1547 arg2 opp arg0
  exact c2927 u10 u7 u13 u9 u12 u8 u4 u11 u6 arg3 u5 arg1 u3 u2

private theorem r4123 (P : Nat → Prop)
    (c3984 : C3984 P)
    (c3899 : C3899 P)
    (c4010 : C4010 P)
    (c4009 : C4009 P)
    (c4008 : C4008 P)
    (c4007 : C4007 P)
    (c4006 : C4006 P)
    (c3900 : C3900 P)
    (c3938 : C3938 P)
    (c4092 : C4092 P)
    (c4119 : C4119 P)
    (c4094 : C4094 P)
    (c4090 : C4090 P)
    (c4069 : C4069 P)
    (c4068 : C4068 P)
    (c4070 : C4070 P)
    (c4093 : C4093 P)
    (c4089 : C4089 P)
    (c4071 : C4071 P)
    (c4028 : C4028 P)
    (c4088 : C4088 P)
    (c4091 : C4091 P)
    (c4029 : C4029 P)
    (c4026 : C4026 P)
    (c4027 : C4027 P)
    (c3874 : C3874 P)
    (c3901 : C3901 P)
    (c3863 : C3863 P)
    (c3797 : C3797 P)
    (c3879 : C3879 P)
    (c4057 : C4057 P)
    (c3911 : C3911 P)
    (c3907 : C3907 P)
    (c4063 : C4063 P)
    (c3912 : C3912 P)
    (c4058 : C4058 P)
    (c4059 : C4059 P)
    (c4056 : C4056 P)
    (c4055 : C4055 P)
    (c3950 : C3950 P)
    (c4061 : C4061 P)
    (c4062 : C4062 P)
    (c3949 : C3949 P)
    (c4060 : C4060 P)
    (c3908 : C3908 P)
    (c4101 : C4101 P)
    (c4085 : C4085 P)
    (c3977 : C3977 P)
    (c3976 : C3976 P)
    (c4015 : C4015 P)
    (c3981 : C3981 P)
    (c4083 : C4083 P)
    (c4087 : C4087 P)
    (c4082 : C4082 P)
    (c4079 : C4079 P)
    (c4086 : C4086 P)
    (c3980 : C3980 P)
    (c4016 : C4016 P)
    (c4080 : C4080 P)
    (c4084 : C4084 P)
    (c4081 : C4081 P)
    (c3916 : C3916 P)
    (c3915 : C3915 P)
    (c3919 : C3919 P)
    (c3918 : C3918 P)
    (c3875 : C3875 P)
    (c3881 : C3881 P)
    (c3917 : C3917 P)
    (c3882 : C3882 P)
    (c3880 : C3880 P)
    (c3878 : C3878 P)
    (c3876 : C3876 P)
    (c3877 : C3877 P)
    (c3864 : C3864 P)
    (c3960 : C3960 P)
    (c3906 : C3906 P)
    (c3974 : C3974 P)
    (c3971 : C3971 P)
    (c3975 : C3975 P)
    (c3902 : C3902 P)
    (c3905 : C3905 P)
    (c3973 : C3973 P)
    (c3972 : C3972 P)
    (c3903 : C3903 P)
    (c3904 : C3904 P)
    (c2268 : C2268 P)
    (c3841 : C3841 P)
    (c3739 : C3739 P)
    (c3187 : C3187 P)
    (c2161 : C2161 P)
    (c2145 : C2145 P)
    (c2083 : C2083 P)
    (c2119 : C2119 P)
    (c1881 : C1881 P)
    (c1589 : C1589 P)
    (c3482 : C3482 P)
    (c2951 : C2951 P)
    (c3761 : C3761 P)
    (c1285 : C1285 P)
    (c1387 : C1387 P)
    (c3432 : C3432 P)
    (c3662 : C3662 P)
    (c3659 : C3659 P)
    (c1548 : C1548 P)
    (c3679 : C3679 P)
    (c1550 : C1550 P)
    (c4122 : C4122 P)
    (c185 : C185 P)
    (c2128 : C2128 P)
    (c1429 : C1429 P)
    (c3668 : C3668 P)
    (c3669 : C3669 P)
    (c154 : C154 P)
    (c767 : C767 P)
    (c769 : C769 P)
    (c1307 : C1307 P)
    (c3262 : C3262 P)
    (c1329 : C1329 P)
    (c1330 : C1330 P)
    (c3248 : C3248 P)
    : C4123 P := by
  intro arg0 arg1
  have u0 : ¬ P 20 := fun opp => c3984 opp
  have u1 : ¬ P 8 := fun opp => c3899 opp
  have u2 : ¬ P 93 := fun opp => c4010 opp
  have u3 : ¬ P 89 := fun opp => c4009 opp
  have u4 : ¬ P 85 := fun opp => c4008 opp
  have u5 : ¬ P 81 := fun opp => c4007 opp
  have u6 : ¬ P 77 := fun opp => c4006 opp
  have u7 : ¬ P 12 := fun opp => c3900 opp
  have u8 : ¬ P 6 := fun opp => c3938 opp
  have u9 : ¬ P 61 := fun opp => c4092 opp
  have u10 : ¬ P 66 := fun opp => c4119 opp
  have u11 : ¬ P 69 := fun opp => c4094 opp
  have u12 : ¬ P 64 := fun opp => c4090 opp
  have u13 : ¬ P 56 := fun opp => c4069 opp
  have u14 : ¬ P 60 := fun opp => c4068 opp
  have u15 : ¬ P 59 := fun opp => c4070 opp
  have u16 : ¬ P 65 := fun opp => c4093 opp
  have u17 : ¬ P 73 := fun opp => c4089 opp
  have u18 : ¬ P 55 := fun opp => c4071 opp
  have u19 : ¬ P 67 := fun opp => c4028 opp
  have u20 : ¬ P 57 := fun opp => c4088 opp
  have u21 : ¬ P 71 := fun opp => c4091 opp
  have u22 : ¬ P 63 := fun opp => c4029 opp
  have u23 : ¬ P 72 := fun opp => c4026 opp
  have u24 : ¬ P 68 := fun opp => c4027 opp
  have u25 : ¬ P 16 := fun opp => c3874 opp
  have u26 : ¬ P 13 := fun opp => c3901 opp
  have u27 : ¬ P 27 := fun opp => c3863 opp
  have u28 : ¬ P 10 := fun opp => c3797 opp
  have u29 : ¬ P 58 := fun opp => c3879 opp
  have u30 : ¬ P 131 := fun opp => c4057 opp
  have u31 : ¬ P 127 := fun opp => c3911 opp
  have u32 : ¬ P 132 := fun opp => c3907 opp
  have u33 : ¬ P 133 := fun opp => c4063 opp
  have u34 : ¬ P 123 := fun opp => c3912 opp
  have u35 : ¬ P 124 := fun opp => c4058 opp
  have u36 : ¬ P 117 := fun opp => c4059 opp
  have u37 : ¬ P 116 := fun opp => c4056 opp
  have u38 : ¬ P 120 := fun opp => c4055 opp
  have u39 : ¬ P 115 := fun opp => c3950 opp
  have u40 : ¬ P 125 := fun opp => c4061 opp
  have u41 : ¬ P 129 := fun opp => c4062 opp
  have u42 : ¬ P 119 := fun opp => c3949 opp
  have u43 : ¬ P 121 := fun opp => c4060 opp
  have u44 : ¬ P 128 := fun opp => c3908 opp
  have u45 : P 9 := Classical.byContradiction fun opp => c4101 opp
  have u46 : ¬ P 104 := fun opp => c4085 opp
  have u47 : ¬ P 108 := fun opp => c3977 opp
  have u48 : ¬ P 112 := fun opp => c3976 opp
  have u49 : ¬ P 99 := fun opp => c4015 opp
  have u50 : ¬ P 103 := fun opp => c3981 opp
  have u51 : ¬ P 109 := fun opp => c4083 opp
  have u52 : ¬ P 97 := fun opp => c4087 opp
  have u53 : ¬ P 105 := fun opp => c4082 opp
  have u54 : ¬ P 100 := fun opp => c4079 opp
  have u55 : ¬ P 111 := fun opp => c4086 opp
  have u56 : ¬ P 107 := fun opp => c3980 opp
  have u57 : ¬ P 95 := fun opp => c4016 opp
  have u58 : ¬ P 96 := fun opp => c4080 opp
  have u59 : ¬ P 113 := fun opp => c4084 opp
  have u60 : ¬ P 101 := fun opp => c4081 opp
  have u61 : ¬ P 329 := fun opp => c3916 opp
  have u62 : ¬ P 330 := fun opp => c3915 opp
  have u63 : ¬ P 317 := fun opp => c3919 opp
  have u64 : ¬ P 318 := fun opp => c3918 opp
  have u65 : ¬ P 326 := fun opp => c3875 opp
  have u66 : ¬ P 332 := fun opp => c3881 opp
  have u67 : ¬ P 328 := fun opp => c3917 opp
  have u68 : ¬ P 334 := fun opp => c3882 opp
  have u69 : ¬ P 333 := fun opp => c3880 opp
  have u70 : ¬ P 321 := fun opp => c3878 opp
  have u71 : ¬ P 325 := fun opp => c3876 opp
  have u72 : ¬ P 322 := fun opp => c3877 opp
  have u73 : ¬ P 17 := fun opp => c3864 opp
  have u74 : ¬ P 11 := fun opp => c3960 opp
  have u75 : ¬ P 312 := fun opp => c3906 opp
  have u76 : ¬ P 298 := fun opp => c3974 opp
  have u77 : ¬ P 310 := fun opp => c3971 opp
  have u78 : ¬ P 297 := fun opp => c3975 opp
  have u79 : ¬ P 306 := fun opp => c3902 opp
  have u80 : ¬ P 301 := fun opp => c3905 opp
  have u81 : ¬ P 308 := fun opp => c3973 opp
  have u82 : ¬ P 309 := fun opp => c3972 opp
  have u83 : ¬ P 305 := fun opp => c3903 opp
  have u84 : ¬ P 302 := fun opp => c3904 opp
  have u85 : ¬ P 78 := fun opp => c2268 opp arg1 u1
  have u86 : P 82 := Classical.byContradiction fun opp => c3841 u85 opp u10 u27 u29 u25 u21 u12 u17 u20 u2 u3 u4 u5 u6 u7 u8
  have u87 : ¬ P 70 := fun opp => c3739 u86 opp u8
  have u88 : P 74 := Classical.byContradiction fun opp => c3187 u23 u22 u9 u20 u11 u24 u13 u14 u15 u16 opp u18 u19 u10 u87 u21 u12 u29 u17
  have u89 : ¬ P 110 := fun opp => c2161 opp u88 u25
  have u90 : ¬ P 114 := fun opp => c2145 opp u88 u25
  have u91 : ¬ P 130 := fun opp => c2083 opp u88 u73
  have u92 : ¬ P 122 := fun opp => c2119 opp u86 u0
  have u93 : ¬ P 182 := fun opp => c1881 opp u86 u0
  have u94 : ¬ P 30 := fun opp => c1589 arg0 opp u26
  have u95 : ¬ P 257 := fun opp => c3482 opp u94
  have u96 : ¬ P 31 := fun opp => c2951 u27 u95 u28 opp
  have u97 : P 258 := Classical.byContradiction fun opp => c3761 arg1 u29 opp u96
  have u98 : ¬ P 324 := fun opp => c1285 opp arg0 u96
  have u99 : ¬ P 304 := fun opp => c1387 opp arg0 u96
  have u100 : ¬ P 315 := fun opp => c3432 opp u97
  have u101 : ¬ P 319 := fun opp => c3662 opp u97
  have u102 : ¬ P 323 := fun opp => c3659 opp u97
  have u103 : ¬ P 186 := fun opp => c1548 u97 opp u88
  have u104 : ¬ P 106 := fun opp => c3679 opp u88 u97
  have u105 : ¬ P 126 := fun opp => c1550 u97 opp u88
  have u106 : ¬ P 134 := fun opp => c4122 opp u103 u97 u93
  have u107 : P 118 := Classical.byContradiction fun opp => c185 u39 u37 u36 opp u42 u38 u43 u92 u34 u35 u40 u105 u31 u44 u41 u91 u30 u32 u33 u106
  have u108 : ¬ P 98 := fun opp => c2128 u107 opp u45
  have u109 : ¬ P 295 := fun opp => c1429 opp u107 u45
  have u110 : ¬ P 303 := fun opp => c3668 opp u107 u45
  have u111 : ¬ P 299 := fun opp => c3669 opp u107 u45
  have u112 : P 102 := Classical.byContradiction fun opp => c154 u57 u58 u52 u108 u49 u54 u60 opp u50 u46 u53 u104 u56 u47 u51 u89 u55 u48 u59 u90
  have u113 : ¬ P 314 := fun opp => c767 opp u112
  have u114 : ¬ P 313 := fun opp => c769 opp u112
  have u115 : ¬ P 320 := fun opp => c1307 opp u112 u96
  have u116 : P 316 := Classical.byContradiction fun opp => c3262 u61 u71 u72 u70 u100 u102 u101 u68 u67 u66 u65 u64 u69 u63 u62 u115 u98 opp
  have u117 : ¬ P 300 := fun opp => c1329 u116 opp u73
  have u118 : ¬ P 296 := fun opp => c1330 u116 opp u74
  exact c3248 u114 u80 u84 u82 u110 u117 u109 u118 u111 u81 u99 u83 u79 u78 u77 u76 u75 u113

private theorem r4124 (P : Nat → Prop)
    (c3939 : C3939 P)
    (c3930 : C3930 P)
    (c3901 : C3901 P)
    (c3920 : C3920 P)
    (c4031 : C4031 P)
    (c3960 : C3960 P)
    (c4120 : C4120 P)
    (c3925 : C3925 P)
    (c4030 : C4030 P)
    (c3924 : C3924 P)
    (c3921 : C3921 P)
    (c3863 : C3863 P)
    (c3797 : C3797 P)
    (c3879 : C3879 P)
    (c1571 : C1571 P)
    (c4121 : C4121 P)
    (c4123 : C4123 P)
    (c2959 : C2959 P)
    (c3767 : C3767 P)
    (c3481 : C3481 P)
    (c2951 : C2951 P)
    (c3761 : C3761 P)
    : C4124 P := by
  intro arg0
  have u0 : ¬ P 7 := fun opp => c3939 opp
  have u1 : ¬ P 237 := fun opp => c3930 opp
  have u2 : ¬ P 13 := fun opp => c3901 opp
  have u3 : ¬ P 252 := fun opp => c3920 opp
  have u4 : ¬ P 244 := fun opp => c4031 opp
  have u5 : ¬ P 11 := fun opp => c3960 opp
  have u6 : ¬ P 246 := fun opp => c4120 opp
  have u7 : ¬ P 243 := fun opp => c3925 opp
  have u8 : ¬ P 251 := fun opp => c4030 opp
  have u9 : ¬ P 247 := fun opp => c3924 opp
  have u10 : ¬ P 248 := fun opp => c3921 opp
  have u11 : ¬ P 27 := fun opp => c3863 opp
  have u12 : ¬ P 10 := fun opp => c3797 opp
  have u13 : ¬ P 58 := fun opp => c3879 opp
  have u14 : ¬ P 254 := fun opp => c1571 opp arg0 u0
  have u15 : ¬ P 242 := fun opp => c4121 opp arg0
  have u16 : ¬ P 250 := fun opp => c4123 opp arg0
  have u17 : P 238 := Classical.byContradiction fun opp => c2959 opp u1 u7 u4 u9 u10 u8 u3 u6 u14 u15 u16 u2 u5 u12
  have u18 : ¬ P 257 := fun opp => c3767 opp u4 u10 u9 u8 u15 u7 u6 u5 u16 u3 u2
  have u19 : ¬ P 258 := fun opp => c3481 opp u17
  have u20 : ¬ P 31 := fun opp => c2951 u11 u18 u12 opp
  exact c3761 arg0 u13 u19 u20

private theorem r4125 (P : Nat → Prop)
    (c3863 : C3863 P)
    (c4027 : C4027 P)
    (c4026 : C4026 P)
    (c4029 : C4029 P)
    (c4091 : C4091 P)
    (c4088 : C4088 P)
    (c3879 : C3879 P)
    (c4028 : C4028 P)
    (c4071 : C4071 P)
    (c4089 : C4089 P)
    (c4093 : C4093 P)
    (c4070 : C4070 P)
    (c4068 : C4068 P)
    (c4069 : C4069 P)
    (c4090 : C4090 P)
    (c4094 : C4094 P)
    (c4119 : C4119 P)
    (c4092 : C4092 P)
    (c3874 : C3874 P)
    (c4124 : C4124 P)
    (c2892 : C2892 P)
    (c3187 : C3187 P)
    (c834 : C834 P)
    (c2282 : C2282 P)
    (c4098 : C4098 P)
    : C4125 P := by
  intro arg0
  have u0 : ¬ P 27 := fun opp => c3863 opp
  have u1 : ¬ P 68 := fun opp => c4027 opp
  have u2 : ¬ P 72 := fun opp => c4026 opp
  have u3 : ¬ P 63 := fun opp => c4029 opp
  have u4 : ¬ P 71 := fun opp => c4091 opp
  have u5 : ¬ P 57 := fun opp => c4088 opp
  have u6 : ¬ P 58 := fun opp => c3879 opp
  have u7 : ¬ P 67 := fun opp => c4028 opp
  have u8 : ¬ P 55 := fun opp => c4071 opp
  have u9 : ¬ P 73 := fun opp => c4089 opp
  have u10 : ¬ P 65 := fun opp => c4093 opp
  have u11 : ¬ P 59 := fun opp => c4070 opp
  have u12 : ¬ P 60 := fun opp => c4068 opp
  have u13 : ¬ P 56 := fun opp => c4069 opp
  have u14 : ¬ P 64 := fun opp => c4090 opp
  have u15 : ¬ P 69 := fun opp => c4094 opp
  have u16 : ¬ P 66 := fun opp => c4119 opp
  have u17 : ¬ P 61 := fun opp => c4092 opp
  have u18 : ¬ P 16 := fun opp => c3874 opp
  have u19 : ¬ P 38 := fun opp => c4124 opp
  have u20 : ¬ P 70 := fun opp => c2892 opp arg0 u19 u0
  have u21 : P 74 := Classical.byContradiction fun opp => c3187 u2 u3 u17 u5 u15 u1 u13 u12 u11 u10 opp u8 u7 u16 u20 u4 u14 u6 u9
  have u22 : ¬ P 54 := fun opp => c834 u21 opp
  have u23 : ¬ P 50 := fun opp => c2282 u21 opp u18
  exact c4098 arg0 u23 u22 u19

private theorem r4126 (P : Nat → Prop)
    (c4125 : C4125 P)
    (c800 : C800 P)
    : C4126 P := by
  intro arg0
  have u0 : P 46 := Classical.byContradiction fun opp => c4125 opp
  exact c800 arg0 u0

private theorem r4127 (P : Nat → Prop)
    (c4125 : C4125 P)
    (c809 : C809 P)
    : C4127 P := by
  intro arg0
  have u0 : P 46 := Classical.byContradiction fun opp => c4125 opp
  exact c809 arg0 u0

private theorem r4128 (P : Nat → Prop)
    (c4125 : C4125 P)
    (c3889 : C3889 P)
    (c1485 : C1485 P)
    : C4128 P := by
  intro arg0
  have u0 : P 46 := Classical.byContradiction fun opp => c4125 opp
  have u1 : ¬ P 22 := fun opp => c3889 opp
  exact c1485 arg0 u0 u1

private theorem r4129 (P : Nat → Prop)
    (c4125 : C4125 P)
    (c3926 : C3926 P)
    (c1570 : C1570 P)
    : C4129 P := by
  intro arg0
  have u0 : P 46 := Classical.byContradiction fun opp => c4125 opp
  have u1 : ¬ P 21 := fun opp => c3926 opp
  exact c1570 arg0 u0 u1

private theorem r4133 (P : Nat → Prop)
    (c4125 : C4125 P)
    (c3960 : C3960 P)
    (c3901 : C3901 P)
    (c2803 : C2803 P)
    : C4133 P := by
  intro arg0
  have u0 : P 46 := Classical.byContradiction fun opp => c4125 opp
  have u1 : ¬ P 11 := fun opp => c3960 opp
  have u2 : ¬ P 13 := fun opp => c3901 opp
  exact c2803 arg0 u0 u1 u2

private theorem r4134 (P : Nat → Prop)
    (c4133 : C4133 P)
    (c4092 : C4092 P)
    (c4119 : C4119 P)
    (c4094 : C4094 P)
    (c4090 : C4090 P)
    (c4069 : C4069 P)
    (c4068 : C4068 P)
    (c4070 : C4070 P)
    (c4093 : C4093 P)
    (c4089 : C4089 P)
    (c4071 : C4071 P)
    (c4028 : C4028 P)
    (c3879 : C3879 P)
    (c4088 : C4088 P)
    (c4091 : C4091 P)
    (c4029 : C4029 P)
    (c4026 : C4026 P)
    (c4027 : C4027 P)
    (c3187 : C3187 P)
    : C4134 P := by
  intro arg0
  have u0 : ¬ P 70 := fun opp => c4133 opp
  have u1 : ¬ P 61 := fun opp => c4092 opp
  have u2 : ¬ P 66 := fun opp => c4119 opp
  have u3 : ¬ P 69 := fun opp => c4094 opp
  have u4 : ¬ P 64 := fun opp => c4090 opp
  have u5 : ¬ P 56 := fun opp => c4069 opp
  have u6 : ¬ P 60 := fun opp => c4068 opp
  have u7 : ¬ P 59 := fun opp => c4070 opp
  have u8 : ¬ P 65 := fun opp => c4093 opp
  have u9 : ¬ P 73 := fun opp => c4089 opp
  have u10 : ¬ P 55 := fun opp => c4071 opp
  have u11 : ¬ P 67 := fun opp => c4028 opp
  have u12 : ¬ P 58 := fun opp => c3879 opp
  have u13 : ¬ P 57 := fun opp => c4088 opp
  have u14 : ¬ P 71 := fun opp => c4091 opp
  have u15 : ¬ P 63 := fun opp => c4029 opp
  have u16 : ¬ P 72 := fun opp => c4026 opp
  have u17 : ¬ P 68 := fun opp => c4027 opp
  exact c3187 u16 u15 u1 u13 u3 u17 u5 u6 u7 u8 arg0 u10 u11 u2 u0 u14 u4 u12 u9

private theorem r4137 (P : Nat → Prop)
    (c4134 : C4134 P)
    (c3864 : C3864 P)
    (c2083 : C2083 P)
    : C4137 P := by
  intro arg0
  have u0 : P 74 := Classical.byContradiction fun opp => c4134 opp
  have u1 : ¬ P 17 := fun opp => c3864 opp
  exact c2083 arg0 u0 u1

private theorem r4138 (P : Nat → Prop)
    (c4134 : C4134 P)
    (c3874 : C3874 P)
    (c2145 : C2145 P)
    : C4138 P := by
  intro arg0
  have u0 : P 74 := Classical.byContradiction fun opp => c4134 opp
  have u1 : ¬ P 16 := fun opp => c3874 opp
  exact c2145 arg0 u0 u1

private theorem r4139 (P : Nat → Prop)
    (c4134 : C4134 P)
    (c3874 : C3874 P)
    (c2161 : C2161 P)
    : C4139 P := by
  intro arg0
  have u0 : P 74 := Classical.byContradiction fun opp => c4134 opp
  have u1 : ¬ P 16 := fun opp => c3874 opp
  exact c2161 arg0 u0 u1

private theorem r4141 (P : Nat → Prop)
    (c3900 : C3900 P)
    (c3797 : C3797 P)
    (c3863 : C3863 P)
    (c4134 : C4134 P)
    (c3864 : C3864 P)
    (c3873 : C3873 P)
    (c3899 : C3899 P)
    (c3970 : C3970 P)
    (c3913 : C3913 P)
    (c3969 : C3969 P)
    (c3887 : C3887 P)
    (c3888 : C3888 P)
    (c3884 : C3884 P)
    (c3883 : C3883 P)
    (c3910 : C3910 P)
    (c3914 : C3914 P)
    (c4128 : C4128 P)
    (c3909 : C3909 P)
    (c419 : C419 P)
    (c413 : C413 P)
    (c431 : C431 P)
    (c425 : C425 P)
    (c407 : C407 P)
    (c2915 : C2915 P)
    (c2916 : C2916 P)
    (c1507 : C1507 P)
    (c2611 : C2611 P)
    (c2615 : C2615 P)
    (c402 : C402 P)
    : C4141 P := by
  intro arg0 arg1
  have u0 : ¬ P 12 := fun opp => c3900 opp
  have u1 : ¬ P 10 := fun opp => c3797 opp
  have u2 : ¬ P 27 := fun opp => c3863 opp
  have u3 : P 74 := Classical.byContradiction fun opp => c4134 opp
  have u4 : ¬ P 17 := fun opp => c3864 opp
  have u5 : ¬ P 14 := fun opp => c3873 opp
  have u6 : ¬ P 8 := fun opp => c3899 opp
  have u7 : ¬ P 264 := fun opp => c3970 opp
  have u8 : ¬ P 259 := fun opp => c3913 opp
  have u9 : ¬ P 271 := fun opp => c3969 opp
  have u10 : ¬ P 267 := fun opp => c3887 opp
  have u11 : ¬ P 263 := fun opp => c3888 opp
  have u12 : ¬ P 268 := fun opp => c3884 opp
  have u13 : ¬ P 272 := fun opp => c3883 opp
  have u14 : ¬ P 256 := fun opp => c3910 opp
  have u15 : ¬ P 255 := fun opp => c3914 opp
  have u16 : ¬ P 274 := fun opp => c4128 opp
  have u17 : ¬ P 260 := fun opp => c3909 opp
  have u18 : ¬ P 265 := fun opp => c419 opp u1 u0 u5 u4 arg1
  have u19 : ¬ P 261 := fun opp => c413 opp u1 u0 u5 u4 arg1
  have u20 : ¬ P 273 := fun opp => c431 opp u1 u0 u5 u4 arg1
  have u21 : ¬ P 269 := fun opp => c425 opp u1 u0 u5 u4 arg1
  have u22 : ¬ P 257 := fun opp => c407 opp u1 u0 u5 u4 arg1
  have u23 : ¬ P 82 := fun opp => c2915 opp u16 arg0 arg1
  have u24 : P 78 := Classical.byContradiction fun opp => c2916 u3 u23 opp u2
  have u25 : ¬ P 270 := fun opp => c1507 opp u24 u6
  have u26 : ¬ P 266 := fun opp => c2611 opp u24 u6 u4
  have u27 : ¬ P 262 := fun opp => c2615 opp u24 u6 u5
  exact c402 u15 u14 u22 arg0 u8 u17 u19 u27 u11 u7 u18 u26 u10 u12 u21 u25 u9 u13 u20 u16

theorem deriveD19 (P : Nat → Prop)
    (hB1 : B1 P)
    (hB17 : B17 P)
    (hB18 : B18 P)
    (hB2 : B2 P)
    (hB28 : B28 P)
    (hB29 : B29 P)
    (hB3 : B3 P)
    (hB30 : B30 P)
    (hB31 : B31 P)
    (hB32 : B32 P)
    (hB33 : B33 P)
    (hB34 : B34 P)
    (hB35 : B35 P)
    (hB36 : B36 P)
    (hB4 : B4 P)
    (hB40 : B40 P)
    (hB41 : B41 P)
    (hB46 : B46 P)
    (hB47 : B47 P)
    (hB48 : B48 P)
    (hB50 : B50 P)
    (hB51 : B51 P)
    (hB55 : B55 P)
    (hB58 : B58 P)
    (hB59 : B59 P)
    (hB61 : B61 P)
    (hB62 : B62 P)
    (hB63 : B63 P)
    (hB8 : B8 P)
    (hB9 : B9 P)
    (hD0 : D0 P)
    (hD1 : D1 P)
    (hD10 : D10 P)
    (hD11 : D11 P)
    (hD12 : D12 P)
    (hD13 : D13 P)
    (hD14 : D14 P)
    (hD15 : D15 P)
    (hD16 : D16 P)
    (hD17 : D17 P)
    (hD18 : D18 P)
    (hD2 : D2 P)
    (hD3 : D3 P)
    (hD7 : D7 P)
    (hD8 : D8 P)
    : D19 P := by
  have c4089 := r4089 P hD18.c4047 hD14.c3804 hD16.c3926 hD17.c3992 hD16.c3960 hB2.c121
  have c4090 := r4090 P hD18.c4047 hD14.c3804 hD16.c3926 hD17.c3992 hD16.c3960 hB2.c108
  have c4091 := r4091 P hD18.c4047 hD14.c3804 hD16.c3926 hD17.c3992 hD16.c3960 hB2.c118
  have c4092 := r4092 P hD18.c4047 hD14.c3804 hD16.c3960 hD17.c3992 hD2.c2994
  have c4093 := r4093 P hD18.c4047 hD14.c3804 hD16.c3960 hD17.c3992 hD2.c2995
  have c4094 := r4094 P hD18.c4047 hD14.c3804 hD16.c3960 hD17.c3992 hD2.c2996
  have c4095 := r4095 P hD16.c3939 hD15.c3899 hD16.c3938 hD15.c3900 hD17.c4006 hD17.c4007 hD17.c4008 hD17.c4009 hD17.c4010 hD18.c4088 c4089 c4090 c4091 hD15.c3874 hD17.c3984 hD16.c3930 hD15.c3901 hD16.c3924 hD16.c3920 hD17.c4030 hD16.c3921 hD16.c3960 hD17.c4031 hD16.c3925 hD15.c3863 hD13.c3797 hD15.c3879 hD12.c3757 hB34.c1571 hB50.c2268 hD14.c3841 hB35.c1585 hB59.c2664 hD12.c3767 hD1.c2959 hD1.c2951 hD11.c3481 hD12.c3761
  have c4096 := r4096 P hD15.c3874 hD16.c3926 hD17.c3984 hD13.c3797 hD16.c3930 hD15.c3901 hD16.c3924 hD16.c3920 hD17.c4030 hD16.c3921 hD16.c3960 hD17.c4031 hD16.c3925 hD18.c4085 hD17.c3977 hD17.c3976 hD17.c4015 hD17.c3981 hD18.c4083 hD18.c4087 hD18.c4082 hD18.c4079 hD18.c4086 hD17.c3980 hD17.c4016 hD18.c4080 hD18.c4084 hD18.c4081 hB34.c1570 hB48.c2161 hB47.c2145 hB35.c1585 hB59.c2664 hB61.c2772 hB61.c2777 hD1.c2959 hB3.c154 hB36.c1649
  have c4097 := r4097 P hD15.c3874 hD16.c3926 hD15.c3863 hD14.c3801 hD14.c3804 hD18.c4085 hD17.c3977 hD17.c3976 hD17.c4015 hD17.c3981 hD18.c4083 hD18.c4087 hD18.c4082 hD18.c4079 hD18.c4086 hD17.c3980 hD17.c4016 hD18.c4080 hD18.c4084 hD18.c4081 hD17.c3984 hD13.c3797 hD16.c3930 hD15.c3901 hD16.c3924 hD16.c3920 hD17.c4030 hD16.c3921 hD16.c3960 hD17.c4031 hD16.c3925 hB48.c2161 hB47.c2145 hB34.c1570 c4096 hD0.c2916 hB63.c2876 hB61.c2778 hB58.c2644 hB3.c154 hB36.c1622 hB36.c1649 hD1.c2959
  have c4098 := r4098 P hD14.c3804 hD15.c3899 hD15.c3879 hD15.c3863 hD18.c4037 hD17.c4035 hD14.c3802 hD14.c3809 hD14.c3805 hD13.c3799 hD13.c3800 hD14.c3808 hD17.c4034 hD14.c3803 hD18.c4036 hD18.c4038 hD14.c3806 hD14.c3810 hD14.c3807 hB1.c61 hD12.c3758 hB62.c2798
  have c4099 := r4099 P hD15.c3879 hD15.c3863 hD15.c3874 c4095 hD12.c3757 hB18.c834 hB50.c2282 c4097 c4098
  have c4100 := r4100 P hD15.c3863 hD16.c3960 hD15.c3901 c4092 c4094 c4090 hD18.c4069 hD18.c4068 hD18.c4070 c4093 c4089 hD18.c4071 hD17.c4028 hD15.c3879 hD18.c4088 c4091 hD17.c4029 hD17.c4026 hD17.c4027 c4095 c4099 hD7.c3187 hB62.c2803 hD0.c2892
  have c4101 := r4101 P hD15.c3901 hD15.c3874 hD15.c3899 hD16.c3956 hD18.c4059 hD16.c3955 hD16.c3954 hD15.c3864 hD16.c3953 hD13.c3797 hD15.c3879 hD16.c3926 c4100 hD11.c3553 hB40.c1814 hD12.c3718 hD12.c3720 hD3.c3023 hD2.c2981 hD0.c2918
  have c4116 := r4116 P c4101 hD15.c3901 hD18.c4047 hB55.c2483
  have c4118 := r4118 P c4101 hD17.c3992 hD15.c3874 hB55.c2486
  have c4119 := r4119 P hD15.c3901 hD15.c3874 hD18.c4059 hD13.c3797 hD13.c3798 hD16.c3938 hD16.c3957 hD16.c3954 hD16.c3953 hD16.c3955 hD15.c3899 hD16.c3956 hD15.c3864 hD15.c3863 hD15.c3879 hD17.c3991 hD11.c3553 hB40.c1814 hB51.c2311 hD12.c3718 hD12.c3720 hD3.c3023 hD1.c2927 hD0.c2894 hD12.c3761 hB34.c1549
  have c4120 := r4120 P c4119 hD15.c3879 hD15.c3863 hD12.c3757
  have c4121 := r4121 P hD17.c4010 hD17.c4009 hD17.c4008 hD17.c4007 hD17.c4006 hD15.c3900 c4092 c4119 c4094 c4090 hD18.c4069 hD18.c4068 hD18.c4070 c4093 c4089 hD18.c4071 hD17.c4028 hD18.c4088 c4091 hD17.c4029 hD17.c4026 hD17.c4027 hD15.c3874 hD17.c3984 hD16.c3960 hD18.c4085 hD17.c3977 hD17.c3976 hD17.c4015 hD17.c3981 hD18.c4083 hD18.c4087 hD18.c4082 hD18.c4079 hD18.c4086 hD17.c3980 hD17.c4016 hD18.c4080 hD18.c4084 hD18.c4081 c4101 hD15.c3863 hD13.c3797 hD15.c3879 hD17.c3991 hD18.c4057 hD16.c3911 hD16.c3907 hD18.c4063 hD16.c3912 hD18.c4058 hD18.c4059 hD18.c4056 hD18.c4055 hD16.c3950 hD18.c4061 hD18.c4062 hD16.c3949 hD18.c4060 hD16.c3908 hD15.c3889 hD13.c3798 hD16.c3938 hD16.c3957 hD16.c3954 hD16.c3953 hD16.c3955 hD15.c3899 hD16.c3956 hD15.c3864 hB50.c2268 hD14.c3841 hD12.c3739 hD7.c3187 hB48.c2161 hB47.c2145 hB46.c2083 hB47.c2119 hB41.c1881 hB36.c1622 hB36.c1623 hB36.c1626 hB3.c154 hD11.c3482 hB47.c2128 hD1.c2951 hD12.c3761 hB34.c1549 hB34.c1548 hB34.c1550 hB4.c185 hB40.c1812 hB34.c1547 hD1.c2927
  have c4122 := r4122 P hD17.c3991 hD15.c3889 hD13.c3798 hD16.c3938 hD16.c3957 hD16.c3954 hD16.c3953 hD16.c3955 hD15.c3899 hD16.c3956 hD15.c3864 hB34.c1549 hB40.c1812 hB34.c1547 hD1.c2927
  have c4123 := r4123 P hD17.c3984 hD15.c3899 hD17.c4010 hD17.c4009 hD17.c4008 hD17.c4007 hD17.c4006 hD15.c3900 hD16.c3938 c4092 c4119 c4094 c4090 hD18.c4069 hD18.c4068 hD18.c4070 c4093 c4089 hD18.c4071 hD17.c4028 hD18.c4088 c4091 hD17.c4029 hD17.c4026 hD17.c4027 hD15.c3874 hD15.c3901 hD15.c3863 hD13.c3797 hD15.c3879 hD18.c4057 hD16.c3911 hD16.c3907 hD18.c4063 hD16.c3912 hD18.c4058 hD18.c4059 hD18.c4056 hD18.c4055 hD16.c3950 hD18.c4061 hD18.c4062 hD16.c3949 hD18.c4060 hD16.c3908 c4101 hD18.c4085 hD17.c3977 hD17.c3976 hD17.c4015 hD17.c3981 hD18.c4083 hD18.c4087 hD18.c4082 hD18.c4079 hD18.c4086 hD17.c3980 hD17.c4016 hD18.c4080 hD18.c4084 hD18.c4081 hD16.c3916 hD16.c3915 hD16.c3919 hD16.c3918 hD15.c3875 hD15.c3881 hD16.c3917 hD15.c3882 hD15.c3880 hD15.c3878 hD15.c3876 hD15.c3877 hD15.c3864 hD16.c3960 hD16.c3906 hD17.c3974 hD17.c3971 hD17.c3975 hD15.c3902 hD16.c3905 hD17.c3973 hD17.c3972 hD15.c3903 hD16.c3904 hB50.c2268 hD14.c3841 hD12.c3739 hD7.c3187 hB48.c2161 hB47.c2145 hB46.c2083 hB47.c2119 hB41.c1881 hB35.c1589 hD11.c3482 hD1.c2951 hD12.c3761 hB28.c1285 hB30.c1387 hD10.c3432 hD12.c3662 hD12.c3659 hB34.c1548 hD12.c3679 hB34.c1550 c4122 hB4.c185 hB47.c2128 hB31.c1429 hD12.c3668 hD12.c3669 hB3.c154 hB17.c767 hB17.c769 hB29.c1307 hD8.c3262 hB29.c1329 hB29.c1330 hD7.c3248
  have c4124 := r4124 P hD16.c3939 hD16.c3930 hD15.c3901 hD16.c3920 hD17.c4031 hD16.c3960 c4120 hD16.c3925 hD17.c4030 hD16.c3924 hD16.c3921 hD15.c3863 hD13.c3797 hD15.c3879 hB34.c1571 c4121 c4123 hD1.c2959 hD12.c3767 hD11.c3481 hD1.c2951 hD12.c3761
  have c4125 := r4125 P hD15.c3863 hD17.c4027 hD17.c4026 hD17.c4029 c4091 hD18.c4088 hD15.c3879 hD17.c4028 hD18.c4071 c4089 c4093 hD18.c4070 hD18.c4068 hD18.c4069 c4090 c4094 c4119 c4092 hD15.c3874 c4124 hD0.c2892 hD7.c3187 hB18.c834 hB50.c2282 c4098
  have c4126 := r4126 P c4125 hB17.c800
  have c4127 := r4127 P c4125 hB17.c809
  have c4128 := r4128 P c4125 hD15.c3889 hB32.c1485
  have c4129 := r4129 P c4125 hD16.c3926 hB34.c1570
  have c4133 := r4133 P c4125 hD16.c3960 hD15.c3901 hB62.c2803
  have c4134 := r4134 P c4133 c4092 c4119 c4094 c4090 hD18.c4069 hD18.c4068 hD18.c4070 c4093 c4089 hD18.c4071 hD17.c4028 hD15.c3879 hD18.c4088 c4091 hD17.c4029 hD17.c4026 hD17.c4027 hD7.c3187
  have c4137 := r4137 P c4134 hD15.c3864 hB46.c2083
  have c4138 := r4138 P c4134 hD15.c3874 hB47.c2145
  have c4139 := r4139 P c4134 hD15.c3874 hB48.c2161
  have c4141 := r4141 P hD15.c3900 hD13.c3797 hD15.c3863 c4134 hD15.c3864 hD15.c3873 hD15.c3899 hD17.c3970 hD16.c3913 hD17.c3969 hD15.c3887 hD15.c3888 hD15.c3884 hD15.c3883 hD16.c3910 hD16.c3914 c4128 hD16.c3909 hB9.c419 hB9.c413 hB9.c431 hB9.c425 hB9.c407 hD0.c2915 hD0.c2916 hB33.c1507 hB58.c2611 hB58.c2615 hB8.c402
  exact ⟨c4089, c4090, c4091, c4092, c4093, c4094, c4095, c4096, c4097, c4098, c4099, c4100, c4101, c4116, c4118, c4119, c4120, c4121, c4122, c4123, c4124, c4125, c4126, c4127, c4128, c4129, c4133, c4134, c4137, c4138, c4139, c4141⟩
end E827Upper.Ordinary.RUP
