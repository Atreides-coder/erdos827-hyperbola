module

public import Proof.E827UpperOrderGlobalRUPTypes

@[expose] public section

/-! Unit propagation, reconstructed from the LRAT hints. -/
namespace E827Upper.Ordinary.RUP
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option linter.unusedVariables false

private theorem r4142 (P : Nat → Prop)
    (c3865 : C3865 P)
    (c3889 : C3889 P)
    (c3991 : C3991 P)
    (c4032 : C4032 P)
    (c4116 : C4116 P)
    (c4118 : C4118 P)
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
    (c3879 : C3879 P)
    (c4119 : C4119 P)
    (c4125 : C4125 P)
    (c3938 : C3938 P)
    (c3957 : C3957 P)
    (c3954 : C3954 P)
    (c3953 : C3953 P)
    (c4126 : C4126 P)
    (c3955 : C3955 P)
    (c3899 : C3899 P)
    (c3956 : C3956 P)
    (c3864 : C3864 P)
    (c4139 : C4139 P)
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
    (c4138 : C4138 P)
    (c4080 : C4080 P)
    (c4084 : C4084 P)
    (c4081 : C4081 P)
    (c4057 : C4057 P)
    (c3911 : C3911 P)
    (c3907 : C3907 P)
    (c4063 : C4063 P)
    (c3912 : C3912 P)
    (c4058 : C4058 P)
    (c4137 : C4137 P)
    (c4059 : C4059 P)
    (c4056 : C4056 P)
    (c4055 : C4055 P)
    (c3950 : C3950 P)
    (c4061 : C4061 P)
    (c4062 : C4062 P)
    (c3949 : C3949 P)
    (c4060 : C4060 P)
    (c3908 : C3908 P)
    (c3984 : C3984 P)
    (c4134 : C4134 P)
    (c3798 : C3798 P)
    (c4074 : C4074 P)
    (c3992 : C3992 P)
    (c4127 : C4127 P)
    (c4073 : C4073 P)
    (c4072 : C4072 P)
    (c3939 : C3939 P)
    (c4075 : C4075 P)
    (c3874 : C3874 P)
    (c4076 : C4076 P)
    (c4101 : C4101 P)
    (c3797 : C3797 P)
    (c3930 : C3930 P)
    (c4120 : C4120 P)
    (c4129 : C4129 P)
    (c3901 : C3901 P)
    (c3924 : C3924 P)
    (c3920 : C3920 P)
    (c4030 : C4030 P)
    (c3921 : C3921 P)
    (c4031 : C4031 P)
    (c3925 : C3925 P)
    (c3863 : C3863 P)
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
    (c580 : C580 P)
    (c583 : C583 P)
    (c586 : C586 P)
    (c4141 : C4141 P)
    (c750 : C750 P)
    (c3481 : C3481 P)
    (c1549 : C1549 P)
    (c1114 : C1114 P)
    (c1548 : C1548 P)
    (c3679 : C3679 P)
    (c1550 : C1550 P)
    (c2924 : C2924 P)
    (c3841 : C3841 P)
    (c1881 : C1881 P)
    (c2119 : C2119 P)
    (c2776 : C2776 P)
    (c2927 : C2927 P)
    (c4122 : C4122 P)
    (c154 : C154 P)
    (c3552 : C3552 P)
    (c185 : C185 P)
    (c767 : C767 P)
    (c769 : C769 P)
    (c1623 : C1623 P)
    (c1961 : C1961 P)
    (c1972 : C1972 P)
    (c2961 : C2961 P)
    (c1429 : C1429 P)
    (c3668 : C3668 P)
    (c3669 : C3669 P)
    (c2959 : C2959 P)
    (c1409 : C1409 P)
    (c2595 : C2595 P)
    (c1387 : C1387 P)
    (c3248 : C3248 P)
    : C4142 P := by
  intro arg0
  have u0 : ¬ P 24 := fun opp => c3865 opp
  have u1 : ¬ P 22 := fun opp => c3889 opp
  have u2 : ¬ P 3 := fun opp => c3991 opp
  have u3 : ¬ P 357 := fun opp => c4032 opp
  have u4 : ¬ P 365 := fun opp => c4116 opp
  have u5 : ¬ P 361 := fun opp => c4118 opp
  have u6 : ¬ P 12 := fun opp => c3900 opp
  have u7 : ¬ P 77 := fun opp => c4006 opp
  have u8 : ¬ P 81 := fun opp => c4007 opp
  have u9 : ¬ P 85 := fun opp => c4008 opp
  have u10 : ¬ P 89 := fun opp => c4009 opp
  have u11 : ¬ P 93 := fun opp => c4010 opp
  have u12 : ¬ P 57 := fun opp => c4088 opp
  have u13 : ¬ P 73 := fun opp => c4089 opp
  have u14 : ¬ P 64 := fun opp => c4090 opp
  have u15 : ¬ P 71 := fun opp => c4091 opp
  have u16 : ¬ P 58 := fun opp => c3879 opp
  have u17 : ¬ P 66 := fun opp => c4119 opp
  have u18 : P 46 := Classical.byContradiction fun opp => c4125 opp
  have u19 : ¬ P 6 := fun opp => c3938 opp
  have u20 : ¬ P 177 := fun opp => c3957 opp
  have u21 : ¬ P 185 := fun opp => c3954 opp
  have u22 : ¬ P 181 := fun opp => c3953 opp
  have u23 : ¬ P 194 := fun opp => c4126 opp
  have u24 : ¬ P 189 := fun opp => c3955 opp
  have u25 : ¬ P 8 := fun opp => c3899 opp
  have u26 : ¬ P 193 := fun opp => c3956 opp
  have u27 : ¬ P 17 := fun opp => c3864 opp
  have u28 : ¬ P 110 := fun opp => c4139 opp
  have u29 : ¬ P 104 := fun opp => c4085 opp
  have u30 : ¬ P 108 := fun opp => c3977 opp
  have u31 : ¬ P 112 := fun opp => c3976 opp
  have u32 : ¬ P 99 := fun opp => c4015 opp
  have u33 : ¬ P 103 := fun opp => c3981 opp
  have u34 : ¬ P 109 := fun opp => c4083 opp
  have u35 : ¬ P 97 := fun opp => c4087 opp
  have u36 : ¬ P 105 := fun opp => c4082 opp
  have u37 : ¬ P 100 := fun opp => c4079 opp
  have u38 : ¬ P 111 := fun opp => c4086 opp
  have u39 : ¬ P 107 := fun opp => c3980 opp
  have u40 : ¬ P 95 := fun opp => c4016 opp
  have u41 : ¬ P 114 := fun opp => c4138 opp
  have u42 : ¬ P 96 := fun opp => c4080 opp
  have u43 : ¬ P 113 := fun opp => c4084 opp
  have u44 : ¬ P 101 := fun opp => c4081 opp
  have u45 : ¬ P 131 := fun opp => c4057 opp
  have u46 : ¬ P 127 := fun opp => c3911 opp
  have u47 : ¬ P 132 := fun opp => c3907 opp
  have u48 : ¬ P 133 := fun opp => c4063 opp
  have u49 : ¬ P 123 := fun opp => c3912 opp
  have u50 : ¬ P 124 := fun opp => c4058 opp
  have u51 : ¬ P 130 := fun opp => c4137 opp
  have u52 : ¬ P 117 := fun opp => c4059 opp
  have u53 : ¬ P 116 := fun opp => c4056 opp
  have u54 : ¬ P 120 := fun opp => c4055 opp
  have u55 : ¬ P 115 := fun opp => c3950 opp
  have u56 : ¬ P 125 := fun opp => c4061 opp
  have u57 : ¬ P 129 := fun opp => c4062 opp
  have u58 : ¬ P 119 := fun opp => c3949 opp
  have u59 : ¬ P 121 := fun opp => c4060 opp
  have u60 : ¬ P 128 := fun opp => c3908 opp
  have u61 : ¬ P 20 := fun opp => c3984 opp
  have u62 : P 74 := Classical.byContradiction fun opp => c4134 opp
  have u63 : ¬ P 4 := fun opp => c3798 opp
  have u64 : ¬ P 169 := fun opp => c4074 opp
  have u65 : ¬ P 5 := fun opp => c3992 opp
  have u66 : ¬ P 174 := fun opp => c4127 opp
  have u67 : ¬ P 165 := fun opp => c4073 opp
  have u68 : ¬ P 161 := fun opp => c4072 opp
  have u69 : ¬ P 7 := fun opp => c3939 opp
  have u70 : ¬ P 173 := fun opp => c4075 opp
  have u71 : ¬ P 16 := fun opp => c3874 opp
  have u72 : ¬ P 157 := fun opp => c4076 opp
  have u73 : P 9 := Classical.byContradiction fun opp => c4101 opp
  have u74 : ¬ P 10 := fun opp => c3797 opp
  have u75 : ¬ P 237 := fun opp => c3930 opp
  have u76 : ¬ P 246 := fun opp => c4120 opp
  have u77 : ¬ P 254 := fun opp => c4129 opp
  have u78 : ¬ P 13 := fun opp => c3901 opp
  have u79 : ¬ P 247 := fun opp => c3924 opp
  have u80 : ¬ P 252 := fun opp => c3920 opp
  have u81 : ¬ P 251 := fun opp => c4030 opp
  have u82 : ¬ P 248 := fun opp => c3921 opp
  have u83 : ¬ P 244 := fun opp => c4031 opp
  have u84 : ¬ P 243 := fun opp => c3925 opp
  have u85 : ¬ P 27 := fun opp => c3863 opp
  have u86 : ¬ P 11 := fun opp => c3960 opp
  have u87 : ¬ P 312 := fun opp => c3906 opp
  have u88 : ¬ P 298 := fun opp => c3974 opp
  have u89 : ¬ P 310 := fun opp => c3971 opp
  have u90 : ¬ P 297 := fun opp => c3975 opp
  have u91 : ¬ P 306 := fun opp => c3902 opp
  have u92 : ¬ P 301 := fun opp => c3905 opp
  have u93 : ¬ P 308 := fun opp => c3973 opp
  have u94 : ¬ P 309 := fun opp => c3972 opp
  have u95 : ¬ P 305 := fun opp => c3903 opp
  have u96 : ¬ P 302 := fun opp => c3904 opp
  have u97 : ¬ P 369 := fun opp => c580 opp u61 u1 u0 u85 arg0
  have u98 : ¬ P 371 := fun opp => c583 opp u61 u1 u0 u85 arg0
  have u99 : ¬ P 373 := fun opp => c586 opp u61 u1 u0 u85 arg0
  have u100 : P 258 := Classical.byContradiction fun opp => c4141 opp arg0
  have u101 : ¬ P 358 := fun opp => c750 opp u100
  have u102 : ¬ P 238 := fun opp => c3481 u100 opp
  have u103 : ¬ P 178 := fun opp => c1549 u100 opp u2
  have u104 : ¬ P 362 := fun opp => c1114 opp u100 u61
  have u105 : ¬ P 186 := fun opp => c1548 u100 opp u62
  have u106 : ¬ P 106 := fun opp => c3679 opp u62 u100
  have u107 : ¬ P 126 := fun opp => c1550 u100 opp u62
  have u108 : ¬ P 78 := fun opp => c2924 opp u104 u101 u5 u99 u98 u97 u4 u3 u85
  have u109 : P 82 := Classical.byContradiction fun opp => c3841 u108 opp u17 u85 u16 u71 u15 u14 u13 u12 u11 u10 u9 u8 u7 u6 u19
  have u110 : ¬ P 182 := fun opp => c1881 opp u109 u61
  have u111 : ¬ P 122 := fun opp => c2119 opp u109 u61
  have u112 : ¬ P 98 := fun opp => c2776 opp u109 u18 u73
  have u113 : P 190 := Classical.byContradiction fun opp => c2927 u27 u24 opp u26 u23 u25 u20 u103 u22 u110 u21 u105 u19 u63
  have u114 : ¬ P 134 := fun opp => c4122 opp u105 u100 u110
  have u115 : P 102 := Classical.byContradiction fun opp => c154 u40 u42 u35 u112 u32 u37 u44 opp u33 u29 u36 u106 u39 u30 u34 u28 u38 u31 u43 u41
  have u116 : ¬ P 170 := fun opp => c3552 u113 opp
  have u117 : P 118 := Classical.byContradiction fun opp => c185 u55 u53 u52 opp u58 u54 u59 u111 u49 u50 u56 u107 u46 u60 u57 u51 u45 u47 u48 u114
  have u118 : ¬ P 314 := fun opp => c767 opp u115
  have u119 : ¬ P 313 := fun opp => c769 opp u115
  have u120 : ¬ P 242 := fun opp => c1623 opp u115 u86
  have u121 : ¬ P 162 := fun opp => c1961 opp u115 u61
  have u122 : ¬ P 158 := fun opp => c1972 opp u115 u62
  have u123 : P 166 := Classical.byContradiction fun opp => c2961 u71 u72 u121 u64 u116 u70 u66 u69 u68 u67 opp u65 u122 u63
  have u124 : ¬ P 295 := fun opp => c1429 opp u117 u73
  have u125 : ¬ P 303 := fun opp => c3668 opp u117 u73
  have u126 : ¬ P 299 := fun opp => c3669 opp u117 u73
  have u127 : P 250 := Classical.byContradiction fun opp => c2959 u102 u75 u84 u83 u79 u82 u81 u80 u76 u77 u120 opp u78 u86 u74
  have u128 : ¬ P 300 := fun opp => c1409 opp u123 u85
  have u129 : ¬ P 296 := fun opp => c2595 opp u113 u123 u86
  have u130 : ¬ P 304 := fun opp => c1387 opp u127 arg0
  exact c3248 u119 u92 u96 u94 u125 u128 u124 u129 u126 u93 u130 u95 u91 u90 u89 u88 u87 u118

private theorem r4148 (P : Nat → Prop)
    (c4142 : C4142 P)
    (c3797 : C3797 P)
    (c3863 : C3863 P)
    (c2951 : C2951 P)
    : C4148 P := by
  intro arg0
  have u0 : P 31 := Classical.byContradiction fun opp => c4142 opp
  have u1 : ¬ P 10 := fun opp => c3797 opp
  have u2 : ¬ P 27 := fun opp => c3863 opp
  exact c2951 u2 arg0 u1 u0

private theorem r4161 (P : Nat → Prop)
    (c4148 : C4148 P)
    (c3482 : C3482 P)
    : C4161 P := by
  intro arg0
  have u0 : P 257 := Classical.byContradiction fun opp => c4148 opp
  exact c3482 u0 arg0

private theorem r4162 (P : Nat → Prop)
    (c4148 : C4148 P)
    (c2947 : C2947 P)
    : C4162 P := by
  intro arg0
  have u0 : P 257 := Classical.byContradiction fun opp => c4148 opp
  exact c2947 arg0 u0

private theorem r4176 (P : Nat → Prop)
    (c4161 : C4161 P)
    (c3960 : C3960 P)
    (c1626 : C1626 P)
    : C4176 P := by
  intro arg0
  have u0 : P 30 := Classical.byContradiction fun opp => c4161 opp
  have u1 : ¬ P 11 := fun opp => c3960 opp
  exact c1626 arg0 u0 u1

private theorem r4179 (P : Nat → Prop)
    (c4161 : C4161 P)
    (c3901 : C3901 P)
    (c1589 : C1589 P)
    : C4179 P := by
  intro arg0
  have u0 : P 30 := Classical.byContradiction fun opp => c4161 opp
  have u1 : ¬ P 13 := fun opp => c3901 opp
  exact c1589 arg0 u0 u1

private theorem r4188 (P : Nat → Prop)
    (c4161 : C4161 P)
    (c4162 : C4162 P)
    (c3930 : C3930 P)
    (c3901 : C3901 P)
    (c4120 : C4120 P)
    (c3924 : C3924 P)
    (c3983 : C3983 P)
    (c4129 : C4129 P)
    (c4030 : C4030 P)
    (c3920 : C3920 P)
    (c4031 : C4031 P)
    (c4176 : C4176 P)
    (c3925 : C3925 P)
    (c4179 : C4179 P)
    (c3982 : C3982 P)
    (c3921 : C3921 P)
    (c3960 : C3960 P)
    (c2956 : C2956 P)
    : C4188 P := by
  have u0 : P 30 := Classical.byContradiction fun opp => c4161 opp
  have u1 : ¬ P 238 := fun opp => c4162 opp
  have u2 : ¬ P 237 := fun opp => c3930 opp
  have u3 : ¬ P 13 := fun opp => c3901 opp
  have u4 : ¬ P 246 := fun opp => c4120 opp
  have u5 : ¬ P 247 := fun opp => c3924 opp
  have u6 : ¬ P 235 := fun opp => c3983 opp
  have u7 : ¬ P 254 := fun opp => c4129 opp
  have u8 : ¬ P 251 := fun opp => c4030 opp
  have u9 : ¬ P 252 := fun opp => c3920 opp
  have u10 : ¬ P 244 := fun opp => c4031 opp
  have u11 : ¬ P 242 := fun opp => c4176 opp
  have u12 : ¬ P 243 := fun opp => c3925 opp
  have u13 : ¬ P 250 := fun opp => c4179 opp
  have u14 : ¬ P 239 := fun opp => c3982 opp
  have u15 : ¬ P 248 := fun opp => c3921 opp
  have u16 : ¬ P 11 := fun opp => c3960 opp
  exact c2956 u0 u7 u2 u1 u12 u10 u5 u15 u8 u9 u4 u11 u13 u6 u14 u3 u16

theorem deriveD20 (P : Nat → Prop)
    (hB12 : B12 P)
    (hB13 : B13 P)
    (hB16 : B16 P)
    (hB17 : B17 P)
    (hB24 : B24 P)
    (hB3 : B3 P)
    (hB30 : B30 P)
    (hB31 : B31 P)
    (hB34 : B34 P)
    (hB35 : B35 P)
    (hB36 : B36 P)
    (hB4 : B4 P)
    (hB41 : B41 P)
    (hB43 : B43 P)
    (hB47 : B47 P)
    (hB57 : B57 P)
    (hB61 : B61 P)
    (hD0 : D0 P)
    (hD1 : D1 P)
    (hD11 : D11 P)
    (hD12 : D12 P)
    (hD13 : D13 P)
    (hD14 : D14 P)
    (hD15 : D15 P)
    (hD16 : D16 P)
    (hD17 : D17 P)
    (hD18 : D18 P)
    (hD19 : D19 P)
    (hD7 : D7 P)
    : D20 P := by
  have c4142 := r4142 P hD15.c3865 hD15.c3889 hD17.c3991 hD17.c4032 hD19.c4116 hD19.c4118 hD15.c3900 hD17.c4006 hD17.c4007 hD17.c4008 hD17.c4009 hD17.c4010 hD18.c4088 hD19.c4089 hD19.c4090 hD19.c4091 hD15.c3879 hD19.c4119 hD19.c4125 hD16.c3938 hD16.c3957 hD16.c3954 hD16.c3953 hD19.c4126 hD16.c3955 hD15.c3899 hD16.c3956 hD15.c3864 hD19.c4139 hD18.c4085 hD17.c3977 hD17.c3976 hD17.c4015 hD17.c3981 hD18.c4083 hD18.c4087 hD18.c4082 hD18.c4079 hD18.c4086 hD17.c3980 hD17.c4016 hD19.c4138 hD18.c4080 hD18.c4084 hD18.c4081 hD18.c4057 hD16.c3911 hD16.c3907 hD18.c4063 hD16.c3912 hD18.c4058 hD19.c4137 hD18.c4059 hD18.c4056 hD18.c4055 hD16.c3950 hD18.c4061 hD18.c4062 hD16.c3949 hD18.c4060 hD16.c3908 hD17.c3984 hD19.c4134 hD13.c3798 hD18.c4074 hD17.c3992 hD19.c4127 hD18.c4073 hD18.c4072 hD16.c3939 hD18.c4075 hD15.c3874 hD18.c4076 hD19.c4101 hD13.c3797 hD16.c3930 hD19.c4120 hD19.c4129 hD15.c3901 hD16.c3924 hD16.c3920 hD17.c4030 hD16.c3921 hD17.c4031 hD16.c3925 hD15.c3863 hD16.c3960 hD16.c3906 hD17.c3974 hD17.c3971 hD17.c3975 hD15.c3902 hD16.c3905 hD17.c3973 hD17.c3972 hD15.c3903 hD16.c3904 hB12.c580 hB12.c583 hB13.c586 hD19.c4141 hB16.c750 hD11.c3481 hB34.c1549 hB24.c1114 hB34.c1548 hD12.c3679 hB34.c1550 hD0.c2924 hD14.c3841 hB41.c1881 hB47.c2119 hB61.c2776 hD1.c2927 hD19.c4122 hB3.c154 hD11.c3552 hB4.c185 hB17.c767 hB17.c769 hB36.c1623 hB43.c1961 hB43.c1972 hD1.c2961 hB31.c1429 hD12.c3668 hD12.c3669 hD1.c2959 hB31.c1409 hB57.c2595 hB30.c1387 hD7.c3248
  have c4148 := r4148 P c4142 hD13.c3797 hD15.c3863 hD1.c2951
  have c4161 := r4161 P c4148 hD11.c3482
  have c4162 := r4162 P c4148 hD1.c2947
  have c4176 := r4176 P c4161 hD16.c3960 hB36.c1626
  have c4179 := r4179 P c4161 hD15.c3901 hB35.c1589
  have c4188 := r4188 P c4161 c4162 hD16.c3930 hD15.c3901 hD19.c4120 hD16.c3924 hD17.c3983 hD19.c4129 hD17.c4030 hD16.c3920 hD17.c4031 c4176 hD16.c3925 c4179 hD17.c3982 hD16.c3921 hD16.c3960 hD1.c2956
  exact ⟨c4142, c4148, c4161, c4162, c4176, c4179, c4188⟩
end E827Upper.Ordinary.RUP
