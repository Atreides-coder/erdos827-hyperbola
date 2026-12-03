module

public import Proof.E827UpperOrderGlobalRUPBase
public import Proof.E827UpperOrderGlobalRUPD0
public import Proof.E827UpperOrderGlobalRUPD1
public import Proof.E827UpperOrderGlobalRUPD2
public import Proof.E827UpperOrderGlobalRUPD3
public import Proof.E827UpperOrderGlobalRUPD4
public import Proof.E827UpperOrderGlobalRUPD5
public import Proof.E827UpperOrderGlobalRUPD6
public import Proof.E827UpperOrderGlobalRUPD7
public import Proof.E827UpperOrderGlobalRUPD8
public import Proof.E827UpperOrderGlobalRUPD9
public import Proof.E827UpperOrderGlobalRUPD10
public import Proof.E827UpperOrderGlobalRUPD11
public import Proof.E827UpperOrderGlobalRUPD12
public import Proof.E827UpperOrderGlobalRUPD13
public import Proof.E827UpperOrderGlobalRUPD14
public import Proof.E827UpperOrderGlobalRUPD15
public import Proof.E827UpperOrderGlobalRUPD16
public import Proof.E827UpperOrderGlobalRUPD17
public import Proof.E827UpperOrderGlobalRUPD18
public import Proof.E827UpperOrderGlobalRUPD19
public import Proof.E827UpperOrderGlobalRUPD20

@[expose] public section

/-! Direct natural-deduction proof that the ordinary order CNF is unsatisfiable. -/
namespace E827Upper.Ordinary.RUP
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option linter.unusedVariables false

open Std.Sat
theorem no_assignment_natural : cnf.Unsat := by
  intro p
  cases h : cnf.eval p with
  | false => rfl
  | true =>
    exfalso
    have full : ∀ c ∈ rawClauses, c.eval p = true := Array.all_eq_true_iff_forall_mem.mp h
    let P : Nat → Prop := fun i => p i = true
    have split {a b : Array (CNF.Clause Nat)} (h : ∀ c ∈ a ++ b, c.eval p = true) :
        (∀ c ∈ a, c.eval p = true) ∧ (∀ c ∈ b, c.eval p = true) :=
      ⟨fun c hc => h c (Array.mem_append.mpr (.inl hc)),fun c hc => h c (Array.mem_append.mpr (.inr hc))⟩
    obtain ⟨pre64,block64⟩ := split (b := rawClausesBlock64) full
    obtain ⟨pre63,block63⟩ := split (b := rawClausesBlock63) pre64
    obtain ⟨pre62,block62⟩ := split (b := rawClausesBlock62) pre63
    obtain ⟨pre61,block61⟩ := split (b := rawClausesBlock61) pre62
    obtain ⟨pre60,block60⟩ := split (b := rawClausesBlock60) pre61
    obtain ⟨pre59,block59⟩ := split (b := rawClausesBlock59) pre60
    obtain ⟨pre58,block58⟩ := split (b := rawClausesBlock58) pre59
    obtain ⟨pre57,block57⟩ := split (b := rawClausesBlock57) pre58
    obtain ⟨pre56,block56⟩ := split (b := rawClausesBlock56) pre57
    obtain ⟨pre55,block55⟩ := split (b := rawClausesBlock55) pre56
    obtain ⟨pre54,block54⟩ := split (b := rawClausesBlock54) pre55
    obtain ⟨pre53,block53⟩ := split (b := rawClausesBlock53) pre54
    obtain ⟨pre52,block52⟩ := split (b := rawClausesBlock52) pre53
    obtain ⟨pre51,block51⟩ := split (b := rawClausesBlock51) pre52
    obtain ⟨pre50,block50⟩ := split (b := rawClausesBlock50) pre51
    obtain ⟨pre49,block49⟩ := split (b := rawClausesBlock49) pre50
    obtain ⟨pre48,block48⟩ := split (b := rawClausesBlock48) pre49
    obtain ⟨pre47,block47⟩ := split (b := rawClausesBlock47) pre48
    obtain ⟨pre46,block46⟩ := split (b := rawClausesBlock46) pre47
    obtain ⟨pre45,block45⟩ := split (b := rawClausesBlock45) pre46
    obtain ⟨pre44,block44⟩ := split (b := rawClausesBlock44) pre45
    obtain ⟨pre43,block43⟩ := split (b := rawClausesBlock43) pre44
    obtain ⟨pre42,block42⟩ := split (b := rawClausesBlock42) pre43
    obtain ⟨pre41,block41⟩ := split (b := rawClausesBlock41) pre42
    obtain ⟨pre40,block40⟩ := split (b := rawClausesBlock40) pre41
    obtain ⟨pre39,block39⟩ := split (b := rawClausesBlock39) pre40
    obtain ⟨pre38,block38⟩ := split (b := rawClausesBlock38) pre39
    obtain ⟨pre37,block37⟩ := split (b := rawClausesBlock37) pre38
    obtain ⟨pre36,block36⟩ := split (b := rawClausesBlock36) pre37
    obtain ⟨pre35,block35⟩ := split (b := rawClausesBlock35) pre36
    obtain ⟨pre34,block34⟩ := split (b := rawClausesBlock34) pre35
    obtain ⟨pre33,block33⟩ := split (b := rawClausesBlock33) pre34
    obtain ⟨pre32,block32⟩ := split (b := rawClausesBlock32) pre33
    obtain ⟨pre31,block31⟩ := split (b := rawClausesBlock31) pre32
    obtain ⟨pre30,block30⟩ := split (b := rawClausesBlock30) pre31
    obtain ⟨pre29,block29⟩ := split (b := rawClausesBlock29) pre30
    obtain ⟨pre28,block28⟩ := split (b := rawClausesBlock28) pre29
    obtain ⟨pre27,block27⟩ := split (b := rawClausesBlock27) pre28
    obtain ⟨pre26,block26⟩ := split (b := rawClausesBlock26) pre27
    obtain ⟨pre25,block25⟩ := split (b := rawClausesBlock25) pre26
    obtain ⟨pre24,block24⟩ := split (b := rawClausesBlock24) pre25
    obtain ⟨pre23,block23⟩ := split (b := rawClausesBlock23) pre24
    obtain ⟨pre22,block22⟩ := split (b := rawClausesBlock22) pre23
    obtain ⟨pre21,block21⟩ := split (b := rawClausesBlock21) pre22
    obtain ⟨pre20,block20⟩ := split (b := rawClausesBlock20) pre21
    obtain ⟨pre19,block19⟩ := split (b := rawClausesBlock19) pre20
    obtain ⟨pre18,block18⟩ := split (b := rawClausesBlock18) pre19
    obtain ⟨pre17,block17⟩ := split (b := rawClausesBlock17) pre18
    obtain ⟨pre16,block16⟩ := split (b := rawClausesBlock16) pre17
    obtain ⟨pre15,block15⟩ := split (b := rawClausesBlock15) pre16
    obtain ⟨pre14,block14⟩ := split (b := rawClausesBlock14) pre15
    obtain ⟨pre13,block13⟩ := split (b := rawClausesBlock13) pre14
    obtain ⟨pre12,block12⟩ := split (b := rawClausesBlock12) pre13
    obtain ⟨pre11,block11⟩ := split (b := rawClausesBlock11) pre12
    obtain ⟨pre10,block10⟩ := split (b := rawClausesBlock10) pre11
    obtain ⟨pre9,block9⟩ := split (b := rawClausesBlock9) pre10
    obtain ⟨pre8,block8⟩ := split (b := rawClausesBlock8) pre9
    obtain ⟨pre7,block7⟩ := split (b := rawClausesBlock7) pre8
    obtain ⟨pre6,block6⟩ := split (b := rawClausesBlock6) pre7
    obtain ⟨pre5,block5⟩ := split (b := rawClausesBlock5) pre6
    obtain ⟨pre4,block4⟩ := split (b := rawClausesBlock4) pre5
    obtain ⟨pre3,block3⟩ := split (b := rawClausesBlock3) pre4
    obtain ⟨pre2,block2⟩ := split (b := rawClausesBlock2) pre3
    obtain ⟨pre1,block1⟩ := split (b := rawClausesBlock1) pre2
    obtain ⟨pre0,block0⟩ := split (b := rawClausesBlock0) pre1
    have hB0 := baseB0 p block0
    have hB1 := baseB1 p block1
    have hB2 := baseB2 p block2
    have hB3 := baseB3 p block3
    have hB4 := baseB4 p block4
    have hB5 := baseB5 p block5
    have hB6 := baseB6 p block6
    have hB7 := baseB7 p block7
    have hB8 := baseB8 p block8
    have hB9 := baseB9 p block9
    have hB10 := baseB10 p block10
    have hB11 := baseB11 p block11
    have hB12 := baseB12 p block12
    have hB13 := baseB13 p block13
    have hB14 := baseB14 p block14
    have hB15 := baseB15 p block15
    have hB16 := baseB16 p block16
    have hB17 := baseB17 p block17
    have hB18 := baseB18 p block18
    have hB19 := baseB19 p block19
    have hB20 := baseB20 p block20
    have hB21 := baseB21 p block21
    have hB22 := baseB22 p block22
    have hB23 := baseB23 p block23
    have hB24 := baseB24 p block24
    have hB25 := baseB25 p block25
    have hB26 := baseB26 p block26
    have hB27 := baseB27 p block27
    have hB28 := baseB28 p block28
    have hB29 := baseB29 p block29
    have hB30 := baseB30 p block30
    have hB31 := baseB31 p block31
    have hB32 := baseB32 p block32
    have hB33 := baseB33 p block33
    have hB34 := baseB34 p block34
    have hB35 := baseB35 p block35
    have hB36 := baseB36 p block36
    have hB37 := baseB37 p block37
    have hB38 := baseB38 p block38
    have hB39 := baseB39 p block39
    have hB40 := baseB40 p block40
    have hB41 := baseB41 p block41
    have hB42 := baseB42 p block42
    have hB43 := baseB43 p block43
    have hB44 := baseB44 p block44
    have hB45 := baseB45 p block45
    have hB46 := baseB46 p block46
    have hB47 := baseB47 p block47
    have hB48 := baseB48 p block48
    have hB49 := baseB49 p block49
    have hB50 := baseB50 p block50
    have hB51 := baseB51 p block51
    have hB52 := baseB52 p block52
    have hB53 := baseB53 p block53
    have hB54 := baseB54 p block54
    have hB55 := baseB55 p block55
    have hB56 := baseB56 p block56
    have hB57 := baseB57 p block57
    have hB58 := baseB58 p block58
    have hB59 := baseB59 p block59
    have hB60 := baseB60 p block60
    have hB61 := baseB61 p block61
    have hB62 := baseB62 p block62
    have hB63 := baseB63 p block63
    have hB64 := baseB64 p block64
    have hD0 := deriveD0 P hB0 hB1 hB10 hB12 hB13 hB14 hB16 hB17 hB18 hB19 hB2 hB20 hB21 hB22 hB23 hB24 hB25 hB27 hB28 hB29 hB3 hB30 hB31 hB32 hB33 hB34 hB35 hB36 hB37 hB38 hB39 hB4 hB40 hB41 hB42 hB43 hB44 hB45 hB47 hB48 hB49 hB5 hB50 hB51 hB52 hB53 hB54 hB57 hB58 hB59 hB6 hB60 hB61 hB62 hB63 hB7 hB8 hB9
    have hD1 := deriveD1 P hB0 hB1 hB10 hB11 hB12 hB13 hB14 hB16 hB17 hB18 hB19 hB2 hB20 hB21 hB22 hB23 hB24 hB25 hB26 hB27 hB28 hB29 hB3 hB30 hB31 hB32 hB33 hB34 hB35 hB36 hB37 hB4 hB40 hB41 hB42 hB43 hB44 hB45 hB46 hB47 hB48 hB49 hB5 hB50 hB51 hB52 hB56 hB57 hB58 hB59 hB6 hB60 hB61 hB62 hB8 hB9 hD0
    have hD2 := deriveD2 P hB0 hB1 hB10 hB15 hB17 hB18 hB2 hB21 hB22 hB23 hB29 hB3 hB30 hB31 hB32 hB33 hB34 hB35 hB36 hB37 hB38 hB39 hB4 hB40 hB41 hB42 hB43 hB44 hB45 hB46 hB47 hB48 hB49 hB5 hB50 hB51 hB52 hB53 hB54 hB59 hB6 hB60 hB61 hB62 hB8 hB9 hD0 hD1
    have hD3 := deriveD3 P hB0 hB1 hB10 hB11 hB12 hB13 hB14 hB15 hB16 hB17 hB2 hB20 hB21 hB22 hB23 hB24 hB25 hB27 hB28 hB29 hB3 hB30 hB31 hB32 hB33 hB34 hB35 hB36 hB37 hB38 hB4 hB40 hB41 hB42 hB43 hB45 hB46 hB47 hB48 hB51 hB54 hB55 hB57 hB60 hB61 hB62 hB7 hB8 hB9 hD0 hD1 hD2
    have hD4 := deriveD4 P hB0 hB1 hB10 hB11 hB12 hB13 hB14 hB15 hB16 hB17 hB18 hB19 hB2 hB20 hB21 hB22 hB24 hB25 hB26 hB27 hB28 hB29 hB3 hB33 hB34 hB35 hB36 hB37 hB38 hB39 hB40 hB41 hB42 hB43 hB44 hB47 hB48 hB49 hB5 hB50 hB51 hB52 hB53 hB54 hB55 hB56 hB57 hB58 hB59 hB6 hB60 hB61 hB62 hB63 hB7 hB8 hB9 hD1 hD2 hD3
    have hD5 := deriveD5 P hB0 hB1 hB10 hB11 hB12 hB13 hB14 hB15 hB16 hB17 hB18 hB19 hB2 hB20 hB21 hB22 hB23 hB24 hB25 hB26 hB27 hB28 hB29 hB3 hB30 hB31 hB32 hB33 hB34 hB35 hB36 hB37 hB38 hB39 hB4 hB40 hB41 hB42 hB43 hB44 hB45 hB46 hB47 hB48 hB49 hB5 hB50 hB51 hB52 hB53 hB54 hB56 hB57 hB58 hB59 hB6 hB60 hB61 hB62 hB63 hB64 hB7 hB8 hB9 hD1 hD2 hD3 hD4
    have hD6 := deriveD6 P hB0 hB1 hB10 hB11 hB12 hB13 hB14 hB15 hB16 hB17 hB18 hB19 hB2 hB20 hB21 hB22 hB23 hB24 hB25 hB26 hB27 hB28 hB3 hB30 hB31 hB32 hB33 hB34 hB35 hB36 hB37 hB38 hB4 hB40 hB41 hB42 hB45 hB46 hB47 hB48 hB49 hB50 hB51 hB52 hB53 hB54 hB55 hB56 hB57 hB59 hB6 hB60 hB61 hB62 hB63 hB7 hB8 hB9 hD1 hD2 hD3 hD4 hD5
    have hD7 := deriveD7 P hB0 hB1 hB10 hB11 hB13 hB14 hB15 hB16 hB17 hB18 hB19 hB2 hB20 hB21 hB22 hB23 hB25 hB26 hB27 hB28 hB29 hB30 hB31 hB32 hB33 hB34 hB35 hB36 hB37 hB4 hB40 hB41 hB42 hB44 hB45 hB46 hB47 hB48 hB49 hB50 hB51 hB52 hB53 hB54 hB55 hB56 hB57 hB59 hB6 hB60 hB61 hB62 hB63 hB8 hB9 hD1 hD2 hD3 hD4 hD5 hD6
    have hD8 := deriveD8 P hB10 hB13 hB14 hD1 hD2 hD3
    have hD9 := deriveD9 P hB14 hB15 hB19 hB20 hB21 hB22 hD1 hD2 hD3
    have hD10 := deriveD10 P hB22 hB23 hB24 hB27 hB28 hB29 hB30 hD1 hD2 hD3
    have hD11 := deriveD11 P hB30 hB31 hB32 hB33 hB34 hB37 hB40 hB41 hB44 hD1 hD2 hD3
    have hD12 := deriveD12 P hB44 hB45 hB53 hB54 hB55 hB56 hB57 hB58 hB59 hB60 hB62 hB63 hD0 hD1 hD2 hD3
    have hD13 := deriveD13 P hB0 hB1 hB11 hB12 hB13 hB16 hB17 hB18 hB19 hB20 hB21 hB22 hB23 hB24 hB25 hB26 hB27 hB28 hB29 hB33 hB34 hB35 hB36 hB37 hB40 hB41 hB42 hB45 hB48 hB49 hB50 hB51 hB52 hB53 hB55 hB56 hB57 hB59 hB6 hB60 hB63 hB8 hB9 hD1 hD10 hD11 hD12 hD2 hD3 hD4 hD5 hD6 hD7 hD8 hD9
    have hD14 := deriveD14 P hB0 hB1 hB12 hB17 hB2 hB21 hB22 hB23 hB24 hB25 hB29 hB30 hB31 hB32 hB33 hB34 hB35 hB36 hB37 hB42 hB43 hB47 hB48 hB49 hB50 hB51 hB52 hB53 hB54 hB61 hB62 hB8 hD0 hD1 hD10 hD11 hD12 hD13 hD2 hD3 hD6 hD7 hD8 hD9
    have hD15 := deriveD15 P hB0 hB1 hB2 hB21 hB24 hB33 hB34 hB35 hB36 hB37 hB40 hB41 hB42 hB43 hB47 hB48 hB49 hB50 hB51 hB52 hB54 hB57 hB62 hD1 hD10 hD11 hD13 hD14 hD2 hD3 hD7 hD9
    have hD16 := deriveD16 P hB0 hB34 hB35 hB46 hB47 hB6 hD10 hD11 hD12 hD13 hD14 hD15
    have hD17 := deriveD17 P hB0 hB1 hB2 hB3 hB33 hB35 hB36 hB37 hB47 hB48 hB50 hB51 hD10 hD11 hD12 hD13 hD14 hD15 hD16
    have hD18 := deriveD18 P hB0 hB1 hB2 hB3 hB4 hB46 hB47 hB48 hB5 hB51 hB52 hB6 hD13 hD14 hD15 hD16 hD17
    have hD19 := deriveD19 P hB1 hB17 hB18 hB2 hB28 hB29 hB3 hB30 hB31 hB32 hB33 hB34 hB35 hB36 hB4 hB40 hB41 hB46 hB47 hB48 hB50 hB51 hB55 hB58 hB59 hB61 hB62 hB63 hB8 hB9 hD0 hD1 hD10 hD11 hD12 hD13 hD14 hD15 hD16 hD17 hD18 hD2 hD3 hD7 hD8
    have hD20 := deriveD20 P hB12 hB13 hB16 hB17 hB24 hB3 hB30 hB31 hB34 hB35 hB36 hB4 hB41 hB43 hB47 hB57 hB61 hD0 hD1 hD11 hD12 hD13 hD14 hD15 hD16 hD17 hD18 hD19 hD7
    exact hD20.c4188

theorem no_simultaneous_blocks (p : Nat → Bool)
    (block0 : ∀ c ∈ rawClausesBlock0, c.eval p = true)
    (block1 : ∀ c ∈ rawClausesBlock1, c.eval p = true)
    (block2 : ∀ c ∈ rawClausesBlock2, c.eval p = true)
    (block3 : ∀ c ∈ rawClausesBlock3, c.eval p = true)
    (block4 : ∀ c ∈ rawClausesBlock4, c.eval p = true)
    (block5 : ∀ c ∈ rawClausesBlock5, c.eval p = true)
    (block6 : ∀ c ∈ rawClausesBlock6, c.eval p = true)
    (block7 : ∀ c ∈ rawClausesBlock7, c.eval p = true)
    (block8 : ∀ c ∈ rawClausesBlock8, c.eval p = true)
    (block9 : ∀ c ∈ rawClausesBlock9, c.eval p = true)
    (block10 : ∀ c ∈ rawClausesBlock10, c.eval p = true)
    (block11 : ∀ c ∈ rawClausesBlock11, c.eval p = true)
    (block12 : ∀ c ∈ rawClausesBlock12, c.eval p = true)
    (block13 : ∀ c ∈ rawClausesBlock13, c.eval p = true)
    (block14 : ∀ c ∈ rawClausesBlock14, c.eval p = true)
    (block15 : ∀ c ∈ rawClausesBlock15, c.eval p = true)
    (block16 : ∀ c ∈ rawClausesBlock16, c.eval p = true)
    (block17 : ∀ c ∈ rawClausesBlock17, c.eval p = true)
    (block18 : ∀ c ∈ rawClausesBlock18, c.eval p = true)
    (block19 : ∀ c ∈ rawClausesBlock19, c.eval p = true)
    (block20 : ∀ c ∈ rawClausesBlock20, c.eval p = true)
    (block21 : ∀ c ∈ rawClausesBlock21, c.eval p = true)
    (block22 : ∀ c ∈ rawClausesBlock22, c.eval p = true)
    (block23 : ∀ c ∈ rawClausesBlock23, c.eval p = true)
    (block24 : ∀ c ∈ rawClausesBlock24, c.eval p = true)
    (block25 : ∀ c ∈ rawClausesBlock25, c.eval p = true)
    (block26 : ∀ c ∈ rawClausesBlock26, c.eval p = true)
    (block27 : ∀ c ∈ rawClausesBlock27, c.eval p = true)
    (block28 : ∀ c ∈ rawClausesBlock28, c.eval p = true)
    (block29 : ∀ c ∈ rawClausesBlock29, c.eval p = true)
    (block30 : ∀ c ∈ rawClausesBlock30, c.eval p = true)
    (block31 : ∀ c ∈ rawClausesBlock31, c.eval p = true)
    (block32 : ∀ c ∈ rawClausesBlock32, c.eval p = true)
    (block33 : ∀ c ∈ rawClausesBlock33, c.eval p = true)
    (block34 : ∀ c ∈ rawClausesBlock34, c.eval p = true)
    (block35 : ∀ c ∈ rawClausesBlock35, c.eval p = true)
    (block36 : ∀ c ∈ rawClausesBlock36, c.eval p = true)
    (block37 : ∀ c ∈ rawClausesBlock37, c.eval p = true)
    (block38 : ∀ c ∈ rawClausesBlock38, c.eval p = true)
    (block39 : ∀ c ∈ rawClausesBlock39, c.eval p = true)
    (block40 : ∀ c ∈ rawClausesBlock40, c.eval p = true)
    (block41 : ∀ c ∈ rawClausesBlock41, c.eval p = true)
    (block42 : ∀ c ∈ rawClausesBlock42, c.eval p = true)
    (block43 : ∀ c ∈ rawClausesBlock43, c.eval p = true)
    (block44 : ∀ c ∈ rawClausesBlock44, c.eval p = true)
    (block45 : ∀ c ∈ rawClausesBlock45, c.eval p = true)
    (block46 : ∀ c ∈ rawClausesBlock46, c.eval p = true)
    (block47 : ∀ c ∈ rawClausesBlock47, c.eval p = true)
    (block48 : ∀ c ∈ rawClausesBlock48, c.eval p = true)
    (block49 : ∀ c ∈ rawClausesBlock49, c.eval p = true)
    (block50 : ∀ c ∈ rawClausesBlock50, c.eval p = true)
    (block51 : ∀ c ∈ rawClausesBlock51, c.eval p = true)
    (block52 : ∀ c ∈ rawClausesBlock52, c.eval p = true)
    (block53 : ∀ c ∈ rawClausesBlock53, c.eval p = true)
    (block54 : ∀ c ∈ rawClausesBlock54, c.eval p = true)
    (block55 : ∀ c ∈ rawClausesBlock55, c.eval p = true)
    (block56 : ∀ c ∈ rawClausesBlock56, c.eval p = true)
    (block57 : ∀ c ∈ rawClausesBlock57, c.eval p = true)
    (block58 : ∀ c ∈ rawClausesBlock58, c.eval p = true)
    (block59 : ∀ c ∈ rawClausesBlock59, c.eval p = true)
    (block60 : ∀ c ∈ rawClausesBlock60, c.eval p = true)
    (block61 : ∀ c ∈ rawClausesBlock61, c.eval p = true)
    (block62 : ∀ c ∈ rawClausesBlock62, c.eval p = true)
    (block63 : ∀ c ∈ rawClausesBlock63, c.eval p = true)
    (block64 : ∀ c ∈ rawClausesBlock64, c.eval p = true)
    : False := by
  let P : Nat → Prop := fun i => p i = true
  have hB0 := baseB0 p block0
  have hB1 := baseB1 p block1
  have hB2 := baseB2 p block2
  have hB3 := baseB3 p block3
  have hB4 := baseB4 p block4
  have hB5 := baseB5 p block5
  have hB6 := baseB6 p block6
  have hB7 := baseB7 p block7
  have hB8 := baseB8 p block8
  have hB9 := baseB9 p block9
  have hB10 := baseB10 p block10
  have hB11 := baseB11 p block11
  have hB12 := baseB12 p block12
  have hB13 := baseB13 p block13
  have hB14 := baseB14 p block14
  have hB15 := baseB15 p block15
  have hB16 := baseB16 p block16
  have hB17 := baseB17 p block17
  have hB18 := baseB18 p block18
  have hB19 := baseB19 p block19
  have hB20 := baseB20 p block20
  have hB21 := baseB21 p block21
  have hB22 := baseB22 p block22
  have hB23 := baseB23 p block23
  have hB24 := baseB24 p block24
  have hB25 := baseB25 p block25
  have hB26 := baseB26 p block26
  have hB27 := baseB27 p block27
  have hB28 := baseB28 p block28
  have hB29 := baseB29 p block29
  have hB30 := baseB30 p block30
  have hB31 := baseB31 p block31
  have hB32 := baseB32 p block32
  have hB33 := baseB33 p block33
  have hB34 := baseB34 p block34
  have hB35 := baseB35 p block35
  have hB36 := baseB36 p block36
  have hB37 := baseB37 p block37
  have hB38 := baseB38 p block38
  have hB39 := baseB39 p block39
  have hB40 := baseB40 p block40
  have hB41 := baseB41 p block41
  have hB42 := baseB42 p block42
  have hB43 := baseB43 p block43
  have hB44 := baseB44 p block44
  have hB45 := baseB45 p block45
  have hB46 := baseB46 p block46
  have hB47 := baseB47 p block47
  have hB48 := baseB48 p block48
  have hB49 := baseB49 p block49
  have hB50 := baseB50 p block50
  have hB51 := baseB51 p block51
  have hB52 := baseB52 p block52
  have hB53 := baseB53 p block53
  have hB54 := baseB54 p block54
  have hB55 := baseB55 p block55
  have hB56 := baseB56 p block56
  have hB57 := baseB57 p block57
  have hB58 := baseB58 p block58
  have hB59 := baseB59 p block59
  have hB60 := baseB60 p block60
  have hB61 := baseB61 p block61
  have hB62 := baseB62 p block62
  have hB63 := baseB63 p block63
  have hB64 := baseB64 p block64
  have hD0 := deriveD0 P hB0 hB1 hB10 hB12 hB13 hB14 hB16 hB17 hB18 hB19 hB2 hB20 hB21 hB22 hB23 hB24 hB25 hB27 hB28 hB29 hB3 hB30 hB31 hB32 hB33 hB34 hB35 hB36 hB37 hB38 hB39 hB4 hB40 hB41 hB42 hB43 hB44 hB45 hB47 hB48 hB49 hB5 hB50 hB51 hB52 hB53 hB54 hB57 hB58 hB59 hB6 hB60 hB61 hB62 hB63 hB7 hB8 hB9
  have hD1 := deriveD1 P hB0 hB1 hB10 hB11 hB12 hB13 hB14 hB16 hB17 hB18 hB19 hB2 hB20 hB21 hB22 hB23 hB24 hB25 hB26 hB27 hB28 hB29 hB3 hB30 hB31 hB32 hB33 hB34 hB35 hB36 hB37 hB4 hB40 hB41 hB42 hB43 hB44 hB45 hB46 hB47 hB48 hB49 hB5 hB50 hB51 hB52 hB56 hB57 hB58 hB59 hB6 hB60 hB61 hB62 hB8 hB9 hD0
  have hD2 := deriveD2 P hB0 hB1 hB10 hB15 hB17 hB18 hB2 hB21 hB22 hB23 hB29 hB3 hB30 hB31 hB32 hB33 hB34 hB35 hB36 hB37 hB38 hB39 hB4 hB40 hB41 hB42 hB43 hB44 hB45 hB46 hB47 hB48 hB49 hB5 hB50 hB51 hB52 hB53 hB54 hB59 hB6 hB60 hB61 hB62 hB8 hB9 hD0 hD1
  have hD3 := deriveD3 P hB0 hB1 hB10 hB11 hB12 hB13 hB14 hB15 hB16 hB17 hB2 hB20 hB21 hB22 hB23 hB24 hB25 hB27 hB28 hB29 hB3 hB30 hB31 hB32 hB33 hB34 hB35 hB36 hB37 hB38 hB4 hB40 hB41 hB42 hB43 hB45 hB46 hB47 hB48 hB51 hB54 hB55 hB57 hB60 hB61 hB62 hB7 hB8 hB9 hD0 hD1 hD2
  have hD4 := deriveD4 P hB0 hB1 hB10 hB11 hB12 hB13 hB14 hB15 hB16 hB17 hB18 hB19 hB2 hB20 hB21 hB22 hB24 hB25 hB26 hB27 hB28 hB29 hB3 hB33 hB34 hB35 hB36 hB37 hB38 hB39 hB40 hB41 hB42 hB43 hB44 hB47 hB48 hB49 hB5 hB50 hB51 hB52 hB53 hB54 hB55 hB56 hB57 hB58 hB59 hB6 hB60 hB61 hB62 hB63 hB7 hB8 hB9 hD1 hD2 hD3
  have hD5 := deriveD5 P hB0 hB1 hB10 hB11 hB12 hB13 hB14 hB15 hB16 hB17 hB18 hB19 hB2 hB20 hB21 hB22 hB23 hB24 hB25 hB26 hB27 hB28 hB29 hB3 hB30 hB31 hB32 hB33 hB34 hB35 hB36 hB37 hB38 hB39 hB4 hB40 hB41 hB42 hB43 hB44 hB45 hB46 hB47 hB48 hB49 hB5 hB50 hB51 hB52 hB53 hB54 hB56 hB57 hB58 hB59 hB6 hB60 hB61 hB62 hB63 hB64 hB7 hB8 hB9 hD1 hD2 hD3 hD4
  have hD6 := deriveD6 P hB0 hB1 hB10 hB11 hB12 hB13 hB14 hB15 hB16 hB17 hB18 hB19 hB2 hB20 hB21 hB22 hB23 hB24 hB25 hB26 hB27 hB28 hB3 hB30 hB31 hB32 hB33 hB34 hB35 hB36 hB37 hB38 hB4 hB40 hB41 hB42 hB45 hB46 hB47 hB48 hB49 hB50 hB51 hB52 hB53 hB54 hB55 hB56 hB57 hB59 hB6 hB60 hB61 hB62 hB63 hB7 hB8 hB9 hD1 hD2 hD3 hD4 hD5
  have hD7 := deriveD7 P hB0 hB1 hB10 hB11 hB13 hB14 hB15 hB16 hB17 hB18 hB19 hB2 hB20 hB21 hB22 hB23 hB25 hB26 hB27 hB28 hB29 hB30 hB31 hB32 hB33 hB34 hB35 hB36 hB37 hB4 hB40 hB41 hB42 hB44 hB45 hB46 hB47 hB48 hB49 hB50 hB51 hB52 hB53 hB54 hB55 hB56 hB57 hB59 hB6 hB60 hB61 hB62 hB63 hB8 hB9 hD1 hD2 hD3 hD4 hD5 hD6
  have hD8 := deriveD8 P hB10 hB13 hB14 hD1 hD2 hD3
  have hD9 := deriveD9 P hB14 hB15 hB19 hB20 hB21 hB22 hD1 hD2 hD3
  have hD10 := deriveD10 P hB22 hB23 hB24 hB27 hB28 hB29 hB30 hD1 hD2 hD3
  have hD11 := deriveD11 P hB30 hB31 hB32 hB33 hB34 hB37 hB40 hB41 hB44 hD1 hD2 hD3
  have hD12 := deriveD12 P hB44 hB45 hB53 hB54 hB55 hB56 hB57 hB58 hB59 hB60 hB62 hB63 hD0 hD1 hD2 hD3
  have hD13 := deriveD13 P hB0 hB1 hB11 hB12 hB13 hB16 hB17 hB18 hB19 hB20 hB21 hB22 hB23 hB24 hB25 hB26 hB27 hB28 hB29 hB33 hB34 hB35 hB36 hB37 hB40 hB41 hB42 hB45 hB48 hB49 hB50 hB51 hB52 hB53 hB55 hB56 hB57 hB59 hB6 hB60 hB63 hB8 hB9 hD1 hD10 hD11 hD12 hD2 hD3 hD4 hD5 hD6 hD7 hD8 hD9
  have hD14 := deriveD14 P hB0 hB1 hB12 hB17 hB2 hB21 hB22 hB23 hB24 hB25 hB29 hB30 hB31 hB32 hB33 hB34 hB35 hB36 hB37 hB42 hB43 hB47 hB48 hB49 hB50 hB51 hB52 hB53 hB54 hB61 hB62 hB8 hD0 hD1 hD10 hD11 hD12 hD13 hD2 hD3 hD6 hD7 hD8 hD9
  have hD15 := deriveD15 P hB0 hB1 hB2 hB21 hB24 hB33 hB34 hB35 hB36 hB37 hB40 hB41 hB42 hB43 hB47 hB48 hB49 hB50 hB51 hB52 hB54 hB57 hB62 hD1 hD10 hD11 hD13 hD14 hD2 hD3 hD7 hD9
  have hD16 := deriveD16 P hB0 hB34 hB35 hB46 hB47 hB6 hD10 hD11 hD12 hD13 hD14 hD15
  have hD17 := deriveD17 P hB0 hB1 hB2 hB3 hB33 hB35 hB36 hB37 hB47 hB48 hB50 hB51 hD10 hD11 hD12 hD13 hD14 hD15 hD16
  have hD18 := deriveD18 P hB0 hB1 hB2 hB3 hB4 hB46 hB47 hB48 hB5 hB51 hB52 hB6 hD13 hD14 hD15 hD16 hD17
  have hD19 := deriveD19 P hB1 hB17 hB18 hB2 hB28 hB29 hB3 hB30 hB31 hB32 hB33 hB34 hB35 hB36 hB4 hB40 hB41 hB46 hB47 hB48 hB50 hB51 hB55 hB58 hB59 hB61 hB62 hB63 hB8 hB9 hD0 hD1 hD10 hD11 hD12 hD13 hD14 hD15 hD16 hD17 hD18 hD2 hD3 hD7 hD8
  have hD20 := deriveD20 P hB12 hB13 hB16 hB17 hB24 hB3 hB30 hB31 hB34 hB35 hB36 hB4 hB41 hB43 hB47 hB57 hB61 hD0 hD1 hD11 hD12 hD13 hD14 hD15 hD16 hD17 hD18 hD19 hD7
  exact hD20.c4188
end E827Upper.Ordinary.RUP
