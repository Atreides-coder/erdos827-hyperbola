module

public import Proof.E827UpperOrderChains
public import Proof.E827UpperRealCollision
public import Mathlib.Data.List.FinRange

@[expose] public section

/-! A non-rainbow five-window of seven positive, ordered hyperbola parameters
supplies a real collision witness in the canonical 20-option enumeration.
Score equalities and transferred strict comparisons refer to actual edge weights. -/

namespace E827Upper.Window

structure Legs where
  t : Fin 5
  a : Fin 5
  z : Fin 5
  b : Fin 5
  c : Fin 5
  deriving DecidableEq

structure Choice extends Legs where
  plus : Bool
  deriving DecidableEq

/-- The outer pair is on the left precisely when its second leg is the largest. -/
def Choice.outer (p : Choice) : Bool := decide (p.c < p.z)

/-- For each ascending apex, the four ordered options are AB|CD (minus),
AC|BD (minus), AD|BC (minus), and AD|BC (plus). -/
def optionAt : Fin 20 → Choice := ![
  ⟨⟨0,1,2,3,4⟩,false⟩, ⟨⟨0,1,3,2,4⟩,false⟩,
    ⟨⟨0,1,4,2,3⟩,false⟩, ⟨⟨0,1,4,2,3⟩,true⟩,
    ⟨⟨1,0,2,3,4⟩,false⟩, ⟨⟨1,0,3,2,4⟩,false⟩,
    ⟨⟨1,0,4,2,3⟩,false⟩, ⟨⟨1,0,4,2,3⟩,true⟩,
    ⟨⟨2,0,1,3,4⟩,false⟩, ⟨⟨2,0,3,1,4⟩,false⟩,
    ⟨⟨2,0,4,1,3⟩,false⟩, ⟨⟨2,0,4,1,3⟩,true⟩,
    ⟨⟨3,0,1,2,4⟩,false⟩, ⟨⟨3,0,2,1,4⟩,false⟩,
    ⟨⟨3,0,4,1,2⟩,false⟩, ⟨⟨3,0,4,1,2⟩,true⟩,
    ⟨⟨4,0,1,2,3⟩,false⟩, ⟨⟨4,0,2,1,3⟩,false⟩,
    ⟨⟨4,0,3,1,2⟩,false⟩, ⟨⟨4,0,3,1,2⟩,true⟩]

private abbrev Triangle := Fin 5 × Fin 5 × Fin 5

private def triAt : Fin 10 → Triangle := ![
(0,1,2), (0,1,3), (0,1,4), (0,2,3), (0,2,4), (0,3,4), (1,2,3), (1,2,4), (1,3,4), (2,3,4)]

private def commonEdges : Fin 30 → (Fin 5 × Fin 5 × Fin 5 × Fin 5) := ![
(0,1,2,3), (0,1,2,4), (0,1,3,4), (0,2,1,3), (0,2,1,4),
  (0,2,3,4), (0,3,1,2), (0,3,1,4), (0,3,2,4), (0,4,1,2),
  (0,4,1,3), (0,4,2,3), (1,2,0,3), (1,2,0,4), (1,2,3,4),
  (1,3,0,2), (1,3,0,4), (1,3,2,4), (1,4,0,2), (1,4,0,3),
  (1,4,2,3), (2,3,0,1), (2,3,0,4), (2,3,1,4), (2,4,0,1),
  (2,4,0,3), (2,4,1,3), (3,4,0,1), (3,4,0,2), (3,4,1,2)]

private def sameTriple (p q : Triangle) : Prop :=
   p = q ∨ p = (q.1,q.2.2,q.2.1) ∨ p = (q.2.1,q.1,q.2.2) ∨
   p = (q.2.1,q.2.2,q.1) ∨ p = (q.2.2,q.1,q.2.1) ∨ p = (q.2.2,q.2.1,q.1)

private instance (p q : Triangle) : Decidable (sameTriple p q) := by unfold sameTriple; infer_instance

private def samePair (p q r s : Triangle) : Prop :=
  (sameTriple p r ∧ sameTriple q s) ∨ (sameTriple p s ∧ sameTriple q r)

private instance (p q r s : Triangle) : Decidable (samePair p q r s) := by unfold samePair; infer_instance

/-- Every two distinct triples on five vertices share exactly one or two vertices. -/
private theorem classify : ∀ r s : Fin 10, r ≠ s →
    (∃ i : Fin 30, let h := commonEdges i
                  samePair (triAt r) (triAt s) (h.1,h.2.1,h.2.2.1) (h.1,h.2.1,h.2.2.2)) ∨
    (∃ i : Fin 20, let h := optionAt i
                  samePair (triAt r) (triAt s) (h.t,h.a,h.z) (h.t,h.b,h.c)) := by
  decide

private theorem edge_valid : ∀ i : Fin 30, let h := commonEdges i
    [h.1,h.2.1,h.2.2.1,h.2.2.2].Nodup ∧ h.2.2.1 < h.2.2.2 := by decide

private theorem leg_valid : ∀ i : Fin 20, let h := optionAt i
    h.a < h.b ∧ h.a < h.c ∧ h.z ≠ h.c ∧
    [h.t,h.b,h.c,h.z].Nodup ∧ [h.t,h.a,h.z,h.b].Nodup := by decide

private theorem can_set_sign : ∀ (i : Fin 20) (d : Bool),
    (d = true → (optionAt i).outer = true) →
    ∃ j : Fin 20, (optionAt j).toLegs = (optionAt i).toLegs ∧ (optionAt j).plus = d := by decide

private noncomputable def triVal (x : Fin 7 → ℝ) (w : Fin 5 → Fin 7) (q : Triangle) :=
  E827.score (x (w q.1)) (x (w q.2.1)) (x (w q.2.2))

private theorem squared_eq (a b c : ℝ) : squaredScore a b c = E827.score a b c := by
  unfold squaredScore E827.score
  ring

private theorem same_val {p q : Triangle} (h : sameTriple p q) (x : Fin 7 → ℝ) (w : Fin 5 → Fin 7) :
    triVal x w p = triVal x w q := by
  rcases h with h | h | h | h | h | h <;> rw [h] <;>
    simp only [triVal,E827.score,mul_comm,mul_left_comm]

private theorem copy_eq {p q r s : Triangle} (h : samePair p q r s)
    (x : Fin 7 → ℝ) (w : Fin 5 → Fin 7) (he : triVal x w p = triVal x w q) :
    triVal x w r = triVal x w s := by
  rcases h with ⟨hp,hq⟩ | ⟨hp,hq⟩
  · exact (same_val hp x w).symm.trans (he.trans (same_val hq x w))
  · exact (same_val hq x w).symm.trans (he.symm.trans (same_val hp x w))

def NoUnitFour (x : Fin 7 → ℝ) : Prop :=
  ∀ i j k l : Fin 7, [i,j,k,l].Nodup → x i * x j * x k * x l ≠ 1

def AllHigh (x : Fin 7 → ℝ) (w : Fin 5 → Fin 7) : Prop :=
  ∀ i j k l : Fin 5, [i,j,k,l].Nodup → 1 < x (w i) * x (w j) * x (w k) * x (w l)

def AllLow (x : Fin 7 → ℝ) (w : Fin 5 → Fin 7) : Prop :=
  ∀ i j k l : Fin 5, [i,j,k,l].Nodup → x (w i) * x (w j) * x (w k) * x (w l) < 1

/-- When plus is true, the left pair-product is greater. At a different apex
the left score is smaller exactly when the apex order agrees with plus. -/
structure Realizes (x : Fin 7 → ℝ) (w : Fin 5 → Fin 7) (p : Choice) : Prop where
  eqScore : edgeScore (realWeights x) (w p.t) (w p.a) (w p.z) =
            edgeScore (realWeights x) (w p.t) (w p.b) (w p.c)
  leftOrder : if p.plus then x (w p.b)*x (w p.c) < x (w p.a)*x (w p.z)
              else x (w p.a)*x (w p.z) < x (w p.b)*x (w p.c)
  apex : ∀ j : Fin 7, j ≠ w p.t →
    if (decide (j < w p.t) == p.plus) then
      edgeScore (realWeights x) j (w p.a) (w p.z) < edgeScore (realWeights x) j (w p.b) (w p.c)
    else
      edgeScore (realWeights x) j (w p.b) (w p.c) < edgeScore (realWeights x) j (w p.a) (w p.z)

/-- The strict pair-product order also holds for pair sums of real logarithms. -/
theorem Realizes.logOrder {x : Fin 7 → ℝ} {w : Fin 5 → Fin 7} {p : Choice}
    (h : Realizes x w p) (pos : ∀ i, 0 < x i) :
    if p.plus then Real.log (x (w p.b))+Real.log (x (w p.c)) < Real.log (x (w p.a))+Real.log (x (w p.z))
    else Real.log (x (w p.a))+Real.log (x (w p.z)) < Real.log (x (w p.b))+Real.log (x (w p.c)) := by
  have ho := h.leftOrder
  rw [← Real.log_mul (pos _).ne' (pos _).ne', ← Real.log_mul (pos _).ne' (pos _).ne']
  cases hp : p.plus <;> simp only [hp, Bool.false_eq_true, if_false, if_true] at ho ⊢ <;>
    exact Real.log_lt_log (mul_pos (pos _) (pos _)) ho

private theorem realizes_of_collision (x : Fin 7 → ℝ) (pos : ∀ i, 0 < x i) (ord : StrictMono x)
    (w : Fin 5 → Fin 7) (p : Choice)
    (eq : triVal x w (p.t,p.a,p.z) = triVal x w (p.t,p.b,p.c))
    (order : if p.plus then x (w p.b)*x (w p.c) < x (w p.a)*x (w p.z)
             else x (w p.a)*x (w p.z) < x (w p.b)*x (w p.c)) : Realizes x w p := by
  refine ⟨(real_edgeScore_eq_iff x pos ..).mpr eq, order, ?_⟩
  intro j hj
  have left := moving_apex_lt_iff (pos (w p.t)) (pos j) (pos (w p.a)) (pos (w p.z))
    (pos (w p.b)) (pos (w p.c)) eq
  have right := moving_apex_lt_iff (pos (w p.t)) (pos j) (pos (w p.b)) (pos (w p.c))
    (pos (w p.a)) (pos (w p.z)) eq.symm
  rcases lt_or_gt_of_ne hj with h | h <;> cases hp : p.plus <;>
    simp [hp,h,not_lt.mpr (le_of_lt h)] at order ⊢
  · exact (real_edgeScore_lt_iff x pos ..).mpr <| right.mpr <| mul_neg_of_pos_of_neg (sub_pos.mpr order) (sub_neg.mpr (ord h))
  · exact (real_edgeScore_lt_iff x pos ..).mpr <| left.mpr <| mul_neg_of_pos_of_neg (sub_pos.mpr order) (sub_neg.mpr (ord h))
  · exact (real_edgeScore_lt_iff x pos ..).mpr <| left.mpr <| mul_neg_of_neg_of_pos (sub_neg.mpr order) (sub_pos.mpr (ord h))
  · exact (real_edgeScore_lt_iff x pos ..).mpr <| right.mpr <| mul_neg_of_neg_of_pos (sub_neg.mpr order) (sub_pos.mpr (ord h))

private theorem no_common_edge (x : Fin 7 → ℝ) (pos : ∀ i, 0 < x i) (ord : StrictMono x)
    (gp : NoUnitFour x) (w : Fin 5 → Fin 7) (hw : StrictMono w) (i : Fin 30) :
    let h := commonEdges i
    triVal x w (h.1,h.2.1,h.2.2.1) ≠ triVal x w (h.1,h.2.1,h.2.2.2) := by
  let h := commonEdges i
  obtain ⟨hdif,hlt⟩ := edge_valid i
  have hgp := gp (w h.1) (w h.2.1) (w h.2.2.1) (w h.2.2.2) (hdif.map hw.injective)
  change E827.score _ _ _ ≠ E827.score _ _ _
  simp only [← squared_eq]
  rcases lt_or_gt_of_ne hgp with hl | hg
  · exact (swap_lt_of_product_lt (pos _) (pos _) (pos _) (pos _) (ord (hw hlt)) hl).ne'
  · exact (swap_lt_of_product_gt (pos _) (pos _) (pos _) (pos _) (ord (hw hlt)) hg).ne

private theorem exists_base_collision (x : Fin 7 → ℝ) (pos : ∀ i, 0 < x i) (ord : StrictMono x)
    (gp : NoUnitFour x) (w : Fin 5 → Fin 7) (hw : StrictMono w)
    (bad : ¬((fiveTriples (w 0) (w 1) (w 2) (w 3) (w 4)).map (tripleValue x)).Nodup) :
    ∃ i : Fin 20, let p := optionAt i
      triVal x w (p.t,p.a,p.z) = triVal x w (p.t,p.b,p.c) := by
  have collide : ¬ Function.Injective (fun i : Fin 10 => triVal x w (triAt i)) := by
    intro hi
    apply bad
    have list_eq : (fiveTriples (w 0) (w 1) (w 2) (w 3) (w 4)).map (tripleValue x) =
        List.ofFn (fun i : Fin 10 => triVal x w (triAt i)) := by
      simp [fiveTriples,tripleValue,triAt,triVal,List.ofFn_succ,squared_eq]
    rw [list_eq]
    exact List.nodup_ofFn.mpr hi
  have pair : ∃ i j : Fin 10, triVal x w (triAt i) = triVal x w (triAt j) ∧ i ≠ j := by
    by_contra! hn
    exact collide (fun i j he => hn i j he)
  obtain ⟨r,s,eq,ne⟩ := pair
  rcases classify r s ne with ⟨i,hi⟩ | ⟨i,hi⟩
  · exact ((no_common_edge x pos ord gp w hw i) (copy_eq hi x w eq)).elim
  · exact ⟨i, copy_eq hi x w eq⟩


/-- Every genuine non-rainbow window realizes one of its twenty options. For
a uniform four-product sign, only the outer pairing with its prescribed sign
can occur. No assumption is made about four-products involving repeated indices. -/
theorem bad_five_has_option (x : Fin 7 → ℝ) (pos : ∀ i, 0 < x i) (ord : StrictMono x)
    (gp : NoUnitFour x) (w : Fin 5 → Fin 7) (hw : StrictMono w)
    (bad : ¬((fiveTriples (w 0) (w 1) (w 2) (w 3) (w 4)).map (tripleValue x)).Nodup) :
    ∃ k : Fin 20, Realizes x w (optionAt k) ∧
      (AllHigh x w → (optionAt k).outer = true ∧ (optionAt k).plus = false) ∧
      (AllLow x w → (optionAt k).outer = true ∧ (optionAt k).plus = true) := by
  classical
  obtain ⟨i, he⟩ := exists_base_collision x pos ord gp w hw bad
  let localOrder : StrictMono (fun s => x (w s)) := ord.comp hw
  let q := optionAt i
  let dir := decide (x (w q.b)*x (w q.c) < x (w q.a)*x (w q.z))
  have allow (hd : dir = true) : q.outer = true := by
    obtain ⟨hab,_,_,_,_⟩ := leg_valid i
    apply decide_eq_true
    by_contra! hz
    have hp := mul_le_mul (localOrder hab).le (localOrder.monotone hz) (pos _).le (pos _).le
    exact (not_lt_of_ge hp) (of_decide_eq_true hd)
  obtain ⟨j, legs, signed⟩ := can_set_sign i dir allow
  let p := optionAt j
  have eq : triVal x w (p.t,p.a,p.z) = triVal x w (p.t,p.b,p.c) := by
    change triVal x w ((optionAt j).toLegs.t,(optionAt j).toLegs.a,(optionAt j).toLegs.z) =
      triVal x w ((optionAt j).toLegs.t,(optionAt j).toLegs.b,(optionAt j).toLegs.c)
    rw [legs]
    exact he
  have hsign : p.plus = decide (x (w p.b)*x (w p.c) < x (w p.a)*x (w p.z)) := by
    change (optionAt j).plus = decide (x (w (optionAt j).toLegs.b)*x (w (optionAt j).toLegs.c) <
      x (w (optionAt j).toLegs.a)*x (w (optionAt j).toLegs.z))
    rw [legs]
    exact signed
  obtain ⟨hab,hac,hzc,hn1,hn2⟩ := leg_valid j
  have hne := collision_pair_product_ne (pos _) (pos _) (pos _) (pos _) (pos _)
    (localOrder hab).ne (localOrder hac).ne eq
  have order : if p.plus then x (w p.b)*x (w p.c) < x (w p.a)*x (w p.z)
               else x (w p.a)*x (w p.z) < x (w p.b)*x (w p.c) := by
    rw [hsign]
    by_cases cmp : x (w p.b)*x (w p.c) < x (w p.a)*x (w p.z)
    · simp [cmp]
    · simpa [cmp] using (lt_of_le_of_ne (le_of_not_gt cmp) hne)
  have outer (uniform : AllHigh x w ∨ AllLow x w) : p.outer = true := by
    apply decide_eq_true
    by_contra! hle
    have zlt := localOrder (lt_of_le_of_ne hle hzc)
    apply no_collision_of_separated_extremes (pos _) (pos _) (pos _) (pos _) (pos _)
        (localOrder hab) (localOrder hac) zlt _ eq
    rcases uniform with high | low
    · exact Or.inl ⟨high _ _ _ _ hn1, high _ _ _ _ hn2⟩
    · exact Or.inr ⟨low _ _ _ _ hn1, low _ _ _ _ hn2⟩
  have extreme := extreme_leg_iff (pos _) (pos _) (pos _) (pos _) (pos _)
    (mul_pos (sub_pos.mpr (localOrder hab)) (sub_pos.mpr (localOrder hac))) eq
  refine ⟨j, realizes_of_collision x pos ord w p eq order, ?_, ?_⟩
  · intro high
    refine ⟨outer (.inl high), ?_⟩
    change p.plus = false
    rw [hsign]
    exact decide_eq_false (extreme.1.mpr (high _ _ _ _ hn1)).not_gt
  · intro low
    refine ⟨outer (.inr low), ?_⟩
    change p.plus = true
    rw [hsign]
    exact decide_eq_true (extreme.2.mpr (low _ _ _ _ hn1))

end E827Upper.Window
