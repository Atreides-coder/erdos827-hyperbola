module

public import Proof.E827UpperWindowSigns
public import Proof.E827UpperOrderGlobalLookup
public import Proof.Erdos827ScoreBridge

@[expose] public section

/-! Geometric interpretation of the ordinary 35-node order certificate.
The executable indexing checks identify the SAT lookup tables with swaps
and transported equalities between actual triangle scores. -/

namespace E827Upper.Ordinary
open E827.SignPatterns E827Upper.Window

abbrev Triple := Fin 7 × Fin 7 × Fin 7

/-- The 21 increasing windows in lexicographic order. -/
def win : Fin 21 → Fin 5 → Fin 7 := ![
![0,1,2,3,4],
  ![0,1,2,3,5],
  ![0,1,2,3,6],
  ![0,1,2,4,5],
  ![0,1,2,4,6],
  ![0,1,2,5,6],
  ![0,1,3,4,5],
  ![0,1,3,4,6],
  ![0,1,3,5,6],
  ![0,1,4,5,6],
  ![0,2,3,4,5],
  ![0,2,3,4,6],
  ![0,2,3,5,6],
  ![0,2,4,5,6],
  ![0,3,4,5,6],
  ![1,2,3,4,5],
  ![1,2,3,4,6],
  ![1,2,3,5,6],
  ![1,2,4,5,6],
  ![1,3,4,5,6],
  ![2,3,4,5,6]]
/-- The 35 distinct triangles in lexicographic order, used as SAT graph nodes. -/
def triples : List Triple := [
(0,1,2), (0,1,3), (0,1,4), (0,1,5), (0,1,6), (0,2,3), (0,2,4), (0,2,5), (0,2,6), (0,3,4), (0,3,5), (0,3,6), (0,4,5), (0,4,6), (0,5,6), (1,2,3), (1,2,4), (1,2,5), (1,2,6), (1,3,4), (1,3,5), (1,3,6), (1,4,5), (1,4,6), (1,5,6), (2,3,4), (2,3,5), (2,3,6), (2,4,5), (2,4,6), (2,5,6), (3,4,5), (3,4,6), (3,5,6), (4,5,6)]

private theorem win_mono (r : Fin 21) : StrictMono (win r) :=
  (by decide : ∀ r : Fin 21, StrictMono (win r)) r

private def sortedTri (a b c : Fin 7) : Triple :=
  (min a (min b c), max (min a b) (min (max a b) c), max a (max b c))

private def code (i j k : Fin 7) := triples.idxOf (sortedTri i j k)
/-- The triangle assigned to a node in the order certificate. -/
def decode (n : Nat) := triples[n]!

private def same3 (u v : Triple) : Prop :=
  u=v ∨ u=(v.1,v.2.2,v.2.1) ∨ u=(v.2.1,v.1,v.2.2) ∨
  u=(v.2.1,v.2.2,v.1) ∨ u=(v.2.2,v.1,v.2.1) ∨ u=(v.2.2,v.2.1,v.1)

private instance (u v : Triple) : Decidable (same3 u v) := by unfold same3; infer_instance

private theorem decode_ok : ∀ i j k : Fin 7, [i,j,k].Nodup →
    same3 (decode (code i j k)) (i,j,k) := by decide

noncomputable def realNode (x : Fin 7 → ℝ) (n : Nat) : ℝ :=
  let t := decode n
  edgeScore (realWeights x) t.1 t.2.1 t.2.2

private theorem real_node_code (x : Fin 7 → ℝ) (hp : ∀ i, 0 < x i)
    (i j k : Fin 7) (hk : [i,j,k].Nodup) :
    realNode x (code i j k) = edgeScore (realWeights x) i j k := by
  unfold realNode
  have h := decode_ok i j k hk
  rcases h with h|h|h|h|h|h <;> simp only [h,real_edgeScore x hp,E827.score,mul_comm,mul_left_comm]

private def quadAt (n : Nat) : Quad := quads[n]!
private def quadProduct (x : Fin 7 → ℝ) (t : Quad) : ℝ := x t.1*x t.2.1*x t.2.2.1*x t.2.2.2

private theorem quad_info : ∀ i : Fin 35, let q := quadAt i.val
    q.1<q.2.1 ∧ q.2.1<q.2.2.1 ∧ q.2.2.1<q.2.2.2 ∧ quads.idxOf q=i.val := by decide

private def orderedPair (s t : Nat) : Prop :=
  let a := quadAt s; let b := quadAt t
  s<35 ∧ t<35 ∧ a.1≤b.1 ∧ a.2.1≤b.2.1 ∧ a.2.2.1≤b.2.2.1 ∧ a.2.2.2≤b.2.2.2
private instance (s t : Nat) : Decidable (orderedPair s t) := by unfold orderedPair; infer_instance
private theorem upward_ok : upTable.all (fun p => decide (orderedPair p.1 p.2)) = true := by decide

private def windowQuadIds (r : Fin 21) : List Nat :=
  subQuads.map fun q => quads.idxOf (win r q.1, win r q.2.1, win r q.2.2.1, win r q.2.2.2)

private theorem row_ids_ok : ∀ r : Fin 21, rowQuadTable[r.val]! = windowQuadIds r := by decide

/-- The six choices of common edge and exchanged third vertices in a quadruple. -/
private def exchange (q : Quad) : List Quad :=
  let a := q.1; let b := q.2.1; let c := q.2.2.1; let d := q.2.2.2
  [(a,b,c,d), (a,c,b,d), (a,d,b,c), (b,c,a,d), (b,d,a,c), (c,d,a,b)]

private def swapCodes (q : Quad) := (exchange q).map fun p =>
  (code p.1 p.2.1 p.2.2.1, code p.1 p.2.1 p.2.2.2)

private theorem swap_codes_ok : ∀ i : Fin 35, swapTable[i.val]! = swapCodes (quadAt i.val) := by decide

private def equalCodes (r : Fin 21) (k : Fin 20) :=
  let w := win r; let o := optionAt k
  (code (w o.t) (w o.a) (w o.z), code (w o.t) (w o.b) (w o.c))

private def outside (r : Fin 21) := (List.finRange 7).filter (fun j =>
  (List.finRange 5).all (fun s => decide (win r s ≠ j)))

private def moveCodes (r : Fin 21) (k : Fin 20) :=
  let w := win r; let o := optionAt k
  (outside r).map fun j =>
    let left := code j (w o.a) (w o.z); let right := code j (w o.b) (w o.c)
    if decide (j < w o.t) == o.plus then (left,right) else (right,left)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem equality_codes_ok : ∀ (r : Fin 21) (k : Fin 20),
    equalityTable[20*r.val+k.val]! = equalCodes r k := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem moved_codes_ok : ∀ (r : Fin 21) (k : Fin 20),
    transferTable[20*r.val+k.val]! = moveCodes r k := by decide

private theorem opt_good : ∀ k : Fin 20, let o := optionAt k
    [o.t,o.a,o.z].Nodup ∧ [o.t,o.b,o.c].Nodup ∧ o.a≠o.z ∧ o.b≠o.c ∧
    (o.outer=true → o.plus=false → k.val % 4 = 2) ∧
    (o.outer=true → o.plus=true → k.val % 4 = 3) := by decide

private theorem outside_diff {r : Fin 21} {j : Fin 7} (h : j ∈ outside r) (a : Fin 5) :
    j ≠ win r a := by
  have hi := of_decide_eq_true (List.all_eq_true.mp (List.mem_filter.mp h).2 a (List.mem_finRange a))
  exact Ne.symm hi

private theorem real_eq_codes {x : Fin 7 → ℝ} (pos : ∀ i, 0 < x i) {r : Fin 21} {k : Fin 20}
    (h : Realizes x (win r) (optionAt k)) :
    realNode x (equalCodes r k).1 = realNode x (equalCodes r k).2 := by
  obtain ⟨h1,h2,-⟩ := opt_good k
  unfold equalCodes
  rw [real_node_code x pos _ _ _ (h1.map (win_mono r).injective),
      real_node_code x pos _ _ _ (h2.map (win_mono r).injective)]
  exact h.eqScore

private theorem real_move_codes {x : Fin 7 → ℝ} (pos : ∀ i, 0 < x i) {r : Fin 21} {k : Fin 20}
    (h : Realizes x (win r) (optionAt k)) :
    ∀ e ∈ moveCodes r k, realNode x e.1 < realNode x e.2 := by
  intro e he
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp he
  obtain ⟨_,_,haz,hbc,_⟩ := opt_good k
  have hd1 : [j,win r (optionAt k).a,win r (optionAt k).z].Nodup := by
    simp [outside_diff hj, (win_mono r).injective.ne haz]
  have hd2 : [j,win r (optionAt k).b,win r (optionAt k).c].Nodup := by
    simp [outside_diff hj, (win_mono r).injective.ne hbc]
  have val := h.apex j (outside_diff hj _)
  dsimp only
  split <;> rename_i hs <;> simp [hs] at val <;>
    rw [real_node_code x pos _ _ _ hd1, real_node_code x pos _ _ _ hd2] <;> exact val

private theorem mask_prod {x : Fin 7 → ℝ} (hp : ∀ i, 0 < x i) {m : ℕ}
    (hm : E827Hard.Matches x m) (i : Fin 35) :
    if m.testBit i.val then 1 < quadProduct x (quadAt i.val) else quadProduct x (quadAt i.val) < 1 := by
  obtain ⟨hi,hj,hk,hidx⟩ := quad_info i
  simpa only [hidx,quadProduct] using product_sign_of_matches hp hm hi hj hk

private theorem up_mono {x : Fin 7 → ℝ} (hp : ∀ i, 0 < x i) (ord : StrictMono x)
    {m : ℕ} (hm : E827Hard.Matches x m) (a b : Nat) (ha : (a,b) ∈ upTable)
    (hv : m.testBit a = true) : m.testBit b = true := by
  obtain ⟨ha,hb,h1,h2,h3,h4⟩ := of_decide_eq_true (List.all_eq_true.mp upward_ok _ ha)
  have one := mask_prod hp hm ⟨a,ha⟩
  have two := mask_prod hp hm ⟨b,hb⟩
  change (if m.testBit a then 1 < quadProduct x (quadAt a) else _) at one
  change (if m.testBit b then 1 < quadProduct x (quadAt b) else _) at two
  simp [hv] at one
  by_contra! hf
  simp [hf] at two
  have bound : quadProduct x (quadAt a) ≤ quadProduct x (quadAt b) := by
    unfold quadProduct
    exact mul_le_mul (mul_le_mul (mul_le_mul (ord.monotone h1) (ord.monotone h2) (hp _).le (hp _).le)
      (ord.monotone h3) (hp _).le (mul_pos (hp _) (hp _)).le) (ord.monotone h4) (hp _).le
      (mul_pos (mul_pos (hp _) (hp _)) (hp _)).le
  exact (one.trans_le bound).not_gt two

private theorem swap_step {x : Fin 7 → ℝ} (hp : ∀ i, 0 < x i) (ord : StrictMono x)
    {a b u v : Fin 7} (huv : u<v) (h1 : [a,b,u].Nodup) (h2 : [a,b,v].Nodup)
    (s : Bool) (hs : if s then 1 < x a*x b*x u*x v else x a*x b*x u*x v < 1) :
    if s then realNode x (code a b u) < realNode x (code a b v)
      else realNode x (code a b v) < realNode x (code a b u) := by
  rw [real_node_code x hp _ _ _ h1,real_node_code x hp _ _ _ h2]
  have eq (i j k : Fin 7) : squaredScore (x i) (x j) (x k) = E827.score (x i) (x j) (x k) := by
    unfold squaredScore E827.score
    ring
  cases s <;> simp only [Bool.false_eq_true,if_false,if_true] at hs ⊢
  · apply (real_edgeScore_lt_iff x hp ..).mpr
    simp only [← eq]
    exact swap_lt_of_product_lt (hp _) (hp _) (hp _) (hp _) (ord huv) hs
  · apply (real_edgeScore_lt_iff x hp ..).mpr
    simp only [← eq]
    exact swap_lt_of_product_gt (hp _) (hp _) (hp _) (hp _) (ord huv) hs

private theorem real_swap_codes {x : Fin 7 → ℝ} (hp : ∀ i, 0 < x i) (ord : StrictMono x)
    {m : ℕ} (hm : E827Hard.Matches x m) (i : Fin 35) :
    ∀ e ∈ swapCodes (quadAt i.val),
      if m.testBit i.val then realNode x e.1 < realNode x e.2 else realNode x e.2 < realNode x e.1 := by
  obtain ⟨hi,hj,hk,_⟩ := quad_info i
  have sign := mask_prod hp hm i
  intro e he
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp he
  dsimp only
  unfold exchange at hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;>
    apply swap_step hp ord (by dsimp only; omega) (by simp; omega) (by simp; omega) _ <;>
    simpa only [quadProduct,mul_comm,mul_left_comm,mul_assoc] using sign

private def assignment (m : Nat) (choice : Fin 21 → Fin 20) (n : Nat) : Bool :=
  if n<35 then m.testBit n else decide ((choice (Fin.ofNat 21 ((n-35)/20))).val = (n-35)%20)

private theorem assignment_option (m : Nat) (choose : Fin 21 → Fin 20) (r : Fin 21) (k : Fin 20) :
    assignment m choose (35+20*r.val+k.val) = decide (choose r=k) := by
  have hlt := k.isLt
  have h1 : ¬ 35+20*r.val+k.val<35 := by omega
  have h2 : (35+20*r.val+k.val-35) / 20 = r.val := by omega
  have h3 : (35+20*r.val+k.val-35) % 20 = k.val := by omega
  have h4 : Fin.ofNat 21 r.val = r := by apply Fin.ext; simp
  simp only [assignment,h1,if_false,h2,h3,h4,Fin.ext_iff]

/-- A failure to find a rainbow ordered selection supplies an actual real
world for the ordinary certificate, with exactly the prescribed sign bits. -/
theorem exists_world_of_no_selection (x : Fin 7 → ℝ) (pos : ∀ i, 0 < x i) (ord : StrictMono x)
    (m : Nat) (hm : E827Hard.Matches x m)
    (bad : ¬ ∃ e : Fin 5 ↪o Fin 7, (E827.fiveScores (fun i => x (e i))).Nodup) :
    ∃ (p : Nat → Bool) (s : Nat → ℝ), World tables p s ∧ ∀ i : Fin 35, p i.val = m.testBit i.val := by
  classical
  have windowBad (r : Fin 21) :
      ¬ ((fiveTriples (win r 0) (win r 1) (win r 2) (win r 3) (win r 4)).map (tripleValue x)).Nodup := by
    intro hd
    let e := OrderEmbedding.ofStrictMono (win r) (win_mono r)
    apply bad
    refine ⟨e,?_⟩
    have eq (u v w : ℝ) : squaredScore u v w = E827.score u v w := by unfold squaredScore E827.score; ring
    simpa [E827.fiveScores,E827.fiveScoreTriples,fiveTriples,tripleValue,e,eq] using hd
  have each (r : Fin 21) :=
    bad_five_has_option x pos ord (noUnitFour_of_matches pos hm) (win r) (win_mono r) (windowBad r)
  choose chosen real above below using each
  let p := assignment m chosen
  refine ⟨p,realNode x,?_,fun i => by simp [p,assignment,i.isLt]⟩
  constructor
  · intro a b hi hpa
    obtain ⟨ha,hb,_⟩ := of_decide_eq_true (List.all_eq_true.mp upward_ok _ hi)
    have : m.testBit a = true := by simpa [p,assignment,ha] using hpa
    simpa [p,assignment,hb] using up_mono pos ord hm a b hi this
  · intro r
    refine ⟨chosen r,?_⟩
    simp [p,assignment_option]
  · intro g hz v hall
    let r : Fin 21 := ⟨g.val/20,by have := g.isLt; omega⟩
    let k : Fin 20 := ⟨g.val%20,Nat.mod_lt _ (by decide)⟩
    have hsplit : 20*r.val+k.val = g.val := by dsimp [r,k]; omega
    have he : chosen r = k := by
      have ht : assignment m chosen (35+20*r.val+k.val) = true := by simpa [Nat.add_assoc,hsplit,p] using hz
      simpa [assignment_option] using ht
    have uni : uniformMask m (win r) v = true := by
      apply List.all_eq_true.mpr
      intro q hq
      let n := quads.idxOf (win r q.1,win r q.2.1,win r q.2.2.1,win r q.2.2.2)
      have mem : n ∈ rowQuadTable[r.val]! := by
        rw [row_ids_ok]; exact List.mem_map.mpr ⟨q,hq,rfl⟩
      have hbound : n<35 := by
        have valid : ∀ r : Fin 21, rowQuadTable[r.val]!.all (fun i => decide (i<35)) = true := by decide
        exact of_decide_eq_true (List.all_eq_true.mp (valid r) n mem)
      have hbit := hall n mem
      simpa [p,assignment,hbound,n] using hbit
    have mod_eq : g.val%4=k.val%4 := by dsimp [k]; omega
    rw [mod_eq,← he]
    obtain ⟨_,_,_,_,ph,pl⟩ := opt_good (chosen r)
    cases v
    · obtain ⟨h1,h2⟩ := below r (allLow_of_mask pos hm _ (win_mono r) uni)
      exact pl h1 h2
    · obtain ⟨h1,h2⟩ := above r (allHigh_of_mask pos hm _ (win_mono r) uni)
      exact ph h1 h2
  · rintro ⟨n,b⟩ hb hn e he
    change p n ≠ b at hn
    change n<455 at hb
    by_cases small : n<35
    · let i : Fin 35 := ⟨n,small⟩
      have hbits : m.testBit n ≠ b := by simpa [p,assignment,small] using hn
      change e ∈ facts tables (n,b) at he
      simp only [facts,small,if_true,tables] at he
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp he
      have ht' : t ∈ swapCodes (quadAt i.val) := by rw [← swap_codes_ok i]; exact ht
      have hs := real_swap_codes pos ord hm i t ht'
      cases hbit : m.testBit n <;> cases b <;> simp_all [edgeHolds,i]
    · let r : Fin 21 := ⟨(n-35)/20, by omega⟩
      let k : Fin 20 := ⟨(n-35)%20,Nat.mod_lt _ (by decide)⟩
      have hsplit : 20*r.val+k.val = n-35 := by dsimp [r,k]; omega
      have heq : 35+20*r.val+k.val=n := by omega
      cases b
      · have htrue : p n = true := by simpa using hn
        have hc : chosen r=k := by
          rw [← heq] at htrue
          simpa [p,assignment_option] using htrue
        have hreal : Realizes x (win r) (optionAt k) := hc ▸ real r
        simp only [facts,small,if_false,tables,Bool.false_eq_true] at he
        rw [← hsplit,equality_codes_ok,moved_codes_ok] at he
        simp only [List.mem_cons,List.mem_map] at he
        rcases he with rfl|rfl|⟨t,ht,rfl⟩
        · exact (real_eq_codes pos hreal).le
        · exact (real_eq_codes pos hreal).ge
        · exact real_move_codes pos hreal _ ht
      · simp [facts,small] at he

end E827Upper.Ordinary
