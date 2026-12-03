module

public import Proof.E827UpperOrderGlobalLookup

@[expose] public section

/-! Each certificate clause follows from a sign implication, an admissible
five-window, an excluded exception, or a closed walk containing a strict edge. -/
namespace E827Upper.Ordinary

inductive Rule where
  | up (lo hi : Nat)
  | row (n : Nat)
  | hom (w : Nat) (high : Bool)
  | exception (m : Nat)
  | cycle (first : Tagged) (rest : List Tagged)
  deriving Inhabited

def walk (start finish : Nat) : List Tagged → Bool
  | [] => start == finish
  | t :: ts => start == t.2.1 && walk t.2.2.1 finish ts

def justified (tab : Lookup) (cl : Clause) (t : Tagged) : Bool :=
  decide (t.1 ∈ cl ∧ t.1.1 < 455 ∧ t.2 ∈ facts tab t.1)

def rowClause (r : Nat) : Clause :=
  (List.range 20).map fun k => (35+20*r+k,true)

def homClause (tab : Lookup) (w : Nat) (b : Bool) : Clause :=
  (35+w,false) :: (tab.rowQuads[w/20]!).map (fun i => (i,!b))

def exceptionClause (m : Nat) : Clause :=
  (List.range 35).map (fun i => (i,!(m.testBit i)))

def valid (tab : Lookup) (r : Rule) (cl : Clause) : Bool :=
  match r with
  | .up a b => decide ((a,b) ∈ tab.upward ∧ cl = [(a,false),(b,true)])
  | .row n => decide (n < 21 ∧ cl = rowClause n)
  | .hom w b => decide (w < 420 ∧ w%4 ≠ (if b then 2 else 3) ∧ cl = homClause tab w b)
  | .exception m => decide (m ∈ hardMasks ∧ cl = exceptionClause m)
  | .cycle t ts =>
    t.2.2.2 && walk t.2.2.1 t.2.1 ts && (t::ts).all (justified tab cl)

private theorem weak_of_edge {s : Nat → ℝ} {e : Edge} (he : edgeHolds s e) :
    s e.1 ≤ s e.2.1 := by
  unfold edgeHolds at he
  split at he
  · exact he.le
  · exact he

private theorem walk_le {s : Nat → ℝ} {a b : Nat} {ts : List Tagged} (h : walk a b ts = true)
    (hs : ∀ t ∈ ts, edgeHolds s t.2) : s a ≤ s b := by
  induction ts generalizing a with
  | nil =>
    have h' : a = b := by simpa [walk] using h
    simp [h']
  | cons t ts ih =>
    have h' : a = t.2.1 ∧ walk t.2.2.1 b ts = true := by simpa [walk] using h
    rw [h'.1]
    exact (weak_of_edge (hs t (by simp))).trans (ih h'.2 (fun j hj => hs j (by simp [hj])))

def IsHard (p : Nat → Bool) : Prop :=
  ∃ m ∈ hardMasks, ∀ i : Fin 35, p i.val = m.testBit i.val

theorem clause_sound {tab : Lookup} {p : Nat → Bool} {s : Nat → ℝ}
    (hs : World tab p s) (hn : ¬ IsHard p) {r : Rule} {cl : Clause}
    (h : valid tab r cl = true) : cl.eval p = true := by
  classical
  by_contra hc
  have miss (l : Lit) (hl : l ∈ cl) : p l.1 ≠ l.2 := by
    intro hp
    apply hc
    exact List.any_eq_true.mpr ⟨l,hl,by simp [hp]⟩
  cases r with
  | up a b =>
    obtain ⟨hab,rfl⟩ := of_decide_eq_true h
    have h₁ : p a ≠ false := miss (a,false) (by simp)
    have h₂ : p b ≠ true := miss (b,true) (by simp)
    exact h₂ (hs.upward a b hab (by simpa using h₁))
  | row n =>
    obtain ⟨hlt,rfl⟩ := of_decide_eq_true h
    obtain ⟨k,hk⟩ := hs.choose ⟨n,hlt⟩
    exact miss (_,true) (List.mem_map.mpr ⟨k.val,List.mem_range.mpr k.isLt,rfl⟩) hk
  | hom w b =>
    obtain ⟨hw,hm,rfl⟩ := of_decide_eq_true h
    have hp : p (35+w) ≠ false := miss (35+w,false) (by simp [homClause])
    apply hm
    apply hs.uniform ⟨w,hw⟩ (by simpa using hp) b
    intro i hi
    have hbit : p i ≠ !b := miss (i,!b)
      (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,hi,rfl⟩))
    cases b <;> simpa using hbit
  | exception m =>
    obtain ⟨hm,rfl⟩ := of_decide_eq_true h
    apply hn
    refine ⟨m,hm,fun i => ?_⟩
    have hh : p i.val ≠ !(m.testBit i.val) := miss (i.val,!(m.testBit i.val))
      (List.mem_map.mpr ⟨i.val,List.mem_range.mpr i.isLt,rfl⟩)
    cases he : m.testBit i.val <;> simpa [he] using hh
  | cycle t ts =>
    have bits : (t.2.2.2 = true ∧ walk t.2.2.1 t.2.1 ts = true) ∧
        (t::ts).all (justified tab cl) = true := by simpa [valid, and_assoc] using h
    obtain ⟨hstrict,hw⟩ := bits.1
    have allEdges (j : Tagged) (hj : j ∈ t::ts) : edgeHolds s j.2 := by
      obtain ⟨hl,hbound,hfact⟩ := of_decide_eq_true (List.all_eq_true.mp bits.2 j hj)
      exact hs.relations j.1 hbound (miss j.1 hl) j.2 hfact
    have hfirst := allEdges t (by simp)
    have hlt : s t.2.1 < s t.2.2.1 := by simpa [edgeHolds,hstrict] using hfirst
    exact hlt.not_ge (walk_le hw (fun j hj => allEdges j (List.mem_cons_of_mem _ hj)))

end E827Upper.Ordinary
