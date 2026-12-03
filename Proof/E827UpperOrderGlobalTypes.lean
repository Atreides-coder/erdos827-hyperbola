module

public import Mathlib.Data.Real.Basic
public import Proof.E827UpperOrderClause

@[expose] public section

/-! Finite order data for seven ordered squared hyperbola parameters. Variables
0..34 are four-product signs and variable 35+20r+k is option k in window r. -/
namespace E827Upper.Ordinary
abbrev Lit := Nat × Bool
abbrev Edge := Nat × Nat × Bool
abbrev Tagged := Lit × Edge
abbrev Clause := ListClause Nat

def edgeHolds (s : Nat → ℝ) (e : Edge) : Prop :=
  if e.2.2 then s e.1 < s e.2.1 else s e.1 ≤ s e.2.1

structure Lookup where
  upward : List (Nat × Nat)
  rowQuads : Array (List Nat)
  swaps : Array (List (Nat × Nat))
  equalPairs : Array (Nat × Nat)
  transferred : Array (List (Nat × Nat))

def facts (tab : Lookup) (lit : Lit) : List Edge :=
  if lit.1 < 35 then
    (tab.swaps[lit.1]!).map fun p =>
      if lit.2 then (p.2,p.1,true) else (p.1,p.2,true)
  else if lit.2 then [] else
    let j := lit.1 - 35
    let p := tab.equalPairs[j]!
    (p.1,p.2,false) :: (p.2,p.1,false) ::
      (tab.transferred[j]!).map (fun a => (a.1,a.2,true))

/-- All assumptions are necessary order conditions, before inspecting any
cycle or propositional proof. Each selected witness yields its equality in
both weak directions and a strict comparison at each external apex. -/
structure World (tab : Lookup) (p : Nat → Bool) (s : Nat → ℝ) : Prop where
  upward : ∀ a b, (a,b) ∈ tab.upward → p a = true → p b = true
  choose : ∀ r : Fin 21, ∃ k : Fin 20, p (35 + 20*r.val + k.val) = true
  uniform : ∀ w : Fin 420, p (35+w.val) = true → ∀ b : Bool,
    (∀ i ∈ tab.rowQuads[w.val / 20]!, p i = b) → w.val % 4 = (if b then 2 else 3)
  relations : ∀ lit : Lit, lit.1 < 455 → p lit.1 ≠ lit.2 →
    ∀ e ∈ facts tab lit, edgeHolds s e

end E827Upper.Ordinary
