module

public import Proof.E827UpperOrderGlobalRules

@[expose] public section

/-! A checker for consecutive blocks of justified clauses. -/
namespace E827Upper.Ordinary

def validBlock : List Rule → List Clause → Bool
  | [], [] => true
  | r::rs, c::cs => valid tables r c && validBlock rs cs
  | _, _ => false

def AllClauses (p : Nat → Bool) (a : Array Clause) : Prop :=
  ∀ c ∈ a, c.eval p = true

theorem soundBlock {p : Nat → Bool} {s : Nat → ℝ} (hs : World tables p s) (hn : ¬IsHard p)
    (as : Array Rule) (cs : Array Clause) (hb : validBlock as.toList cs.toList = true) :
    AllClauses p cs := by
  have aux (rs : List Rule) (cs : List Clause) (h : validBlock rs cs = true) :
      ∀ c ∈ cs, c.eval p = true := by
    induction rs generalizing cs with
    | nil =>
      cases cs with
      | nil => simp
      | cons _ _ => simp [validBlock] at h
    | cons r rs ih =>
      cases cs with
      | nil => simp
      | cons c cs =>
        have b : valid tables r c = true ∧ validBlock rs cs = true := by simpa [validBlock] using h
        intro j hj
        rcases List.mem_cons.mp hj with rfl | h'
        · exact clause_sound hs hn b.1
        · exact ih cs b.2 j h'
  exact fun c hc => aux _ _ hb c (by simpa using hc)

theorem soundAppend {p : Nat → Bool} {a b : Array Clause}
    (ha : AllClauses p a) (hb : AllClauses p b) : AllClauses p (a ++ b) :=
  fun c hc => (Array.mem_append.mp hc).elim (ha c) (hb c)

end E827Upper.Ordinary
