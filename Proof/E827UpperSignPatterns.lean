module

public import Mathlib

@[expose] public section

/-! The sign patterns for four-term sums drawn from seven ordered logarithms. -/

namespace E827.SignPatterns

abbrev Quad := Fin 7 × Fin 7 × Fin 7 × Fin 7

/-- Lexicographic order, with increasing entries in each quadruple. -/
def quads : List Quad := do
  let a ← List.finRange 7
  let b ← List.finRange 7
  guard (a < b)
  let c ← List.finRange 7
  guard (b < c)
  let d ← List.finRange 7
  guard (c < d)
  pure (a,b,c,d)

def below (p q : Quad) : Bool :=
  decide (p.1 ≤ q.1 ∧ p.2.1 ≤ q.2.1 ∧ p.2.2.1 ≤ q.2.2.1 ∧ p.2.2.2 ≤ q.2.2.2)

/-- Enumerate upward-closed choices, keeping the positive coordinates of the processed prefix. -/
def enumerate (pre : List Quad) : List Quad → List (List Quad)
  | [] => [[]]
  | q :: qs =>
    let pos := (enumerate (q :: pre) qs).map (q :: ·)
    if pre.any (below · q) then pos else enumerate pre qs ++ pos

private theorem complete (p : Quad → Bool)
    (hp : ∀ a b, below a b = true → p a = true → p b = true)
    (pre qs : List Quad) (hpre : ∀ a ∈ pre, p a = true) : qs.filter p ∈ enumerate pre qs := by
  induction qs generalizing pre with
  | nil => simp [enumerate]
  | cons q qs ih =>
    by_cases hq : p q = true
    · have ht := ih (q :: pre) (by simpa [hq] using hpre)
      have hmem : q :: qs.filter p ∈ (enumerate (q :: pre) qs).map (q :: ·) :=
        List.mem_map.mpr ⟨_,ht,rfl⟩
      simp [enumerate,hq]
      split <;> simp_all
    · have hf : pre.any (below · q) = false := by
        apply Bool.eq_false_iff.mpr
        intro h
        obtain ⟨a,ha,hl⟩ := List.any_eq_true.mp h
        exact hq (hp a q hl (hpre a ha))
      simpa [enumerate,List.filter_cons,hq,hf] using
        (show qs.filter p ∈ enumerate pre qs ∨
          qs.filter p ∈ (enumerate (q :: pre) qs).map (q :: ·) from Or.inl (ih pre hpre))

def total (u : Fin 7 → ℝ) (q : Quad) : ℝ := u q.1 + u q.2.1 + u q.2.2.1 + u q.2.2.2

noncomputable def positives (u : Fin 7 → ℝ) := quads.filter (fun q => decide (0 < total u q))

def patterns := enumerate [] quads

theorem positives_mem {u : Fin 7 → ℝ} (hu : Monotone u) : positives u ∈ patterns := by
  apply complete
  · intro a b hab ha
    obtain ⟨h1,h2,h3,h4⟩ := of_decide_eq_true hab
    apply decide_eq_true
    have hs : total u a ≤ total u b :=
      add_le_add (add_le_add (add_le_add (hu h1) (hu h2)) (hu h3)) (hu h4)
    exact lt_of_lt_of_le (of_decide_eq_true ha) hs
  · simp

theorem quads_count : quads.length = 35 := by decide

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 30000 in
theorem patterns_count : patterns.length = 352 := by decide

end E827.SignPatterns
