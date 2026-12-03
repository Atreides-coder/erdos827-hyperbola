module

public import Proof.Erdos827UpperBridge
public import Proof.Erdos827ScoreBridge

@[expose] public section

/-! Conditional upper bound on the rectangular hyperbola. All the geometry
is discharged here. The remaining statement is a selection problem on seven
ordered positive reals, stated explicitly as `SevenScoreSelection`. -/

open EuclideanGeometry
open scoped EuclideanGeometry

namespace E827

/-- The unresolved seven-parameter selection statement used by the reduction. -/
def SevenScoreSelection : Prop :=
  ∀ x : Fin 7 → ℝ, (∀ i, 0 < x i) → StrictMono x →
    (∀ i j k l, i < j → j < k → k < l →
      Real.log (x i) + Real.log (x j) + Real.log (x k) + Real.log (x l) ≠ 0) →
    ∃ e : Fin 5 ↪o Fin 7, (fiveScores (fun i => x (e i))).Nodup

/-- Sort the squared magnitudes of the seven admissible parameters while
retaining the signed parameters belonging to the input set. -/
theorem exists_ordered_seven {s : Finset ℝ} (hn : 13 ≤ s.card)
    (hnz : ∀ x ∈ s, x ≠ 0) {S : Set ℝ²} (hg : InGeneralPosition S)
    (hS : ∀ x ∈ s, point x ∈ S) :
    ∃ u : Fin 7 → ℝ, (∀ i, u i ∈ s) ∧ StrictMono (fun i => (u i)^2) ∧
      ∀ i j k l, i < j → j < k → k < l →
        Real.log ((u i)^2) + Real.log ((u j)^2) +
        Real.log ((u k)^2) + Real.log ((u l)^2) ≠ 0 := by
  classical
  obtain ⟨t, hts, ht, hlog, hfour⟩ := exists_seven_log_admissible hn hnz hg hS
  have hinj : Set.InjOn (fun a : ℝ => a^2) (↑t : Set ℝ) :=
    fun _ ha _ hb h => hlog ha hb (congrArg Real.log h)
  let sqs := t.image (fun a : ℝ => a^2)
  have hc : sqs.card = 7 := (Finset.card_image_of_injOn hinj).trans ht
  let e := sqs.orderIsoOfFin hc
  have pick (i : Fin 7) : ∃ a ∈ t, a^2 = (e i : ℝ) := Finset.mem_image.mp (e i).property
  choose u hu he using pick
  have hord : StrictMono (fun i => (u i)^2) := by
    intro i j hij
    change (u i)^2 < (u j)^2
    rw [he i, he j]
    exact e.strictMono hij
  have ui : Function.Injective u := fun _ _ h => hord.injective (congrArg (fun a : ℝ => a^2) h)
  refine ⟨u, fun i => hts (hu i), hord, ?_⟩
  intro i j k l hij hjk hkl
  exact hfour (u i) (hu i) (u j) (hu j) (u k) (hu k) (u l) (hu l)
    (ui.ne hij.ne) (ui.ne (hij.trans hjk).ne) (ui.ne ((hij.trans hjk).trans hkl).ne)
    (ui.ne hjk.ne) (ui.ne (hjk.trans hkl).ne) (ui.ne hkl.ne)

/-- Parameterized version: the seven-score selection implies the existence of
five actual Euclidean points with all ten circumradii distinct. -/
theorem good_five_of_parameters (hseven : SevenScoreSelection) {s : Finset ℝ}
    (hn : 13 ≤ s.card) (hnz : ∀ x ∈ s, x ≠ 0) {S : Finset ℝ²}
    (hg : InGeneralPosition (S : Set ℝ²)) (hS : ∀ x ∈ s, point x ∈ S) :
    ∃ T ⊆ S, T.card = 5 ∧ Erdos827.HasDistinctCircumradii T := by
  classical
  obtain ⟨u, hu, hord, hfour⟩ := exists_ordered_seven hn hnz hg hS
  obtain ⟨e, he⟩ := hseven (fun i => (u i)^2)
    (fun i => sq_pos_of_ne_zero (hnz _ (hu i))) hord hfour
  let v : Fin 5 → ℝ := fun i => u (e i)
  have vn (i : Fin 5) : v i ≠ 0 := hnz _ (hu _)
  have ui : Function.Injective u := fun _ _ h => hord.injective (congrArg (fun a : ℝ => a^2) h)
  have vi : Function.Injective v := ui.comp e.injective
  refine ⟨Finset.univ.image (fun i => point (v i)), ?_, ?_, hasDistinctCircumradii_of_fiveScores v vn vi he⟩
  · intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    exact hS _ (hu (e i))
  · have hp : Function.Injective (fun i => point (v i)) := point_injective.comp vi
    rw [Finset.card_image_of_injective _ hp]
    simp

/-- On xy = 1 the horizontal coordinate determines the point. -/
private theorem eta_hyperbola (p : ℝ²) (hp : p 0 * p 1 = 1) : point (p 0) = p := by
  have hzero : p 0 ≠ 0 := by intro hz; simp [hz] at hp
  have hy : p 1 = 1 / p 0 := (eq_div_iff hzero).2 (by rwa [mul_comm])
  apply PiLp.ext
  intro i
  fin_cases i
  · rfl
  · change (p 0)⁻¹ = p 1
    rw [hy, one_div]

/-- Conditional reduction in the original Euclidean predicate, for arbitrary
finite sets on the standard rectangular hyperbola. -/
theorem good_five_on_hyperbola_of_seven (hseven : SevenScoreSelection) {S : Finset ℝ²}
    (hn : 13 ≤ S.card) (hg : InGeneralPosition (S : Set ℝ²))
    (hxy : ∀ p ∈ S, p 0 * p 1 = 1) :
    ∃ T ⊆ S, T.card = 5 ∧ Erdos827.HasDistinctCircumradii T := by
  classical
  let s : Finset ℝ := S.image (fun p => p 0)
  have hi : Set.InjOn (fun p : ℝ² => p 0) (↑S : Set ℝ²) := by
    intro p hp q hq h
    exact (eta_hyperbola p (hxy p hp)).symm.trans ((congrArg point h).trans (eta_hyperbola q (hxy q hq)))
  have hcard : s.card = S.card := Finset.card_image_of_injOn hi
  apply good_five_of_parameters (s := s) hseven (hcard.symm ▸ hn) _ hg
  · intro a ha
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
    rw [eta_hyperbola p (hxy p hp)]
    exact hp
  · intro a ha
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
    intro hz
    have hh := hxy p hp
    simp [hz] at hh

end E827
