module

public import Proof.Erdos827Thirteen

public section

open EuclideanGeometry

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

namespace RectangularHyperbola

/-- Thirteen is the least number of points that guarantees a five-point subset with
ten pairwise distinct circumradii on the rectangular hyperbola xy = 1.
General position excludes collinear triples and concyclic quadruples. -/
theorem sharp_threshold :
    let generalPosition := fun (X : Set Plane) =>
      (∀ ⦃a⦄, a ∈ X → ∀ ⦃b⦄, b ∈ X → ∀ ⦃c⦄, c ∈ X → a ≠ b → b ≠ c → a ≠ c →
        ¬ Collinear ℝ ({a,b,c} : Set Plane)) ∧
      ∀ U ⊆ X, U.ncard = 4 → ¬ Cospherical U
    let onCircle := fun (U : Finset Plane) (r : ℝ) =>
      ∃ c : Plane, ∀ p ∈ U, dist p c = r
    let distinctRadii := fun (T : Finset Plane) =>
      ∀ U ⊆ T, ∀ V ⊆ T, U.card = 3 → V.card = 3 → U ≠ V →
        ∀ r : ℝ, onCircle U r → ¬ onCircle V r
    IsLeast {m : ℕ | ∀ S : Finset Plane, S.card = m →
      generalPosition (S : Set Plane) → (∀ p ∈ S, p 0 * p 1 = 1) →
      ∃ T ⊆ S, T.card = 5 ∧ distinctRadii T} 13 := by
  exact E827.rectangular_hyperbola_sharp

end RectangularHyperbola
