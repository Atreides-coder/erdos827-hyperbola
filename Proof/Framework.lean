/-
The general-position and radius definitions below are adapted from
FormalConjectures/ErdosProblems/827.lean and FormalConjecturesForMathlib/Geometry/2d.lean,
Formal Conjectures commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53.
Copyright 2026 The Formal Conjectures Authors. Apache-2.0.
-/
module

public import Mathlib

@[expose] public section

scoped[EuclideanGeometry] notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
open scoped EuclideanGeometry

namespace EuclideanGeometry

def InGeneralPosition (X : Set ℝ²) : Prop :=
  (∀ ⦃a⦄, a ∈ X → ∀ ⦃b⦄, b ∈ X → ∀ ⦃c⦄, c ∈ X → a ≠ b → b ≠ c → a ≠ c →
    ¬ Collinear ℝ ({a,b,c} : Set ℝ²)) ∧
  ∀ U ⊆ X, U.ncard = 4 → ¬ Cospherical U

end EuclideanGeometry

namespace Erdos827

def OnCircleOfRadius (S : Finset ℝ²) (r : ℝ) : Prop :=
  ∃ c : ℝ², ∀ p ∈ S, dist p c = r

def HasDistinctCircumradii (S : Finset ℝ²) : Prop :=
  ∀ T ⊆ S, ∀ U ⊆ S, T.card = 3 → U.card = 3 → T ≠ U →
    ∀ r : ℝ, OnCircleOfRadius T r → ¬ OnCircleOfRadius U r

end Erdos827
