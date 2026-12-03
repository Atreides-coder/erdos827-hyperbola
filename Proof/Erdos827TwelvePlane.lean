module

public import Proof.Erdos827TwelveLabels
public import Proof.Erdos827PaschCover
public import Proof.Erdos827PaschExistence
public import Proof.Erdos827PlaneGeometry

@[expose] public section

/-! A twelve-point obstruction for the planar Erdős problem 827. -/

open EuclideanGeometry
open scoped EuclideanGeometry

namespace E827

private theorem exists_box_and_lines :
    ∃ x : Fin 6 → ℝ, Box x ∧ ∀ a : Fin 4, value x (line a) = 495/16 := by
  obtain ⟨b,d,f,hb,hb',hd,hd',hf,hf',hdf,hbd,hbf⟩ := pasch_exists
  let x : Fin 6 → ℝ := ![1/16,b,1/2,d,4,f]
  refine ⟨x, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [x, lower, upper] <;> constructor <;> linarith
  · have s (a b c : ℝ) : score b a c = score a b c := by unfold score; ring
    intro a
    fin_cases a
    · change score (1/16) (1/2) 4 = _
      norm_num [score]
    · simpa [line,value,x] using hdf
    · simpa [line,value,x] using (s (1/2) b d).trans hbd
    · change score b 4 f = _
      exact (s 4 b f).trans hbf

/-- A signed witness. Recording its indexing also gives a sharpness witness
on the positive branch. -/
theorem signed_twelve_witness :
    ∃ (x : Fin 6 → ℝ) (X : Finset ℝ²), Box x ∧
      X = Finset.univ.image (fun i : Label => point (parameter x i)) ∧ X.card = 12 ∧ InGeneralPosition (X : Set ℝ²) ∧
      (∀ p ∈ X, p 0 * p 1 = 1) ∧
      ∀ Y ⊆ X, Y.card = 5 → ¬ Erdos827.HasDistinctCircumradii Y := by
  classical
  obtain ⟨x,hx,hl⟩ := exists_box_and_lines
  let z : Label → ℝ² := fun i => point (parameter x i)
  let X := Finset.univ.image z
  have hinj : Function.Injective z := point_injective.comp (parameter_inj hx)
  refine ⟨x, X, hx, rfl, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj]
    decide
  · have hgp := inGeneralPosition_range (parameter x) (parameter_ne_zero hx) (four_product_ne hx)
    simpa [X,z] using hgp
  · intro p hp
    obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp hp
    change parameter x i * (parameter x i)⁻¹ = 1
    exact mul_inv_cancel₀ (parameter_ne_zero hx i)
  · intro Y hY hc good
    let b := Fintype.equivFinOfCardEq (α := Y) (n := 5) (by simpa using hc)
    let g : Fin 5 ↪ ℝ² := ⟨fun i => (b.symm i).val, Subtype.val_injective.comp b.symm.injective⟩
    have hg (i : Fin 5) : g i ∈ Y := (b.symm i).property
    have hp (i : Fin 5) : ∃ t : Label, z t = g i := by
      obtain ⟨t,-,ht⟩ := Finset.mem_image.mp (hY (hg i))
      exact ⟨t, ht⟩
    choose t ht using hp
    obtain ⟨i,j,k,p,q,r,h1,h2,hd,he⟩ := five_positions hl (fun i => (t i).1)
    have mapped (a b c : Fin 5) : ({a,b,c} : Finset _).map g = {g a,g b,g c} := by simp
    have circle (a b c : Fin 5) : Erdos827.OnCircleOfRadius {g a,g b,g c}
        (Real.sqrt (score (x (t a).1) (x (t b).1) (x (t c).1))/2) := by
      have h := onCircleOfRadius_point (parameter_ne_zero hx (t a))
        (parameter_ne_zero hx (t b)) (parameter_ne_zero hx (t c))
      simpa only [← ht, z, parameter_sq hx] using h
    apply good _ (show ({g i,g j,g k} : Finset _) ⊆ Y by simp [Finset.insert_subset_iff,hg]) _
      (show ({g p,g q,g r} : Finset _) ⊆ Y by simp [Finset.insert_subset_iff,hg])
      (by rwa [← mapped, Finset.card_map]) (by rwa [← mapped, Finset.card_map])
      (fun h => hd (Finset.map_injective g (by simpa [mapped] using h))) _ (circle i j k)
    rw [he]
    exact circle p q r

/-- Twelve points on the rectangular hyperbola in planar general position,
with no five having ten distinct circumradii, in the original problem's definitions. -/
theorem twelve_point_obstruction :
    ∃ X : Finset ℝ², X.card = 12 ∧ InGeneralPosition (X : Set ℝ²) ∧
      (∀ p ∈ X, p 0 * p 1 = 1) ∧
      ∀ Y ⊆ X, Y.card = 5 → ¬ Erdos827.HasDistinctCircumradii Y := by
  obtain ⟨_,X,-,-,hX⟩ := signed_twelve_witness
  exact ⟨X,hX⟩

/-- The six points with positive parameter alone already obstruct a rainbow five. -/
theorem six_positive_obstruction :
    ∃ S : Finset ℝ², S.card = 6 ∧ InGeneralPosition (S : Set ℝ²) ∧
      (∀ p ∈ S, 0 < p 0 ∧ p 0 * p 1 = 1) ∧
      ∀ Y ⊆ S, Y.card = 5 → ¬ Erdos827.HasDistinctCircumradii Y := by
  classical
  obtain ⟨x,X,hx,hX,-,hgp,hconic,hbad⟩ := signed_twelve_witness
  let z (i : Fin 6) := point (parameter x (i,true))
  let S := Finset.univ.image z
  have hSX : S ⊆ X := by
    intro p hp
    obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp hp
    rw [hX]
    exact Finset.mem_image.mpr ⟨(i,true),Finset.mem_univ _,rfl⟩
  have hsub : (S : Set ℝ²) ⊆ X := hSX
  refine ⟨S, ?_, ?_, ?_, fun Y hY => hbad Y (hY.trans hSX)⟩
  · have hi : Function.Injective z := by
      intro a b he
      exact congrArg Prod.fst (parameter_inj hx (point_injective he))
    rw [Finset.card_image_of_injective _ hi]
    decide
  · refine ⟨?_, fun T hT => hgp.2 T (hT.trans hsub)⟩
    intro a ha b hb c hc
    exact hgp.1 (hsub ha) (hsub hb) (hsub hc)
  · intro p hp
    refine ⟨?_,hconic p (hSX hp)⟩
    obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp hp
    change 0 < Real.sqrt (x i)
    exact Real.sqrt_pos.2 (box_pos hx i)

/-- Every cardinality with the universal five-point property is at least thirteen. -/
theorem thirteen_le_of_universal {m : ℕ}
    (hm : ∀ X : Finset ℝ², X.card = m → InGeneralPosition (X : Set ℝ²) →
      ∃ Y ⊆ X, Y.card = 5 ∧ Erdos827.HasDistinctCircumradii Y) : 13 ≤ m := by
  by_contra! hsmall
  obtain ⟨X,hX,hgp,-,hbad⟩ := twelve_point_obstruction
  obtain ⟨S,hSX,hS⟩ := Finset.exists_subset_card_eq (show m ≤ X.card by omega)
  have hsub : (S : Set ℝ²) ⊆ X := hSX
  have hgpS : InGeneralPosition (S : Set ℝ²) := by
    refine ⟨?_, fun T hT => hgp.2 T (hT.trans hsub)⟩
    intro a ha b hb c hc
    exact hgp.1 (hsub ha) (hsub hb) (hsub hc)
  obtain ⟨Y,hYS,hY,hgood⟩ := hm S hS hgpS
  exact hbad Y (hYS.trans hSX) hY hgood

end E827
