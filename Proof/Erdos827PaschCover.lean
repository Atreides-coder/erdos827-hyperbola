module

public import Proof.Erdos827Defs

@[expose] public section

namespace E827

abbrev Triple := Fin 6 × Fin 6 × Fin 6

def line : Fin 4 → Triple := ![(0,2,4),(0,3,5),(1,2,3),(1,4,5)]

def vertices (t : Triple) : Finset (Fin 6) := {t.1,t.2.1,t.2.2}

private theorem cover : ∀ M : Finset (Fin 6), M.card = 5 → ∃ a b : Fin 4,
    vertices (line a) ⊆ M ∧ vertices (line b) ⊆ M ∧ vertices (line a) ≠ vertices (line b) := by
  decide

private theorem line_card : ∀ a : Fin 4, (vertices (line a)).card = 3 := by decide

noncomputable def value (x : Fin 6 → ℝ) (t : Triple) := score (x t.1) (x t.2.1) (x t.2.2)

theorem five_positions {x : Fin 6 → ℝ} (hl : ∀ a : Fin 4, value x (line a) = 495 / 16)
    (m : Fin 5 → Fin 6) : ∃ i j k p q r : Fin 5,
    ({i,j,k} : Finset _).card = 3 ∧ ({p,q,r} : Finset _).card = 3 ∧
    ({i,j,k} : Finset _) ≠ {p,q,r} ∧
    score (x (m i)) (x (m j)) (x (m k)) = score (x (m p)) (x (m q)) (x (m r)) := by
  classical
  by_cases hm : Function.Injective m
  · let M := Finset.univ.image m
    have hM : M.card = 5 := by simp [M, Finset.card_image_of_injective _ hm]
    obtain ⟨a,b,ha,hb,hab⟩ := cover M hM
    let w := Function.invFun m
    have hw {i} (hi : i ∈ M) : m (w i) = i := by
      obtain ⟨j,-,rfl⟩ := Finset.mem_image.mp hi
      exact congrArg m (Function.leftInverse_invFun hm j)
    let tri (t : Triple) : Finset (Fin 5) := {w t.1, w t.2.1, w t.2.2}
    have mems (t : Triple) (ht : vertices t ⊆ M) :
        m (w t.1) = t.1 ∧ m (w t.2.1) = t.2.1 ∧ m (w t.2.2) = t.2.2 :=
      ⟨hw (ht (by simp [vertices])),hw (ht (by simp [vertices])),hw (ht (by simp [vertices]))⟩
    have image_tri (t : Triple) (ht : vertices t ⊆ M) : (tri t).image m = vertices t := by
      obtain ⟨h1,h2,h3⟩ := mems t ht
      simp [tri,vertices,h1,h2,h3]
    have card_tri (a : Fin 4) (ha : vertices (line a) ⊆ M) : (tri (line a)).card = 3 := by
      rw [← Finset.card_image_of_injective _ hm, image_tri _ ha, line_card]
    refine ⟨_,_,_,_,_,_,card_tri a ha,card_tri b hb,?_,?_⟩
    · intro he
      apply hab
      rw [← image_tri _ ha, ← image_tri _ hb]
      exact congrArg (Finset.image m) he
    · obtain ⟨h1,h2,h3⟩ := mems _ ha
      obtain ⟨h4,h5,h6⟩ := mems _ hb
      rw [h1,h2,h3,h4,h5,h6]
      exact (hl a).trans (hl b).symm
  · simp only [Function.Injective] at hm
    push Not at hm
    obtain ⟨i,j,hmij,hij⟩ := hm
    have free : ∀ i j : Fin 5, i ≠ j → ∃ k l : Fin 5,
        k ≠ l ∧ k ≠ i ∧ k ≠ j ∧ l ≠ i ∧ l ≠ j := by decide
    obtain ⟨k,l,hkl,hki,hkj,hli,hlj⟩ := free i j hij
    refine ⟨i,k,l,j,k,l,?_,?_,?_,?_⟩
    · simp [hki.symm,hli.symm,hkl]
    · simp [hkj.symm,hlj.symm,hkl]
    · intro hset
      have hmem : i ∈ ({j,k,l} : Finset _) := by rw [← hset]; simp
      simp [hij,hki.symm,hli.symm] at hmem
    · rw [hmij]

end E827
