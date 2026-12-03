module

public import Proof.Erdos827PlaneGeometry

@[expose] public section

/-! From thirteen points on the rectangular hyperbola to seven admissible
same-branch parameters for the upper-bound problem. -/

open EuclideanGeometry
open scoped EuclideanGeometry

namespace E827

private theorem equal_distance_of_product {x y u v : ℝ}
    (hprod : x * y * u * v = 1) (q : ℝ²)
    (h₁ : q 0 = (x+y+u+v)/2) (h₂ : q 1 = (x⁻¹+y⁻¹+u⁻¹+v⁻¹)/2) :
    dist (point x) q = dist (point y) q := by
  have hx : x ≠ 0 := by rintro rfl; simp at hprod
  have hy : y ≠ 0 := by rintro rfl; simp at hprod
  have hu : u ≠ 0 := by rintro rfl; simp at hprod
  have hv : v = 1/(x*y*u) :=
    (eq_div_iff (mul_ne_zero (mul_ne_zero hx hy) hu)).2 (by rw [mul_comm]; exact hprod)
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  simp only [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]
  change (x - q 0)^2 + (x⁻¹ - q 1)^2 = (y - q 0)^2 + (y⁻¹ - q 1)^2
  rw [h₁, h₂, hv]
  field_simp
  ring

/-- A fourth point whose parameter completes product one is on the same
circle. The midpoint sums give its center even when parameters repeat. -/
theorem cospherical_of_product_one {a b c d : ℝ} (h : a*b*c*d = 1) :
    Cospherical ({point a, point b, point c, point d} : Set ℝ²) := by
  let q : ℝ² := WithLp.toLp 2 ![(a+b+c+d)/2, (a⁻¹+b⁻¹+c⁻¹+d⁻¹)/2]
  have hb : dist (point b) q = dist (point a) q := by
    apply equal_distance_of_product (x := b) (y := a) (u := c) (v := d)
    · simpa only [mul_comm a b] using h
    · change (a+b+c+d)/2 = _; ring
    · change (a⁻¹+b⁻¹+c⁻¹+d⁻¹)/2 = _; ring
  have hc : dist (point c) q = dist (point a) q := by
    apply equal_distance_of_product (x := c) (y := a) (u := b) (v := d)
    · calc c*a*b*d = a*b*c*d := by ring
           _ = 1 := h
    · change (a+b+c+d)/2 = _; ring
    · change (a⁻¹+b⁻¹+c⁻¹+d⁻¹)/2 = _; ring
  have hd : dist (point d) q = dist (point a) q := by
    apply equal_distance_of_product (x := d) (y := a) (u := b) (v := c)
    · calc d*a*b*c = a*b*c*d := by ring
           _ = 1 := h
    · change (a+b+c+d)/2 = _; ring
    · change (a⁻¹+b⁻¹+c⁻¹+d⁻¹)/2 = _; ring
  refine ⟨q, dist (point a) q, ?_⟩
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · rfl
  · exact hb
  · exact hc
  · exact hd

/-- General position excludes unit product of squared parameters whenever
the signed product is positive. In particular this applies on either branch. -/
theorem four_square_product_ne_one {S : Set ℝ²} (hg : InGeneralPosition S)
    {a b c d : ℝ} (ha : point a ∈ S) (hb : point b ∈ S)
    (hc : point c ∈ S) (hd : point d ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hpos : 0 < a*b*c*d) : a^2*b^2*c^2*d^2 ≠ 1 := by
  intro h
  have hs : (a*b*c*d)^2 = (1 : ℝ)^2 := by nlinarith only [h]
  have hcircle := cospherical_of_product_one ((sq_eq_sq₀ hpos.le zero_le_one).mp hs)
  apply hg.2 {point a, point b, point c, point d} _ _ hcircle
  · intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
    · exact hd
  · apply Set.ncard_eq_four.mpr
    exact ⟨point a, point b, point c, point d, fun e => hab (point_injective e),
      fun e => hac (point_injective e), fun e => had (point_injective e),
      fun e => hbc (point_injective e), fun e => hbd (point_injective e),
      fun e => hcd (point_injective e), rfl⟩

/-- Select seven distinct parameters from one branch of any thirteen. -/
theorem exists_seven_same_sign {s : Finset ℝ} (hn : 13 ≤ s.card) (hnz : ∀ x ∈ s, x ≠ 0) :
    ∃ t ⊆ s, t.card = 7 ∧ ((∀ x ∈ t, 0 < x) ∨ (∀ x ∈ t, x < 0)) := by
  classical
  have hc := Finset.card_filter_add_card_filter_not (s := s) (fun x : ℝ => 0 < x)
  by_cases hp : 7 ≤ (s.filter (fun x : ℝ => 0 < x)).card
  · obtain ⟨t, ht, he⟩ := Finset.exists_subset_card_eq hp
    exact ⟨t, ht.trans (Finset.filter_subset _ _), he, Or.inl
      (fun x hx => (Finset.mem_filter.mp (ht hx)).2)⟩
  · have hn' : 7 ≤ (s.filter (fun x : ℝ => ¬0 < x)).card := by omega
    obtain ⟨t, ht, he⟩ := Finset.exists_subset_card_eq hn'
    refine ⟨t, ht.trans (Finset.filter_subset _ _), he, Or.inr ?_⟩
    intro x hx
    obtain ⟨hxs, hle⟩ := Finset.mem_filter.mp (ht hx)
    exact lt_of_le_of_ne (le_of_not_gt hle) (hnz x hxs)

/-- The logarithmic order model needs distinct logarithms and every four-term
sum nonzero. Both hypotheses follow on the selected seven parameters. -/
theorem exists_seven_log_admissible {s : Finset ℝ} (hn : 13 ≤ s.card)
    (hnz : ∀ x ∈ s, x ≠ 0) {S : Set ℝ²} (hg : InGeneralPosition S)
    (hS : ∀ x ∈ s, point x ∈ S) :
    ∃ t ⊆ s, t.card = 7 ∧ Set.InjOn (fun x : ℝ => Real.log (x^2)) (↑t : Set ℝ) ∧
      ∀ a ∈ t, ∀ b ∈ t, ∀ c ∈ t, ∀ d ∈ t, a ≠ b → a ≠ c → a ≠ d →
        b ≠ c → b ≠ d → c ≠ d →
        Real.log (a^2) + Real.log (b^2) + Real.log (c^2) + Real.log (d^2) ≠ 0 := by
  obtain ⟨t, ht, hc, hsign⟩ := exists_seven_same_sign hn hnz
  have nz (a : ℝ) (ha : a ∈ t) : a ≠ 0 := hnz a (ht ha)
  have hp (a : ℝ) (ha : a ∈ t) : 0 < a^2 := sq_pos_of_ne_zero (nz a ha)
  refine ⟨t, ht, hc, ?_, ?_⟩
  · intro a ha b hb hlog
    have he := Real.log_injOn_pos (hp a ha) (hp b hb) hlog
    rcases hsign with h | h
    · exact (sq_eq_sq₀ (h a ha).le (h b hb).le).mp he
    · have hab := (sq_eq_sq_iff_abs_eq_abs a b).mp he
      simpa [abs_of_neg (h a ha), abs_of_neg (h b hb)] using hab
  · intro a ha b hb c hc d hd hab hac had hbc hbd hcd hlog
    have hpos : 0 < a*b*c*d := by
      rcases hsign with h | h
      · exact mul_pos (mul_pos (mul_pos (h a ha) (h b hb)) (h c hc)) (h d hd)
      · rw [mul_assoc (a*b)]
        exact mul_pos (mul_pos_of_neg_of_neg (h a ha) (h b hb))
          (mul_pos_of_neg_of_neg (h c hc) (h d hd))
    apply four_square_product_ne_one hg (hS a (ht ha)) (hS b (ht hb))
      (hS c (ht hc)) (hS d (ht hd)) hab hac had hbc hbd hcd hpos
    apply Real.eq_one_of_pos_of_log_eq_zero (by positivity [hp a ha, hp b hb, hp c hc, hp d hd])
    rw [Real.log_mul (by positivity [hp a ha, hp b hb, hp c hc]) (hp d hd).ne',
      Real.log_mul (by positivity [hp a ha, hp b hb]) (hp c hc).ne',
      Real.log_mul (hp a ha).ne' (hp b hb).ne']
    exact hlog

end E827
