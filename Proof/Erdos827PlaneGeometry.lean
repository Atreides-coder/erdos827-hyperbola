module

public import Proof.Erdos827Defs
public import Proof.Framework

@[expose] public section

/-! Euclidean circles and general position on the rectangular hyperbola. -/

open EuclideanGeometry
open scoped EuclideanGeometry

namespace E827

/-- Point of the rectangular hyperbola for a nonzero parameter. -/
noncomputable def point (t : ℝ) : ℝ² := WithLp.toLp 2 ![t, t⁻¹]

/-- The fourth intersection parameter for the circle through the first three is (abc)⁻¹. -/
private noncomputable def center (a b c : ℝ) : ℝ² :=
  WithLp.toLp 2 ![(a + b + c + (a * b * c)⁻¹) / 2, (a⁻¹ + b⁻¹ + c⁻¹ + a * b * c) / 2]

/-- Closed form for the squared radius of the displayed circle. -/
private noncomputable def radiusSq (a b c : ℝ) : ℝ :=
  ((1 + a ^ 2 * b ^ 2) * (1 + b ^ 2 * c ^ 2) * (1 + c ^ 2 * a ^ 2)) / (4 * (a * b * c) ^ 2)

private theorem dist_sq_coords (p q : ℝ²) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

/-- The three points have the stated squared distance from the explicit center. -/
private theorem dist_sq_center {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    {t : ℝ} (ht : t = a ∨ t = b ∨ t = c) :
    dist (point t) (center a b c) ^ 2 = radiusSq a b c := by
  rw [dist_sq_coords]
  rcases ht with rfl | rfl | rfl <;>
    simp [point, center, radiusSq, mul_inv_rev] <;>
    field_simp <;> ring

private theorem center_coord_relation {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) (hst : s ≠ t)
    {p q : ℝ²} (hp : dist (point s) p ^ 2 = dist (point t) p ^ 2)
    (hq : dist (point s) q ^ 2 = dist (point t) q ^ 2) :
    s * t * (q 0 - p 0) = q 1 - p 1 := by
  simp only [dist_sq_coords] at hp hq
  change (s - p 0) ^ 2 + (s⁻¹ - p 1) ^ 2 = (t - p 0) ^ 2 + (t⁻¹ - p 1) ^ 2 at hp
  change (s - q 0) ^ 2 + (s⁻¹ - q 1) ^ 2 = (t - q 0) ^ 2 + (t⁻¹ - q 1) ^ 2 at hq
  have h : (s - t) * (q 0 - p 0) + (s⁻¹ - t⁻¹) * (q 1 - p 1) = 0 := by
    linear_combination (hp - hq) / 2
  have hscaled : (s - t) * (s * t * (q 0 - p 0) - (q 1 - p 1)) = 0 := calc
    _ = s * t * ((s - t) * (q 0 - p 0) + (s⁻¹ - t⁻¹) * (q 1 - p 1)) := by field_simp; ring
    _ = 0 := by rw [h, mul_zero]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hscaled).resolve_left (sub_ne_zero.mpr hst))

/-- For three distinct parameters, the displayed center is the unique equidistant point. -/
private theorem center_unique {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {q : ℝ²}
    (habq : dist (point a) q = dist (point b) q)
    (hacq : dist (point a) q = dist (point c) q) : q = center a b c := by
  let p := center a b c
  have ha' : dist (point a) p ^ 2 = radiusSq a b c := dist_sq_center ha hb hc (Or.inl rfl)
  have hb' : dist (point b) p ^ 2 = radiusSq a b c := dist_sq_center ha hb hc (Or.inr (Or.inl rfl))
  have hc' : dist (point c) p ^ 2 = radiusSq a b c := dist_sq_center ha hb hc (Or.inr (Or.inr rfl))
  have e₁ := center_coord_relation ha hb hab (ha'.trans hb'.symm) (congrArg (· ^ 2) habq)
  have e₂ := center_coord_relation ha hc hac (ha'.trans hc'.symm) (congrArg (· ^ 2) hacq)
  have h : (a * (b - c)) * (q 0 - p 0) = 0 := by linear_combination e₁ - e₂
  have hx := (mul_eq_zero.mp h).resolve_left (mul_ne_zero ha (sub_ne_zero.mpr hbc))
  have hy : q 1 - p 1 = 0 := by rw [← e₁, hx, mul_zero]
  apply PiLp.ext
  intro i
  fin_cases i
  · exact sub_eq_zero.mp hx
  · exact sub_eq_zero.mp hy

theorem point_injective : Function.Injective point := by
  intro a b h
  exact congrArg (fun p : ℝ² => p 0) h

/-- A line intersects the rectangular hyperbola in at most two points. -/
theorem not_collinear {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ¬Collinear ℝ ({point a, point b, point c} : Set ℝ²) := by
  intro h
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem
    (show point a ∈ ({point a, point b, point c} : Set ℝ²) by simp)).mp h
  obtain ⟨s, hs⟩ := hv (point b) (by simp)
  obtain ⟨t, ht⟩ := hv (point c) (by simp)
  have hx : b = s * v 0 + a := congrArg (fun p : ℝ² => p 0) hs
  have hy : b⁻¹ = s * v 1 + a⁻¹ := congrArg (fun p : ℝ² => p 1) hs
  have kx : c = t * v 0 + a := congrArg (fun p : ℝ² => p 0) ht
  have ky : c⁻¹ = t * v 1 + a⁻¹ := congrArg (fun p : ℝ² => p 1) ht
  have det : (b - a) * (c⁻¹ - a⁻¹) - (c - a) * (b⁻¹ - a⁻¹) = 0 := by
    rw [show b - a = s * v 0 by linarith, show c - a = t * v 0 by linarith,
      show b⁻¹ - a⁻¹ = s * v 1 by linarith, show c⁻¹ - a⁻¹ = t * v 1 by linarith]
    ring
  have factor : (a-b)*(a-c)*(b-c) = -(a*b*c) *
      ((b-a)*(c⁻¹-a⁻¹) - (c-a)*(b⁻¹-a⁻¹)) := by
    field_simp
    ring
  rw [det, mul_zero] at factor
  exact (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hab) (sub_ne_zero.mpr hac))
    (sub_ne_zero.mpr hbc)) factor

/-- Four distinct hyperbola points on a circle have parameter product one. -/
theorem not_cospherical {a b c d : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hprod : a * b * c * d ≠ 1) :
    ¬Cospherical ({point a, point b, point c, point d} : Set ℝ²) := by
  rintro ⟨q, r, hr⟩
  have h₁ := hr (point a) (by simp)
  have h₂ := hr (point b) (by simp)
  have h₃ := hr (point c) (by simp)
  have h₄ := hr (point d) (by simp)
  have hcent : center a b c = center a b d :=
    (center_unique ha hb hc hab hac hbc (h₁.trans h₂.symm) (h₁.trans h₃.symm)).symm.trans
      (center_unique ha hb hd hab had hbd (h₁.trans h₂.symm) (h₁.trans h₄.symm))
  have hcoord := congrArg (fun p : ℝ² => p 0) hcent
  change (a+b+c+(a*b*c)⁻¹)/2 = (a+b+d+(a*b*d)⁻¹)/2 at hcoord
  have factor : (c-d)*(a*b*c*d-1) = a*b*c*d *
      ((a+b+c+(a*b*c)⁻¹) - (a+b+d+(a*b*d)⁻¹)) := by
    field_simp
    ring
  rw [show (a+b+c+(a*b*c)⁻¹) - (a+b+d+(a*b*d)⁻¹) = 0 by linarith, mul_zero] at factor
  exact (mul_ne_zero (sub_ne_zero.mpr hcd) (sub_ne_zero.mpr hprod)) factor

/-- The explicit circumcircle, in the exact predicate used in Erdős 827. -/
theorem onCircleOfRadius_point {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    Erdos827.OnCircleOfRadius {point a, point b, point c}
      (Real.sqrt (score (a^2) (b^2) (c^2)) / 2) := by
  have hscore : 0 ≤ score (a^2) (b^2) (c^2) := by unfold score; positivity
  have hscore' : radiusSq a b c = score (a^2) (b^2) (c^2) / 4 := by
    unfold radiusSq score
    field_simp
  refine ⟨center a b c, ?_⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  have eq : dist p (center a b c) ^ 2 = radiusSq a b c := by
    rcases hp with rfl | rfl | rfl
    · exact dist_sq_center ha hb hc (Or.inl rfl)
    · exact dist_sq_center ha hb hc (Or.inr (Or.inl rfl))
    · exact dist_sq_center ha hb hc (Or.inr (Or.inr rfl))
  apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
  rw [eq, hscore', div_pow, Real.sq_sqrt hscore]
  norm_num

/-- General position for an indexed family of hyperbola points. The condition
on quadruples concerns four different indices; injectivity is unnecessary. -/
theorem inGeneralPosition_range {ι : Type*} (u : ι → ℝ) (hu : ∀ i, u i ≠ 0)
    (hfour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      u i * u j * u k * u l ≠ 1) :
    InGeneralPosition (Set.range (fun i => point (u i))) := by
  constructor
  · rintro x ⟨i, rfl⟩ y ⟨j, rfl⟩ z ⟨k, rfl⟩ hxy hyz hxz
    exact not_collinear (hu i) (hu j) (hu k) (fun e => hxy (congrArg _ e))
      (fun e => hxz (congrArg _ e)) (fun e => hyz (congrArg _ e))
  · intro T hT hcard
    obtain ⟨x, y, z, w, hxy, hxz, hxw, hyz, hyw, hzw, rfl⟩ := Set.ncard_eq_four.mp hcard
    obtain ⟨i, rfl⟩ := hT (show x ∈ ({x,y,z,w} : Set ℝ²) by simp)
    obtain ⟨j, rfl⟩ := hT (show y ∈ ({point (u i),y,z,w} : Set ℝ²) by simp)
    obtain ⟨k, rfl⟩ := hT (show z ∈ ({point (u i),point (u j),z,w} : Set ℝ²) by simp)
    obtain ⟨l, rfl⟩ := hT (show w ∈ ({point (u i),point (u j),point (u k),w} : Set ℝ²) by simp)
    apply not_cospherical (hu i) (hu j) (hu k) (hu l)
        (fun e => hxy (congrArg _ e)) (fun e => hxz (congrArg _ e)) (fun e => hxw (congrArg _ e))
        (fun e => hyz (congrArg _ e)) (fun e => hyw (congrArg _ e)) (fun e => hzw (congrArg _ e))
    apply hfour i j k l <;> rintro rfl <;> contradiction

end E827
