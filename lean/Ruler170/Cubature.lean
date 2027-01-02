module

public import Ruler170.Elimination
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Exact positive quadrature for a finite set of integrable tests -/

@[expose] public section
open MeasureTheory Measure Filter Set
noncomputable section

namespace Ruler170.Quadrature

variable {ι : Type}

private def cone (A : Set (ι → ℝ)) (m v : ι → ℝ) :=
  ∃ (a : ℝ) (x : ι → ℝ), 0 < a ∧ x ∈ A ∧ ∀ j, v j = a*(x j-m j)

private theorem stable_cone {A : Set (ι → ℝ)} (h : Convex ℝ A) (m : ι → ℝ) :
    Stable (cone A m) := by
  rintro v u ⟨a,x,ha,hx,E⟩ ⟨b,y,hb,hy,F⟩ p q hp hq
  let c := p*a+q*b
  have K : 0 < c := add_pos_of_pos_of_nonneg (mul_pos hp ha) (mul_nonneg hq hb.le)
  have L : p*a/c+q*b/c = 1 := by rw [← add_div]; exact div_self K.ne'
  refine ⟨c,_,K,h hx hy (div_nonneg (mul_pos hp ha).le K.le)
    (div_nonneg (mul_nonneg hq hb.le) K.le) L,?_⟩
  intro j
  simp only [E,F,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  field_simp
  unfold c
  ring

variable [Fintype ι] {α : Type} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]

/-- The actual convex hull suffices, even at discontinuities of the tests. -/
theorem hull {S : Set α} (e : ∀ᵐ x ∂μ, x ∈ S) (p : μ univ ≠ 0) (f : α → ι → ℝ)
    (M : ∀ j, Measurable fun x ↦ f x j) (I : ∀ j, Integrable (fun x ↦ f x j) μ) :
    (fun j ↦ (∫ x, f x j ∂μ) / μ.real univ) ∈ convexHull ℝ (f '' S) := by
  let m := fun j ↦ (∫ x, f x j ∂μ) / μ.real univ
  let g := fun x j ↦ f x j - m j
  let A := convexHull ℝ (f '' S)
  have P := (measureReal_ne_zero_iff (measure_ne_top μ univ)).mpr p
  have h : ∀ᵐ x ∂μ, cone A m (g x) := by
    filter_upwards [e] with x hx
    exact ⟨1,f x,one_pos,subset_convexHull ℝ _ ⟨x,hx,rfl⟩,fun j ↦ (one_mul _).symm⟩
  have Z (j : ι) (_ : j ∈ (Finset.univ : Finset ι)) : (∫ x, g x j ∂μ) = 0 := by
    unfold g
    rw [integral_sub (I j) (integrable_const _),integral_const,smul_eq_mul]
    unfold m
    rw [mul_div_cancel₀ _ P,sub_self]
  obtain ⟨v,⟨a,x,r,X,U⟩,W⟩ := eliminate Finset.univ μ p g (cone A m)
    (stable_cone (convex_convexHull ..) m) h (fun j ↦ (M j).sub measurable_const)
    (fun j ↦ (I j).sub (integrable_const _)) Z
  have B : x = m := by
    ext j
    exact sub_eq_zero.mp ((mul_eq_zero.mp ((U j).symm.trans (W j (Finset.mem_univ _)))).resolve_left r.ne')
  rw [B] at X
  exact X

theorem finite {S : Set α} (e : ∀ᵐ x ∂μ, x ∈ S) (p : μ univ ≠ 0) (f : α → ι → ℝ)
    (M : ∀ j, Measurable fun x ↦ f x j) (I : ∀ j, Integrable (fun x ↦ f x j) μ) :
    ∃ (κ : Type) (_ : Fintype κ) (x : κ → α) (w : κ → ℝ),
      Fintype.card κ ≤ Fintype.card ι + 1 ∧
      (∀ k, x k ∈ S) ∧ (∀ k, 0 < w k) ∧ ∑ k, w k = μ.real univ ∧
      ∀ j, ∑ k, w k * f (x k) j = ∫ y, f y j ∂μ := by
  obtain ⟨κ,i,z,w,t,a,b,c,d⟩ := eq_pos_convex_span_of_mem_convexHull (hull e p f M I)
  have A (k : κ) := t (mem_range_self k)
  choose x X Y using A
  have P := (measureReal_ne_zero_iff (measure_ne_top μ univ)).mpr p
  have q : 0 < μ.real univ := lt_of_le_of_ne measureReal_nonneg (Ne.symm P)
  refine ⟨κ,i,x,fun k ↦ μ.real univ*w k,?_,X,fun k ↦ mul_pos q (b k),?_,?_⟩
  · have l := Submodule.finrank_le (vectorSpan ℝ (Set.range z))
    rw [Module.finrank_pi] at l
    exact a.card_le_finrank_succ.trans (Nat.add_le_add_right l _)
  · rw [← Finset.mul_sum,c,mul_one]
  intro j
  have H := congrFun d j
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at H
  simp_rw [Y,mul_assoc]
  rw [← Finset.mul_sum,H,mul_div_cancel₀ _ P]

end Ruler170.Quadrature
#print axioms Ruler170.Quadrature.finite
