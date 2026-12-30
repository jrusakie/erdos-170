module

public import Ruler170.Flip

/-!
# Averaging over the cluster difference law
-/

@[expose] public section
open MeasureTheory Measure Filter Set
noncomputable section

namespace Ruler170.Borel
open Ruler170.Dual

theorem lift_eq {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : μ = ν) :
    lift μ = lift ν := by subst ν; rfl

def smooth (μ : Measure ℝ) [IsFiniteMeasure μ] := corr (lift (kernel μ))

variable (μ : Measure ℝ) [IsFiniteMeasure μ]

theorem mixed_kernel (ν : Measure ℝ) [IsFiniteMeasure ν] :
    mixed (kernel μ) ν = kernel μ ∗ ν := by
  have e : (fun z : ℝ × ℝ ↦ z.2-z.1) =
      (fun z : ℝ × ℝ ↦ z.1+z.2) ∘ Prod.map Neg.neg (id : ℝ → ℝ) := by
    funext z
    simp [sub_eq_add_neg,add_comm]
  rw [mixed,e,← map_map (by fun_prop) (by fun_prop),
    ← map_prod_map _ _ measurable_neg measurable_id,Measure.map_id,kernel_even]
  rfl

theorem smooth_lift (ν : Measure ℝ) [IsFiniteMeasure ν] :
    smooth μ (lift ν) = lift (kernel μ ∗ ν) := by
  rw [smooth,positive]
  exact lift_eq (mixed_kernel μ ν)

theorem smooth_origin : smooth μ origin = lift (kernel μ) := by
  rw [smooth,origin_right,reverse_lift]
  exact lift_eq (kernel_even μ)

theorem even_kernel : flip (lift (kernel μ)) = lift (kernel μ) := by
  rw [reverse_lift]
  exact lift_eq (kernel_even μ)

theorem smooth_even (ν : Measure ℝ) [IsFiniteMeasure ν] :
    flip (smooth μ (lift ν)) = smooth μ (flip (lift ν)) := by
  have m : (kernel μ ∗ ν).map Neg.neg = kernel μ ∗ ν.map Neg.neg := by
    let N : ℝ →+ ℝ := ⟨⟨Neg.neg,neg_zero⟩,fun x y ↦ neg_add x y⟩
    have H := map_conv_addMonoidHom (μ := kernel μ) (ν := ν) N measurable_neg
    change (kernel μ ∗ ν).map Neg.neg = (kernel μ).map Neg.neg ∗ ν.map Neg.neg at H
    rwa [kernel_even] at H
  rw [smooth_lift,reverse_lift,reverse_lift,smooth_lift]
  exact lift_eq m

theorem commute (x : X) : flip (smooth μ x) = smooth μ (flip x) := by
  obtain ⟨ρ,τ,i,j,rfl⟩ := difference x
  have E := _root_.map_sub (flip.comp (smooth μ)) (lift ρ) (lift τ)
  have F := _root_.map_sub ((smooth μ).comp flip) (lift ρ) (lift τ)
  simp only [LinearMap.comp_apply] at E F
  rw [E,F,smooth_even,smooth_even]

theorem move (ν : Measure ℝ) [IsFiniteMeasure ν] (f : Test) :
    read f (smooth μ (lift ν)) = ∫ t, average μ f.val t ∂ν := by
  change (∫ s, ∫ t, f.val (t-s) ∂ν ∂kernel μ) = _
  have I : Integrable (Function.uncurry (fun s t ↦ f.val (t-s))) ((kernel μ).prod ν) :=
    integrable _ _ f
  rw [integral_integral_swap I]
  rfl

theorem smooth_zero (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hs : ∀ᵐ t ∂ν, 0 ≤ t) (f : Test) (hf : ∀ t, t ≤ 1/20 → f.val t = 0) :
    read f (smooth μ (flip (lift ν))) = 0 := by
  rw [← commute,reverse_read,move]
  apply integral_eq_zero_of_ae
  filter_upwards [hs] with t ht
  change (∫ z, f.val (-(t-z)) ∂kernel μ) = 0
  apply integral_eq_zero_of_ae
  filter_upwards [kernel_support μ] with z hz
  exact hf _ (by linarith only [ht,hz.2])

theorem disjoint (ν ρ : Measure ℝ) [IsFiniteMeasure ν] [IsFiniteMeasure ρ]
    {b : ℝ} (hl : ∀ᵐ t ∂ν, b ≤ t) (hr : ∀ᵐ t ∂ρ, t ≤ b)
    (f : Test) (hf : ∀ t, t ≤ 1/20 → f.val t = 0) :
    read f (corr (lift ν) (lift ρ)) = 0 := by
  change (∫ x, ∫ y, f.val (y-x) ∂ρ ∂ν) = 0
  apply integral_eq_zero_of_ae
  filter_upwards [hl] with x hx
  apply integral_eq_zero_of_ae
  filter_upwards [hr] with y hy
  exact hf _ (by linarith only [hx,hy])

end Ruler170.Borel
#print axioms Ruler170.Borel.move
#print axioms Ruler170.Borel.commute
