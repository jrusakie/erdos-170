module

public import Ruler170.ShiftSpline

/-! El promedio simétrico conserva una cota afín de la segunda derivada. -/

@[expose] public section
open MeasureTheory Set Filter
namespace Ruler170.Jets.Ranges
open Ruler170.Enclose Ruler170.Exact.Short
noncomputable section

namespace Spline
open Ruler170.Affine.Spill

theorem compare_slope (d : Data) {σ m c x v : ℝ} (p : 0 ≤ v)
    (bound : ∀ t ∈ Ioo (x-v) (x+v), t ∉ points d.steps → σ*bend d t ≤ c + m*t) :
    σ * (slope d (x+v)-slope d (x-v)) ≤ 2*(c+m*x)*v := by
  let F := fun t ↦ c*t + m/2*t^2 - σ*slope d t
  have E : F (x-v) ≤ F (x+v) := by
    refine Gap.increasing_avoiding (by unfold F; have := slope_cont d; fun_prop)
      (points d.steps) (by linarith only [p]) ?_
    intro t ht hn
    have H := hasDerivAt_id' t
    refine ⟨_,((H.const_mul c).add ((H.pow 2).const_mul (m/2))).sub
      ((slope_D d hn).const_mul σ),?_⟩
    norm_num
    linarith only [bound t ht hn]
  unfold F at E
  linarith only [E]

theorem signed_second (d : Data) {σ m c x z : ℝ}
    (bound : ∀ t ∈ Ioo (x-|z|) (x+|z|), t ∉ points d.steps → σ*bend d t ≤ c + m*t) :
    σ * Shift.second (value d) x z ≤ (c+m*x)*z^2 := by
  let f := fun t ↦ (-σ)*value d t
  let pts := ((points d.steps).map (fun t ↦ t-x)) ++ ((points d.steps).map (fun t ↦ x-t))
  have C : Continuous f := continuous_const.mul (value_cont d)
  have E : 2*f x - (c+m*x)*z^2 - 0*|z| ≤ f (x+z)+f (x-z) := by
    apply Gap.symm_sum C pts
    intro v hv hn
    have r : x+v ∉ points d.steps := fun h ↦ hn
      (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨_,h,by ring⟩)))
    have l : x-v ∉ points d.steps := fun h ↦ hn
      (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨_,h,by ring⟩)))
    have H := compare_slope d (x := x) (m := m) (c := c) (σ := σ) hv.1.le
      (fun t ht ↦ bound t ⟨by linarith only [hv.2,ht.1],by linarith only [hv.2,ht.2]⟩)
    exact ⟨_,_,(value_D d r).const_mul (-σ),(value_D d l).const_mul (-σ),by linarith only [H]⟩
  unfold Shift.second
  unfold f at E
  linarith only [E]

theorem affine_bound (d : Data) {x z l r lo lm hi hm M : ℝ}
    (e : x ∈ Icc l r) (hz : |z| ≤ 0.05)
    (b : ∀ t ∈ Ioo (l-0.05) (r+0.05), t ∉ points d.steps →
      -bend d t ≤ lo + lm*t ∧ bend d t ≤ hi + hm*t)
    (q : lo + lm*x ≤ M) (p : hi + hm*x ≤ M) :
    |Shift.second (value d) x z| ≤ M*z^2 := by
  have w : ∀ t ∈ Ioo (x-|z|) (x+|z|), t ∈ Ioo (l-0.05) (r+0.05) := by
    intro t ht
    exact ⟨by linarith only [hz,e.1,ht.1],by linarith only [hz,e.2,ht.2]⟩
  have a := signed_second d (σ := -1) (c := lo) (m := lm) (z := z) (x := x)
    (fun t ht hn ↦ by rw [neg_one_mul]; exact (b t (w t ht) hn).1)
  have u := signed_second d (σ := 1) (c := hi) (m := hm) (z := z) (x := x)
    (fun t ht hn ↦ by rw [one_mul]; exact (b t (w t ht) hn).2)
  rw [abs_le]
  exact ⟨by linarith only [a,mul_le_mul_of_nonneg_right q (sq_nonneg z)],
    by linarith only [u,mul_le_mul_of_nonneg_right p (sq_nonneg z)]⟩

end Spline

end
end Ruler170.Jets.Ranges
open Ruler170.Jets.Ranges
#check @Spline.compare_slope
#check @Spline.signed_second
#check @Spline.affine_bound
#print axioms Spline.compare_slope
#print axioms Spline.signed_second
#print axioms Spline.affine_bound
