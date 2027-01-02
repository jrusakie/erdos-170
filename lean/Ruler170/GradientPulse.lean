module

public import Ruler170.GradientNorm

/-!
# A one-sided exponential pulse and its primitive

Keep a strict cutoff in the integrand and handle possible changes
of endpoint convention by a finite exceptional set in a row.
-/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology
noncomputable section
namespace Ruler170.Wirtinger

open Ruler170.Forms Ruler170.Borel Ruler170.Spectral Ruler170.Shares

namespace Pair
open Ruler170.Stationary (b₀)

def val (z : ℝ) := exp (-2*z)
def ray := (Ioi b₀).indicator val

theorem pos : 0 < b₀ := by norm_num [b₀]
theorem small : b₀ < 1 := by norm_num [b₀]
theorem size {z : ℝ} (h : 0 ≤ z) : val z ≤ 1 :=
  Real.exp_le_one_iff.mpr (by linarith)

theorem ray_bounds (t : ℝ) : 0 ≤ ray t ∧ ray t ≤ 1 := by
  by_cases e : t ∈ Ioi b₀
  · rw [ray,indicator_of_mem e]
    exact ⟨(exp_pos _).le,size (pos.le.trans (le_of_lt e))⟩
  rw [ray,indicator_of_notMem e]
  norm_num

theorem regular : Good ray :=
  ⟨(show Measurable val by unfold val; fun_prop).indicator measurableSet_Ioi,1,
    fun x ↦ by rw [abs_of_nonneg (ray_bounds x).1]; exact (ray_bounds x).2⟩

theorem integral {a b : ℝ} (_h : a ≤ b) :
    (∫ t in a..b, val t) = (val a - val b)/2 := by
  have E : ∀ t, HasDerivAt (fun z ↦ -val z/2) (val t) t := by
    intro t
    unfold val
    convert (((hasDerivAt_id' t).const_mul (-2)).exp.neg.div_const 2) using 1
    ring
  have C : Continuous val := by unfold val; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun z ↦ -val z/2) (fun t _ ↦ E t) (C.intervalIntegrable a b)]
  ring

theorem left {t : ℝ} (h : t ≤ b₀) : ray t = 0 := indicator_of_notMem (not_lt.mpr h) _

theorem right {t : ℝ} (h : b₀ < t) : ray t = val t :=
  indicator_of_mem (show t ∈ Ioi b₀ from h) _

theorem cross {a b : ℝ} (h : a ≤ b) :
    (ray b - ray a)/2 = -(∫ z in a..b, ray z) +
      (if a ≤ b₀ ∧ b₀ < b then val b₀/2 else 0) := by
  rw [intervalIntegral.integral_of_le h]
  unfold ray
  rw [setIntegral_indicator measurableSet_Ioi,Ioc_inter_Ioi]
  change (ray b - ray a)/2 = -(∫ z in Ioc (max a b₀) b, val z) + _
  rcases le_or_gt b b₀ with e|e
  · have V : Ioc (max a b₀) b = ∅ := Ioc_eq_empty_of_le (e.trans (le_max_right ..))
    rw [V,setIntegral_empty,left e,left (h.trans e),ite_eq_right (by grind)]
    ring
  rw [← intervalIntegral.integral_of_le (max_le h e.le),integral (max_le h e.le),right e]
  rcases le_or_gt a b₀ with p|p
  · rw [max_eq_right p,left p,ite_eq_left ⟨p,e⟩]
    ring
  rw [max_eq_left p.le,right p,ite_eq_right (by grind)]
  ring

end Pair
end Ruler170.Wirtinger
#print axioms Ruler170.Wirtinger.Pair.cross
