module

public import Ruler170.TraceSplit

/-!
# The pair diagonal at a nonnegative lag

The negative half of the profile cannot be reached even at zero.
The integral is cut at the first positive jump.
-/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology
noncomputable section
namespace Ruler170.Wirtinger

open Ruler170.Forms Ruler170.Borel Ruler170.Spectral Ruler170.Shares

namespace Trace
open Ruler170.Stationary (b₀)

def positive (s : ℝ) := (Ici b₀).indicator (fun z ↦ exp (-2*z)/2) s

theorem limits {i j : Cell} (p : j ≤ i) {s : ℝ} (h : s ∈ zone (Band.lag i j)) :
    -b₀ < s ∧ s ≤ 1 := by
  have E : (j.val:ℝ) ≤ i.val := by exact_mod_cast (show j.val ≤ i.val from p)
  have I : (i.val:ℝ) ≤ 1415 := by exact_mod_cast (show i.val ≤ 1415 by omega)
  have J : 0 ≤ (j.val:ℝ) := by positivity
  have L : 0 ≤ Band.lag i j := mul_nonneg (sub_nonneg.mpr E) dx_pos.le
  have R : Band.lag i j ≤ 1415*dx :=
    mul_le_mul_of_nonneg_right (by linarith only [I,J]) dx_pos.le
  have K : dx < b₀ := by norm_num [dx,b₀]
  exact ⟨by linarith only [K,L,h.1],by linarith only [R,h.2,Pair.narrow]⟩

theorem both_eq {s : ℝ} (q : -b₀ < s ∧ s ≤ 1) : both s = positive s := by
  have E : -s ∉ Icc b₀ 1 := fun z ↦ by linarith only [q.1,z.1]
  change ((Icc b₀ 1).indicator (fun z ↦ exp (-2*z)) s +
    (Icc b₀ 1).indicator (fun z ↦ exp (-2*z)) (-s))/2 = _
  rw [indicator_of_notMem E,add_zero,positive]
  by_cases h : s ∈ Ici b₀
  · rw [indicator_of_mem (show s ∈ Icc b₀ 1 from ⟨h,q.2⟩),indicator_of_mem h]
  rw [indicator_of_notMem (show s ∉ Icc b₀ 1 from fun e ↦ h e.1),
    indicator_of_notMem h,zero_div]

theorem positive_good : Good positive := by
  refine ⟨(show Measurable (fun z ↦ exp (-2*z)/2) by fun_prop).indicator measurableSet_Ici,
    1,fun t ↦ ?_⟩
  rw [positive]
  by_cases h : t ∈ Ici b₀
  · rw [indicator_of_mem h,abs_of_pos (by positivity)]
    have E := Pair.size (Pair.pos.le.trans (show b₀ ≤ t from h))
    unfold Pair.val at E
    linarith
  rw [indicator_of_notMem h,abs_zero]
  norm_num

theorem pair_formula {i j : Cell} (p : j ≤ i) :
    E i j = (leftTap linear positive (Band.lag i j) + rightTap linear positive (Band.lag i j))/dx := by
  rw [← split (g := linear) _ positive_good continuous_id',E,tap,tap]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  exact fun _ h ↦ congrArg (· * _) (both_eq (limits p h))

end Trace
end Ruler170.Wirtinger
#print axioms Ruler170.Wirtinger.Trace.pair_formula
