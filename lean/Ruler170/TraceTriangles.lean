module

public import Ruler170.TraceWeights

/-!
# A one-dimensional formula for profiles on lines of slope ±1

The same rule applies to the two orientations by reflecting one
cell. No value on the boundary of a cell influences the integral.
-/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology
noncomputable section
namespace Ruler170.Wirtinger

open Ruler170.Forms Ruler170.Borel Ruler170.Spectral Ruler170.Shares

namespace Trace
open Ruler170.Stationary (b₀)

variable {f w g : ℝ → ℝ} {u v s : ℝ}

def tap (g f : ℝ → ℝ) (z : ℝ) :=
  (∫ s in zone z, f s * g (portion z s)) / dx

theorem single (f : ℝ → ℝ) (e : Weight w g) (p : s ∈ zone (u-v)) :
    (∫ x in bin u, slice v f w x s) = w (u+v) * (f s * g (portion (u-v) s)) := by
  unfold slice
  rw [setIntegral_indicator (band_meas v s),section_eq,integral_const_mul,
    ← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le
      (show (u+v+s-portion (u-v) s)/2 ≤ (u+v+s+portion (u-v) s)/2 by linarith only [width p]),
    e (u+v) s _ (width p)]
  ring

theorem difference (a : Good f) (b : Continuous w) (e : Weight w g) (u v : ℝ) :
    rectangle u v (fun x y ↦ f (x-y) * w (x+y)) / dx = w (u+v) * tap g f (u-v) := by
  have E := setIntegral_congr_fun (μ := volume) (show MeasurableSet (bin u) from measurableSet_Ioo)
    (f := fun x ↦ ∫ y in bin v, f (x-y) * w (x+y))
    (g := fun x ↦ ∫ s in zone (u-v), slice v f w x s)
    (fun _ hx ↦ translate f w hx v)
  rw [rectangle,E,integral_integral_swap (slice_int a b u v),tap,← mul_div_assoc,
    ← integral_const_mul]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioo fun _ h ↦ single f e h

theorem mirror (F : ℝ → ℝ → ℝ) (u v : ℝ) :
    rectangle u v F = rectangle u (-v) (fun x y ↦ F x (-y)) := by
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x _
  dsimp only
  rw [← integral_indicator (show MeasurableSet (bin v) from measurableSet_Ioo),
    ← integral_neg_eq_self _ volume,
    ← integral_indicator (show MeasurableSet (bin (-v)) from measurableSet_Ioo)]
  apply integral_congr_ae
  filter_upwards with y
  have E : -y ∈ bin v ↔ y ∈ bin (-v) := by simp only [bin,mem_Ioo]; grind
  by_cases h : y ∈ bin (-v)
  · rw [indicator_of_mem (E.mpr h),indicator_of_mem h]
  rw [indicator_of_notMem (mt E.mp h),indicator_of_notMem h]

theorem sum (a : Good f) (b : Continuous w) (e : Weight w g) (u v : ℝ) :
    rectangle u v (fun x y ↦ f (x+y) * w (x-y)) / dx = w (u-v) * tap g f (u+v) := by
  rw [mirror]
  simpa only [sub_neg_eq_add,← sub_eq_add_neg] using difference a b e u (-v)

end Trace
end Ruler170.Wirtinger
#print axioms Ruler170.Wirtinger.Trace.sum
