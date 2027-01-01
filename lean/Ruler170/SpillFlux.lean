module

public import Ruler170.SpillWideFloor

/-! Primitivas escalares de los dos núcleos exponenciales. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Wide

def flux (f : Test) (k x : ℝ) :=
  ∫ y in (0:ℝ)..x, (f.val y)^2 * exp (k*y)

theorem flux_int (f : Test) (k x y : ℝ) :
    IntervalIntegrable (fun z ↦ (f.val z)^2 * exp (k*z)) volume x y := by
  obtain ⟨C,c⟩ := (Borel.good f).bdd
  rw [intervalIntegrable_iff']
  have E : Continuous (fun z : ℝ ↦ exp (k*z)) := by fun_prop
  refine E.integrableOn_Icc.bdd_mul (c := C^2)
    ((Borel.good f).meas.pow_const 2).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs,abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (c z) 2

theorem flux_sub (f : Test) (k x y : ℝ) : flux f k y - flux f k x =
    ∫ z in x..y, (f.val z)^2 * exp (k*z) := by
  rw [sub_eq_iff_eq_add',flux,flux]
  exact (intervalIntegral.integral_add_adjacent_intervals
    (flux_int f k 0 x) (flux_int f k x y)).symm

theorem flux_zero (f : Test) (k : ℝ) : flux f k 0 = 0 := by
  simp [flux]

theorem flux_mono (f : Test) (k : ℝ) : Monotone (flux f k) := by
  intro x y h
  rw [← sub_nonneg,flux_sub]
  exact intervalIntegral.integral_nonneg h (fun z _ ↦ mul_nonneg (sq_nonneg _) (exp_pos _).le)

theorem flux_inc {f : Test} {a b c k : ℝ} (hk : k ≠ 0) (e : a ≤ b)
    (h : ∀ z ∈ Icc a b, |f.val z| ≤ c) :
    flux f k b - flux f k a ≤ c^2 * exp (k*b)/k - c^2 * exp (k*a)/k := by
  have E (t : ℝ) : HasDerivAt (fun z ↦ c^2 * exp (k*z)/k) (c^2 * exp (k*t)) t := by
    convert ((((hasDerivAt_id' t).const_mul k).exp.const_mul (c^2)).div_const k) using 1
    field_simp
  have C : Continuous (fun z : ℝ ↦ c^2*exp (k*z)) := by fun_prop
  rw [flux_sub,← intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun z ↦ c^2 * exp (k*z)/k) (fun u _ ↦ E u) (C.intervalIntegrable _ _)]
  apply intervalIntegral.integral_mono_on e (flux_int f k a b) (C.intervalIntegrable _ _)
  intro z hz
  have P := pow_le_pow_left₀ (abs_nonneg _) (h z hz) 2
  rw [sq_abs] at P
  exact mul_le_mul_of_nonneg_right P (exp_pos _).le

end Wide

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Wide.flux_sub
#check @Wide.flux_mono
#check @Wide.flux_inc
#print axioms Wide.flux_sub
#print axioms Wide.flux_mono
#print axioms Wide.flux_inc
