module

public import Ruler170.TracePair

/-!
# Splitting the average and handling a central cell

An even profile at lag zero needs just one half of the interval,
counted twice.
-/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology
noncomputable section
namespace Ruler170.Wirtinger

open Ruler170.Forms Ruler170.Borel Ruler170.Spectral Ruler170.Shares

namespace Trace
open Ruler170.Stationary (b₀)

variable {f g : ℝ → ℝ} (z : ℝ)

def leftTap (g f : ℝ → ℝ) (z : ℝ) := ∫ s in Ioo (z-dx) z, f s * g (s-(z-dx))
def rightTap (g f : ℝ → ℝ) (z : ℝ) := ∫ s in Ioo z (z+dx), f s * g (z+dx-s)

theorem split (a : Good f) (b : Continuous g) :
    tap g f z = (leftTap g f z + rightTap g f z)/dx := by
  let F (s : ℝ) := f s * g (portion z s)
  have E (l r : ℝ) : IntegrableOn F (Ioc l r) := by
    obtain ⟨C,c⟩ := a.bdd
    have H : Continuous (fun t ↦ g (portion z t)) := b.comp (by unfold portion; fun_prop)
    exact H.integrableOn_Ioc.bdd_mul (c := C) a.meas.aestronglyMeasurable
      (ae_of_all _ fun t ↦ (Real.norm_eq_abs _).trans_le (c t))
  have p := dx_pos
  have P : z-dx ≤ z := by linarith
  have Q : z ≤ z+dx := by linarith
  have J := intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le P).mpr (E _ _))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le Q).mpr (E _ _))
  rw [intervalIntegral.integral_of_le P,intervalIntegral.integral_of_le Q,
    intervalIntegral.integral_of_le (P.trans Q)] at J
  simp only [integral_Ioc_eq_integral_Ioo] at J
  change (∫ s in Ioo (z-dx) (z+dx), F s)/dx = _
  rw [← J]
  congr 2
  · apply setIntegral_congr_fun measurableSet_Ioo
    intro s h
    change f s * g (portion z s) = f s * g (s-(z-dx))
    rw [portion,abs_of_nonpos (sub_nonpos.mpr h.2.le),show dx - -(s-z) = s-(z-dx) by ring]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s h
  change f s * g (portion z s) = f s * g (z+dx-s)
  rw [portion,abs_of_nonneg (sub_nonneg.mpr h.1.le),show dx - (s-z) = z+dx-s by ring]

theorem center_eq (a : Good f) (b : Continuous g) (e : ∀ t, f (-t) = f t) :
    tap g f 0 = 2*rightTap g f 0 / dx := by
  have U : leftTap g f 0 = rightTap g f 0 := by
    rw [leftTap,rightTap,← integral_indicator measurableSet_Ioo,← integral_neg_eq_self _ volume,
      ← integral_indicator measurableSet_Ioo]
    apply integral_congr_ae
    filter_upwards with t
    have E : -t ∈ Ioo (0-dx) 0 ↔ t ∈ Ioo 0 (0+dx) := by simp only [mem_Ioo]; grind
    by_cases h : t ∈ Ioo 0 (0+dx)
    · rw [indicator_of_mem (E.mpr h),indicator_of_mem h,e,show -t-(0-dx) = 0+dx-t by ring]
    rw [indicator_of_notMem (mt E.mp h),indicator_of_notMem h]
  rw [split 0 a b,U,two_mul]

end Trace
end Ruler170.Wirtinger
#print axioms Ruler170.Wirtinger.Trace.center_eq
