module

public import Ruler170.TraceKernel

/-!
# Reuse of the four diagonal profiles at all four vertices
-/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology
noncomputable section
namespace Ruler170.Wirtinger

open Ruler170.Forms Ruler170.Borel Ruler170.Spectral Ruler170.Shares

namespace Trace
open Ruler170.Stationary (b₀)

def even (f : Test) (s : ℝ) := f.val |s|

theorem even_good (f : Test) : Good (even f) := (good f).comp measurable_abs

theorem hyper_cont : Continuous hyper := by unfold hyper; fun_prop

theorem tap_int {f : ℝ → ℝ} (p : Good f) (z : ℝ) :
    IntegrableOn (fun s ↦ f s * hyper (portion z s)) (zone z) := by
  obtain ⟨C,c⟩ := p.bdd
  have H : Continuous (fun t ↦ hyper (portion z t)) :=
    hyper_cont.comp (by unfold portion; fun_prop)
  exact (H.integrableOn_Icc.mono_set Ioo_subset_Icc_self).bdd_mul (c := C) p.meas.aestronglyMeasurable
    (ae_of_all _ fun t ↦ (Real.norm_eq_abs _).trans_le (c t))

theorem tap_affine {f g : ℝ → ℝ} (a : Good f) (b : Good g) (r z : ℝ) :
    tap hyper (fun s ↦ f s + r*g s) z = tap hyper f z + r*tap hyper g z := by
  simp only [tap,add_mul,mul_assoc]
  rw [integral_add (tap_int a z) ((tap_int b z).const_mul r),integral_const_mul]
  ring

theorem half (f : Test) : tap hyper (even f) 0 = 2*rightTap hyper (even f) 0/dx :=
  center_eq (even_good f) hyper_cont (fun t ↦ by simp [even])

def level (i j : Cell) := center i + center j

theorem sum_coord (i j : Cell) :
    level i j = 2*Spectral.origin+((i.val:ℝ)+j.val+1)*dx := by
  unfold level center edge
  ring

end Trace
end Ruler170.Wirtinger
#print axioms Ruler170.Wirtinger.Trace.tap_affine
