module

public import Ruler170.FilterUnits

/-! Escala de los valores absolutos, la densidad mixta y la transformada compleja. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Filtration
open Wide.Kink




variable {r : ℝ} (h : 0 < r)
include h

theorem stretch_abs (f : ℝ → ℝ) : absolute (stretch r f) = stretch r (absolute f) := by
  funext x
  simp [stretch,absolute,abs_div,abs_of_pos h]

theorem stretch_size (f : ℝ → ℝ) : size (stretch r f) = size f := by
  change mass (absolute (stretch r f)) = mass (absolute f)
  rw [stretch_abs h,stretch_mass h]

theorem stretch_first (f : ℝ → ℝ) : firstAbs (stretch r f) = r*firstAbs f := by
  change (∫ x, absolute (stretch r f) x * |x|) = _
  rw [stretch_abs h,changed h (absolute f) (fun x ↦ |x|),firstAbs,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [abs_mul,abs_of_pos h,absolute,mul_left_comm]

theorem stretch_second (f : ℝ → ℝ) : secondAbs (stretch r f) = r^2*secondAbs f := by
  change two (absolute (stretch r f)) = r^2*two (absolute f)
  rw [stretch_abs h,stretch_two h]

theorem stretch_corr (f : ℝ → ℝ) (a t : ℝ) :
    Stationary.corr (stretch r f) (tilted a (stretch r f)) (r*t) =
      Stationary.corr f (tilted (a*r) f) t / r := by
  rw [Stationary.corr,changed h f (fun x ↦ tilted a (stretch r f) (x+r*t)),
    Stationary.corr,← integral_div]
  apply integral_congr_ae
  filter_upwards with x
  rw [tilted,tilted,← mul_add,stretch,mul_div_cancel_left₀ _ h.ne',mul_assoc a]
  ring

theorem zoom_kernel (p : Pair) (a t : ℝ) :
    kernel (zoom r p) a (r*t) = kernel p (a*r) t / r := by
  simp only [kernel,zoom,stretch_corr h,Finset.sum_div]

theorem zoom_plain (p : Pair) (t : ℝ) :
    kernel (zoom r p) 0 t = kernel p 0 (t/r) / r := by
  simpa only [zero_mul,mul_div_cancel₀ _ h.ne'] using zoom_kernel h p 0 (t/r)

theorem stretch_wave (f : ℝ → ℝ) (a t : ℝ) :
    wave (tilted a (stretch r f)) t = wave (tilted (a*r) f) (r*t) := by
  have E (g : ℝ → ℂ) : (∫ x, g x) = (r:ℂ) * ∫ x, g (r*x) := by
    rw [Measure.integral_comp_mul_left g,Complex.real_smul,abs_of_pos (inv_pos.mpr h),
      ← mul_assoc,← Complex.ofReal_mul,mul_inv_cancel₀ h.ne',Complex.ofReal_one,one_mul]
  rw [wave,wave,E (fun x ↦ Spectral.phase t x * (tilted a (stretch r f) x:ℂ)),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [tilted,tilted,stretch,mul_div_cancel_left₀ _ h.ne',mul_assoc a,
    Spectral.phase,Spectral.phase,show t*(r*x) = r*t*x by ring]
  push_cast
  have j : (r:ℂ) ≠ 0 := by exact_mod_cast h.ne'
  field_simp

end Filtration

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Filtration.stretch_first
#check @Filtration.stretch_second
#check @Filtration.zoom_kernel
#check @Filtration.zoom_plain
#check @Filtration.stretch_wave
#print axioms Filtration.stretch_first
#print axioms Filtration.stretch_second
#print axioms Filtration.zoom_kernel
#print axioms Filtration.zoom_plain
#print axioms Filtration.stretch_wave
