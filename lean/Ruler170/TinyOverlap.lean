module

public import Ruler170.TinyRates

/-! Simetría exacta en el solapamiento de los dos cortes. -/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.FinitePoly
open Ruler170.Enclose Ruler170.Jets
noncomputable section

open Real Ruler170.Spectral Ruler170.Affine.Spill.Filtration
open Ruler170.Affine.Spill
open Filter
open scoped Topology
open Strip
namespace Tiny

def mix (L z x : ℝ) := f x*f (z-x)+level L^2
def avg (a z x : ℝ) := (exp (a*x)+exp (a*(z-x)))/2
def core (L z : ℝ) := ∫ x in Icc (z-L) L, f x*f (z-x)
def fund (L z : ℝ) := level L^2*(2*L-z)

theorem mix_cont (L z : ℝ) : Continuous (mix L z) := by
  have := f_cont
  unfold mix
  fun_prop

theorem avg_cont (a z : ℝ) : Continuous (avg a z) := by
  unfold avg
  fun_prop

variable {L a z : ℝ}

theorem overlap_eq (u : 0 ≤ z) (a L : ℝ) : kernel (raw L) a z =
    ∫ x in Icc (z-L) L, mix L z x * exp (a*(z-x)) := by
  simp only [kernel,Fin.sum_univ_two,raw,ite_true,one_ne_zero,ite_false,flatPart,
    Stationary.corr,tilted]
  have E (g : ℝ → ℝ) (e : ∀ x, g (-x) = g x) :
      (∫ x, slice L g x * (exp (a*(x+z))*slice L g (x+z))) =
      ∫ x in Icc (z-L) L, g x * (exp (a*(z-x))*g (z-x)) := by
    rw [← integral_neg_eq_self (fun x ↦ slice L g x * (exp (a*(x+z))*slice L g (x+z))) volume,
      ← integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    filter_upwards with x
    rw [← sub_eq_neg_add]
    by_cases h : x ∈ Icc (z-L) L
    · rw [indicator_of_mem h,slice_in (show -x ∈ Icc (-L) L from
        ⟨by linarith only [h.2],by linarith only [h.1,u]⟩),
        slice_in (show z-x ∈ Icc (-L) L from
          ⟨by linarith only [h.2,u],by linarith only [h.1]⟩),e]
    rw [indicator_of_notMem h]
    by_cases k : -x ∈ Icc (-L) L
    · have r : z-x ∉ Icc (-L) L := fun s ↦ h ⟨by linarith only [s.2],by linarith only [k.1]⟩
      rw [slice_out r,mul_zero,mul_zero]
    rw [slice_out k,zero_mul]
  have := f_cont
  rw [E f f_even,E _ (fun _ ↦ rfl),← integral_add (Continuous.integrableOn_Icc (by fun_prop))
    (Continuous.integrableOn_Icc (by fun_prop))]
  apply integral_congr_ae
  filter_upwards with x
  unfold mix
  ring

theorem flip_area (v : z ≤ 2*L) (g : ℝ → ℝ) :
    (∫ x in Icc (z-L) L, g (z-x)) = ∫ x in Icc (z-L) L, g x := by
  have W : z-L ≤ L := by linarith
  rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le W,← intervalIntegral.integral_of_le W,
    intervalIntegral.integral_comp_sub_left,sub_sub_cancel]

theorem kernel_avg (u : 0 ≤ z) (v : z ≤ 2*L) (a : ℝ) :
    kernel (raw L) a z = ∫ x in Icc (z-L) L, mix L z x * avg a z x := by
  let G := fun x ↦ mix L z x * exp (a*(z-x))
  have g : Continuous G := (mix_cont _ _).mul (by fun_prop)
  have E : kernel (raw L) a z = ∫ x in Icc (z-L) L, G x := overlap_eq u a L
  rw [E,show (∫ x in Icc (z-L) L, G x) =
    ((∫ x in Icc (z-L) L, G (z-x)) + ∫ x in Icc (z-L) L, G x)/2 by rw [flip_area v];ring,
    ← integral_add (show Continuous (fun x ↦ G (z-x)) by fun_prop).integrableOn_Icc
      g.integrableOn_Icc,← integral_div]
  apply integral_congr_ae
  filter_upwards with x
  simp only [G,mix,avg,sub_sub_cancel]
  ring

theorem area_core (u : 0 ≤ z) (v : z ≤ 2*L) : kernel (raw L) 0 z = core L z + fund L z := by
  have := f_cont
  rw [overlap_eq u]
  simp only [zero_mul,exp_zero,mul_one,mix,core,fund]
  rw [integral_add (Continuous.integrableOn_Icc (by fun_prop))
      (integrableOn_const isCompact_Icc.measure_ne_top),setIntegral_const,
      Real.volume_real_Icc_of_le (by linarith : z-L ≤ L),smul_eq_mul]
  ring

end Tiny

end
end Ruler170.FinitePoly
#check @Ruler170.FinitePoly.Tiny.kernel_avg
#check @Ruler170.FinitePoly.Tiny.area_core
#print axioms Ruler170.FinitePoly.Tiny.kernel_avg
#print axioms Ruler170.FinitePoly.Tiny.area_core
