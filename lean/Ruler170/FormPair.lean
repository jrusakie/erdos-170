module

public import Ruler170.FormEntries

/-!
# The even pair kernel

A single directed strip is enough before symmetrization. Its
endpoints are retained, so the scalar integral is over [b,1].
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section
namespace Ruler170.Forms
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares

def pulse (b : ℝ) : Test :=
  ⟨(Icc b 1).indicator (fun z ↦ exp (-2*z)),(restricted (by fun_prop)).good⟩

def strip (b : ℝ) :=
  block (fixed 1) (fixed 1) (pulse b) (fun x y ↦ y-x) (measurable_snd.sub measurable_fst)

def pairKernel (b : ℝ) := (strip b).sym

theorem pulse_shift (b : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    (∫ y, f y * (pulse b).val (y-x)) = ∫ z, f (x+z) * exp (-2*z) ∂Split.base b := by
  rw [← integral_add_left_eq_self (fun y ↦ f y * (pulse b).val (y-x)) x]
  simp only [add_sub_cancel_left,Split.base]
  rw [← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards with z
  change _ * (Icc b 1).indicator (fun t ↦ exp (-2*t)) z = _
  by_cases e : z ∈ Icc b 1
  · rw [indicator_of_mem e,indicator_of_mem e]
  rw [indicator_of_notMem e,indicator_of_notMem e,mul_zero]

theorem directed_pair {f : ℝ → ℝ} (a : Signal f) (b : ℝ) : (strip b).value f = paired b f := by
  have E : IntegrableOn (fun z : ℝ ↦ exp (-2*z)) (Icc b 1) :=
    Continuous.integrableOn_Icc (by fun_prop)
  have e : Integrable (fun z : ℝ ↦ exp (-2*z)) (Split.base b) := E
  obtain ⟨C,c⟩ := a.good.bdd
  have H : Integrable (Function.uncurry (fun x z ↦ f x * (f (x+z) * exp (-2*z))))
      (volume.prod (Split.base b)) := by
    have I : Integrable (fun p : ℝ × ℝ ↦ f p.1 * exp (-2*p.2) * f (p.1+p.2))
        (volume.prod (Split.base b)) :=
      (a.first.mul_prod e).mul_bdd (c := C)
        (a.good.meas.comp (measurable_fst.add measurable_snd)).aestronglyMeasurable
        (ae_of_all _ fun _ ↦ (Real.norm_eq_abs _).trans_le (c _))
    simp only [mul_assoc,mul_comm (exp _) (f _)] at I
    exact I
  refine (block_value a (fixed 1) (fixed 1) (pulse b) (fun x y ↦ y-x)
    (measurable_snd.sub measurable_fst)).trans ?_
  have eq : product f (fixed 1) = f := by funext t; simp [product,fixed_val]
  rw [eq,dot]
  simp only [pulse_shift,← integral_const_mul]
  rw [integral_integral_swap H,paired]
  apply integral_congr_ae
  filter_upwards with z
  rw [autocorr,← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)

theorem integral_pair {f : ℝ → ℝ} (a : Frame f) (b : ℝ) :
    (pairKernel b).operator.form f = paired b f :=
  ((strip b).remove_sym a).trans (directed_pair a.signal b)

end Ruler170.Forms
#print axioms Ruler170.Forms.integral_pair
