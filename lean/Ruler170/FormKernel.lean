module

public import Ruler170.FormOffDiagonal

/-!
# A symmetric integral operator on the padded interval

A bounded jointly Borel kernel suffices, even at line discontinuities.
The input is extended by zero. The output is cut back to the mesh.
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section
namespace Ruler170.Forms
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares

structure Kernel where
  val : ℝ → ℝ → ℝ
  meas : Measurable (Function.uncurry val)
  bound : ∃ C : ℝ, ∀ x y, |val x y| ≤ C
  even : ∀ x y, val x y = val y x

namespace Kernel
variable (K : Kernel) {f g : ℝ → ℝ}

def eval (f : ℝ → ℝ) (x : ℝ) := ∫ y, f y * K.val x y
def apply (f : ℝ → ℝ) := mesh.indicator (K.eval f)

theorem regular (a : Signal f) : Good (K.eval f) := by
  obtain ⟨C,c⟩ := K.bound
  have E : StronglyMeasurable (fun z : ℝ × ℝ ↦ f z.2 * K.val z.1 z.2) :=
    ((a.good.meas.comp measurable_snd).mul K.meas).stronglyMeasurable
  refine ⟨E.integral_prod_right'.measurable,∫ t, |f t| * C,fun x ↦ ?_⟩
  rw [← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le (a.first.abs.mul_const C) (ae_of_all _ fun y ↦ by
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (c x y) (abs_nonneg _))

theorem signal (a : Signal f) : Signal (K.apply f) := by
  have H := K.regular a
  obtain ⟨C,c⟩ := H.bdd
  have E : MeasurableSet mesh := measurableSet_Icc
  have I : IsFiniteMeasure (volume.restrict mesh) := by unfold mesh; infer_instance
  refine ⟨⟨H.meas.indicator E,C,fun x ↦ ?_⟩,(integrable_indicator_iff E).mpr (H.integrable _)⟩
  by_cases e : x ∈ mesh
  · rw [apply,indicator_of_mem e]
    exact c x
  rw [apply,indicator_of_notMem e,abs_zero]
  exact (abs_nonneg _).trans (c 0)

theorem integrable (a : Signal f) (b : Signal g) :
    Integrable (fun z : ℝ × ℝ ↦ f z.1 * g z.2 * K.val z.1 z.2)
      (volume.prod volume) := by
  obtain ⟨C,c⟩ := K.bound
  exact (a.first.mul_prod b.first).mul_bdd (c := C) K.meas.aestronglyMeasurable
    (ae_of_all _ fun _ ↦ (Real.norm_eq_abs _).trans_le (c _ _))

theorem formula (a : Frame f) (b : Signal g) :
    dot f (K.apply g) =
      ∫ z : ℝ × ℝ, f z.1 * g z.2 * K.val z.1 z.2 ∂volume.prod volume := by
  rw [integral_prod _ (K.integrable a.signal b)]
  apply integral_congr_ae
  filter_upwards with x
  by_cases e : x ∈ mesh
  · rw [apply,indicator_of_mem e,eval,← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
  simp [a.off x e]

def operator : Action where
  act := K.apply
  map a := K.signal a.signal
  swap := by
    intro f g a b
    rw [K.formula a b.signal,K.formula b a.signal,integral_prod _ (K.integrable a.signal b.signal),
      integral_prod_symm _ (K.integrable b.signal a.signal)]
    apply integral_congr_ae
    filter_upwards with x
    apply integral_congr_ae
    filter_upwards with y
    rw [K.even x y,mul_comm (f x)]

end Kernel
end Ruler170.Forms
#print axioms Ruler170.Forms.Kernel.operator
