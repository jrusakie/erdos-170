module

public import Ruler170.GradientData

/-!
# From scalar jump data to the omitted operator norm

We compare increments of the operator at the endpoints of every
subinterval. This also covers noncontinuous input signals.
-/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology
noncomputable section
namespace Ruler170.Wirtinger

open Ruler170.Forms Ruler170.Borel Ruler170.Spectral Ruler170.Shares

namespace Jet
variable {K : Kernel} (q : Jet K) {f : ℝ → ℝ} {a b d β : ℝ}

theorem integrable (K : Kernel) (u : Signal f) (x : ℝ) :
    Integrable fun y ↦ f y * K.val x y := by
  obtain ⟨C,c⟩ := K.bound
  have E : Measurable (K.val x) := K.meas.comp (measurable_const.prodMk measurable_id)
  exact u.first.mul_bdd (c := C) E.aestronglyMeasurable
    (ae_of_all _ fun y ↦ (Real.norm_eq_abs _).trans_le (c x y))

theorem increment (u : Frame f) (l : a ∈ mesh) (r : b ∈ mesh) (e : a ≤ b) :
    K.apply f b - K.apply f a = prim a (q.gradient f) b := by
  rw [prim,intervalIntegral.integral_of_le e,← q.combine u l r]
  unfold Kernel.apply Kernel.eval
  rw [indicator_of_mem l,indicator_of_mem r,
    ← integral_sub (integrable K u.signal b) (integrable K u.signal a)]
  have t := (ae_restrict_iff' (show MeasurableSet mesh from measurableSet_Icc)).mp
    (q.identity a l b r e)
  apply integral_congr_ae
  filter_upwards [t] with y h
  by_cases z : y ∈ mesh
  · rw [← mul_sub,h z]
  simp [u.off y z]

theorem derivative (u : Frame f) : Derivative (K.apply f) (q.gradient f) := by
  have H := plus (body_signal q.regular u.signal) (q.corner_cost u.signal).signal
  refine ⟨H.first.integrableOn,H.regular.second.integrableOn,fun x l y r ↦ ?_⟩
  rcases le_total x y with h|h
  · exact q.increment u l r h
  rw [← neg_sub, q.increment u r l h, prim,prim,intervalIntegral.integral_symm,neg_neg]

def Fits (β : ℝ) := ∃ d : ℝ, 0 ≤ d ∧ q.regular.hs ≤ d^2 ∧ dx/π*(d+q.height) ≤ β

theorem frame (K : Kernel) (h : Signal f) : Frame (K.apply f) :=
  ⟨K.signal h,fun _ e ↦ indicator_of_notMem e _⟩

theorem omitted (t : q.Fits β) : K.operator.Bound β := by
  obtain ⟨d,p,s,e⟩ := t
  intro f h
  exact (q.bound h.signal p s).apply (q.derivative h) (frame K h.signal)
    (nonnegative f) e

end Jet
end Ruler170.Wirtinger
#print axioms Ruler170.Wirtinger.Jet.omitted
