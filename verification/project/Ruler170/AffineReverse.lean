module

public import Ruler170.AffineSwitch

/-!
# Transferring a signed density through a difference law

The reflection appears on the first input of a directed correlation.
It disappears for the even law of the initial interval.
-/

@[expose] public section
open Real MeasureTheory Set Filter
noncomputable section
namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

namespace Switch
variable (μ : Measure ℝ) [IsFiniteMeasure μ] {f : Test} (h : Integrable f.val)

theorem spread_eq (f : Test) : (mean μ f).val = spread μ f.val :=
  funext (mean_apply μ f)

include h

theorem integrable : Integrable (mean μ f).val := by
  rw [spread_eq]
  exact ((show Signal f.val from ⟨good f,h⟩).smeared μ).first

theorem int (x : X) : Integrable (right x f).val := by
  obtain ⟨ν₁,ν₂,i,j,rfl⟩ := Borel.difference x
  rw [sub]
  exact (integrable ν₁ h).sub (integrable ν₂ h)

theorem flip_dot (g : Test) :
    dot (right (flip (lift μ)) f).val g.val = dot f.val (mean μ g).val := by
  have E : Signal f.val := ⟨good f,h⟩
  have T := overlap_good h (good g)
  have I := E.right μ (good g) 0
  rw [reverse_lift]
  change dot (mean (μ.map Neg.neg) f).val g.val = _
  rw [spread_eq,spread_eq,left_dot _ E (good g),
    integral_map measurable_neg.aemeasurable T.meas.aestronglyMeasurable]
  simpa only [zero_sub,overlap,add_zero,dot] using I.symm

theorem change (x : X) (g : Test) :
    dot (right (flip x) f).val g.val = dot f.val (right x g).val := by
  obtain ⟨ν₁,ν₂,i,j,rfl⟩ := Borel.difference x
  rw [_root_.map_sub flip,sub,sub,sub_test _ _ _ h]
  have L := int h (flip (lift ν₁))
  have R := int h (flip (lift ν₂))
  change (∫ t, ((right (flip (lift ν₁)) f).val t - (right (flip (lift ν₂)) f).val t) *
    g.val t) = _
  simp only [sub_mul]
  rw [integral_sub (Borel.product L g) (Borel.product R g)]
  exact congrArg₂ (· - ·) (flip_dot ν₁ h g) (flip_dot ν₂ h g)

end Switch
end Ruler170.Affine
#print axioms Ruler170.Affine.Switch.change
