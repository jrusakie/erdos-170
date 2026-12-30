module

public import Ruler170.LawSum

/-! La respuesta de la ley a una rampa tiene masa exacta V y es par. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Law
open Wide.Kink


theorem bump_zero (u : Front) (a x : ℝ) : bump u 0 (x-a) = bump u a x := by
  simp only [bump,tent,sub_zero]

theorem bump_even (u : Front) (x : ℝ) : bump u 0 (-x) = bump u 0 x := by
  simp only [bump,tent,sub_zero,abs_neg]

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem bump_off (x : ℝ) (h : 0.05 ≤ |x|) : bump u 0 x = 0 := by
  have E : (∫ z, tent 0 z x ∂u.law) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [d.support] with z hz
    rw [tent,sub_zero]
    exact max_eq_right (sub_nonpos.mpr ((abs_le.mpr
      (show -0.05 ≤ z ∧ z ≤ 0.05 from ⟨by linarith only [hz.1],by linarith only [hz.2]⟩)).trans h))
  rw [bump,E,zero_div]

theorem tent_both : Integrable (fun z : ℝ × ℝ ↦ tent 0 z.2 z.1) (volume.prod u.law) := by
  have m : Continuous (fun z : ℝ × ℝ ↦ tent 0 z.2 z.1) := by unfold tent; fun_prop
  refine (integrable_prod_iff' m.aestronglyMeasurable).mpr
    ⟨ae_of_all _ (Wide.Kink.integrable 0),?_⟩
  change Integrable (fun z ↦ ∫ x, ‖tent 0 z x‖) u.law
  simp_rw [Real.norm_eq_abs,abs_of_nonneg (Wide.Kink.nonneg _ _ _),area]
  exact Gap.law_int d (by fun_prop)

theorem bump_signal : Signal (bump u 0) := by
  have m : Continuous (Function.uncurry (fun x z ↦ tent 0 z x)) := by
    unfold Function.uncurry tent
    fun_prop
  refine ⟨⟨?_,√(2*u.V)/2,fun x ↦ ?_⟩,(tent_both d).integral_prod_left.div_const 2⟩
  · exact (m.stronglyMeasurable.integral_prod_right' (ν := u.law)).measurable.div_const 2
  rw [abs_of_nonneg (bump_nonneg ..)]
  exact bump_le d _ _

theorem bump_area : (∫ x, bump u 0 x) = u.V := by
  rw [show (fun x ↦ bump u 0 x) = (fun x ↦ (∫ z, tent 0 z x ∂u.law) / 2) from rfl,
    integral_div,integral_integral_swap (tent_both d)]
  simp_rw [area]
  rw [d.moment]
  ring

def pulse (d : Domain (exactSource A Z) u) : Test := ⟨bump u 0,(bump_signal d).good⟩

theorem pulse_shift (c x : ℝ) : (shift c (pulse d)).val x = bump u c x :=
  bump_zero u c x

end Law

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Law.bump_off
#check @Law.bump_signal
#check @Law.bump_area
#check @Law.pulse_shift
#print axioms Law.bump_off
#print axioms Law.bump_signal
#print axioms Law.bump_area
#print axioms Law.pulse_shift
