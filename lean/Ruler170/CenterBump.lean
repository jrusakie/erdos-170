module

public import Ruler170.CenterTent

/-! Promedio de la rampa para una probabilidad par, incluidas las leyes con átomos. -/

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
open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Stationary Ruler170.Jets.Ranges

namespace Kink

def bump (u : Front) (a x : ℝ) := (∫ z, tent a z x ∂u.law) / 2

def diffMean (u : Front) (f : ℝ → ℝ) (x : ℝ) :=
  (∫ z, f (x-z) ∂u.law) - f x

theorem bump_nonneg (u : Front) (a x : ℝ) : 0 ≤ bump u a x :=
  div_nonneg (integral_nonneg (fun z ↦ nonneg a z x)) (by norm_num)

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem twice {f : ℝ → ℝ} (m : Measurable f) (x : ℝ)
    (i : Integrable (fun z ↦ f (x-z)) u.law) :
    2 * diffMean u f x = ∫ z, f (x-z)+f (x- -z)-2*f x ∂u.law := by
  have E := integral_map (μ := u.law) measurable_neg.aemeasurable (f := fun z ↦ f (x-z))
    (m.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  rw [d.even] at E
  have j : Integrable (fun z ↦ f (x- -z)) u.law := by
    have q : Integrable (fun z ↦ f (x-z)) (u.law.map Neg.neg) := by rwa [d.even]
    exact q.comp_measurable measurable_neg
  have s : Integrable (fun z ↦ f (x-z)+f (x- -z)) u.law := i.add j
  rw [diffMean,integral_sub s (integrable_const _),integral_add i j,← E,
    integral_const,smul_eq_mul,d.mass,one_mul]
  ring

theorem ramp (a x : ℝ) : diffMean u (Polygon.hinge a) x = bump u a x := by
  have c : Continuous (Polygon.hinge a) := by unfold Polygon.hinge; fun_prop
  have m := twice d c.measurable x (Gap.law_int d (c.comp (continuous_const.sub continuous_id')))
  simp_rw [second] at m
  unfold bump
  linarith only [m]

theorem bump_le (a x : ℝ) : bump u a x ≤ √(2*u.V)/2 := by
  have j : Integrable (fun z ↦ tent a z x) u.law :=
    Gap.law_int d (by unfold tent; fun_prop)
  exact div_le_div_of_nonneg_right
    ((integral_mono j (Gap.law_int d continuous_abs) (fun z ↦ height a z x)).trans
      (Gap.law_abs d)) (by norm_num)

theorem joint (a : ℝ) (ν : Measure ℝ) [IsFiniteMeasure ν] :
    Integrable (Function.uncurry (fun x z ↦ tent a z x)) (ν.prod u.law) := by
  have c : Continuous (Function.uncurry (fun x z ↦ tent a z x)) := by
    unfold Function.uncurry tent
    fun_prop
  refine Integrable.mono' (Integrable.comp_snd (Gap.law_int d continuous_abs) ν)
    c.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  change ‖tent a z.2 z.1‖ ≤ |z.2|
  rw [Real.norm_eq_abs,abs_of_nonneg (nonneg ..)]
  exact height ..

theorem bump_int (a l r : ℝ) : IntegrableOn (bump u a) (Ioc l r) :=
  (joint d a (volume.restrict (Ioc l r))).integral_prod_left.div_const 2

theorem bump_mass (a l r : ℝ) : (∫ x in Ioc l r, bump u a x) ≤ u.V := by
  have j := joint d a (volume.restrict (Ioc l r))
  unfold bump
  rw [integral_div,integral_integral_swap j]
  have C : (∫ z, ∫ x in Ioc l r, tent a z x ∂volume ∂u.law) ≤ ∫ z, z^2 ∂u.law := by
    refine integral_mono j.integral_prod_right (Gap.law_int d (by fun_prop)) fun z ↦ ?_
    exact (setIntegral_le_integral (integrable a z) (ae_of_all _ (nonneg a z))).trans_eq (area a z)
  rw [d.moment] at C
  linarith only [C]

end Kink

end Wide

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Wide.Kink.twice
#check @Wide.Kink.ramp
#check @Wide.Kink.bump_le
#check @Wide.Kink.bump_int
#check @Wide.Kink.bump_mass
#print axioms Wide.Kink.twice
#print axioms Wide.Kink.ramp
#print axioms Wide.Kink.bump_le
#print axioms Wide.Kink.bump_int
#print axioms Wide.Kink.bump_mass
