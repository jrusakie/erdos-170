module

public import Ruler170.ReserveTriangle

/-! Dominación por K antes de usar las dos simetrías. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Reserve
open Wide.Kink

open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Jets.Ranges

open Smooth
open Stationary

open Ruler170.Exact


open Gap

def crossingMean (u : Front) := Borel.slice u.S (mean u.law (frontCost u))

theorem crossing_average (u : Front) (s : ℝ) :
    (crossingMean u).val s = ∫ z, (crossing u).val (z+s) ∂u.law :=
  slice_mean _ _ _ _

theorem crossing_cost (u : Front) (k : Tilt) :
    slackPrice u k = ∫ s, (crossingMean u).val s ∂k.H := by
  rw [slackPrice,Front.K,← read_right,Front.J]
  change read (mean u.law (mean k.H (frontCost u))) u.S = _
  rw [Means.exchange,read_mean]
  rfl

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem cross_double {x : ℝ} (h : |x| ≤ 0.16) :
    (crossing u).val x + (crossing u).val (-x) ≤ quart 0.00121 2.2 x := by
  rcases le_total 0 x with p|p
  · rw [cross_zero d p,zero_add]
    exact cross_price d ⟨p,(le_abs_self _).trans h⟩
  have E := cross_price d (r := -x) ⟨neg_nonneg.mpr p,(neg_le_abs _).trans h⟩
  rw [cross_zero d (neg_nonneg.mpr p),add_zero]
  rw [neg_neg,quart,neg_sq,show (-x)^4 = x^4 by ring] at E
  exact E

theorem slack_mean (s : ℝ) : 0 ≤ (crossingMean u).val s := by
  rw [crossing_average]
  exact integral_nonneg fun z ↦ positive_S d (shift (z+s) (frontCost u))
    (fun x ↦ cost_nonneg d (x-(z+s)))

theorem reflected_crossing (s : ℝ) :
    (crossingMean u).val (-s) = ∫ z, (crossing u).val (-(z+s)) ∂u.law := by
  have G : Good (fun z ↦ (crossing u).val (z+ -s)) :=
    (Borel.good _).comp (measurable_id.add measurable_const)
  have E := integral_map (μ := u.law) measurable_neg.aemeasurable G.meas.aestronglyMeasurable
  rw [d.even] at E
  rw [crossing_average,E]
  exact integral_congr_ae (ae_of_all _ fun z ↦ congrArg (crossing u).val (by ring))

theorem cross_bound {s : ℝ} (h : s ∈ Icc (-0.11:ℝ) 0.11) :
    (crossingMean u).val s + (crossingMean u).val (-s) ≤
      ∫ z, quart 0.00121 2.2 (z+s) ∂u.law := by
  have I : Good (fun z ↦ (crossing u).val (z+s)) :=
    (Borel.good _).comp (measurable_id.add measurable_const)
  have J : Good (fun z ↦ (crossing u).val (-(z+s))) :=
    (Borel.good _).comp (measurable_id.add measurable_const).neg
  rw [reflected_crossing d,crossing_average,← integral_add (I.integrable _) (J.integrable _)]
  refine integral_mono_ae ((I.integrable _).add (J.integrable _))
    (law_int d (by unfold quart; fun_prop)) ?_
  filter_upwards [d.support] with z hz
  exact cross_double d (x := z+s) (abs_le.mpr ⟨by linarith only [h.1,hz.1],
    by linarith only [h.2,hz.2]⟩)

end Reserve

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Reserve.crossing_cost
#check @Reserve.cross_double
#check @Reserve.slack_mean
#check @Reserve.reflected_crossing
#check @Reserve.cross_bound
#print axioms Reserve.crossing_cost
#print axioms Reserve.cross_double
#print axioms Reserve.slack_mean
#print axioms Reserve.reflected_crossing
#print axioms Reserve.cross_bound
