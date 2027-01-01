module

public import Ruler170.ReserveMoments

/-! Promedios de un polinomio par para la suma de las dos leyes. -/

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

def sumFour (u : Front) (k : Tilt) := mFour k.K + 12*u.V*moment k + mFour u.law

theorem k_quart (k : Tilt) (p q : ℝ) :
    (∫ x, quart p q x ∂k.K) = p*moment k + q*mFour k.K :=
  quart_average (fun g ↦ k_int k g) rfl p q

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem tilted_quart (r p q : ℝ) :
    (∫ z, quart p q (z+r) ∂u.law) = quart (p+6*q*(2*u.V)) q r +
      (p*(2*u.V) + q*mFour u.law) :=
  quart_shift d.mass (fun f ↦ law_int d f) d.moment d.even p q r

theorem quart_outer (k : Tilt) (p q : ℝ) :
    Integrable (fun s ↦ ∫ z, quart p q (z+s) ∂u.law) k.K := by
  simp_rw [tilted_quart d]
  exact k_int k (by unfold quart; fun_prop)

theorem quart_sum (k : Tilt) (p q : ℝ) :
    (∫ s, ∫ z, quart p q (z+s) ∂u.law ∂k.K) = p*(moment k + 2*u.V) + q*sumFour u k := by
  simp_rw [tilted_quart d]
  have C : Continuous (quart (p+6*q*(2*u.V)) q) := by unfold quart; fun_prop
  rw [integral_add (k_int k C) (integrable_const _),integral_const,probReal_univ,one_smul,
    k_quart,sumFour]
  ring

theorem pair_mean (k : Tilt) :
    (∫ s, (delta u (pair u)).val s ∂k.K) ≤ 2.46376*moment k - 2.7*mFour k.K := by
  have E : (∫ s, (delta u (pair u)).val s ∂k.K) ≤ ∫ s, quart 2.46376 (-2.7) s ∂k.K := by
    refine integral_mono_ae ((Borel.good _).integrable _) (k_int k (by unfold quart; fun_prop)) ?_
    filter_upwards [k.band] with s h
    simpa only [quart,neg_mul,sub_eq_add_neg] using pair_quartic d (abs_le.mpr h)
  rw [k_quart] at E
  linarith only [E]

omit d in
theorem sums_good (μ : Measure ℝ) [IsFiniteMeasure μ] (f : Test) :
    Good (fun s ↦ ∫ z, f.val (z+s) ∂μ) := by
  have H : (fun s ↦ ∫ z, f.val (z+s) ∂μ) = (mean μ (rev f)).val ∘ Neg.neg := by
    funext s
    change _ = (mean μ (rev f)).val (-s)
    rw [mean_apply]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    exact congrArg f.val (show z+s = -(-s-z) by ring)
  rw [H]
  exact (Borel.good _).comp measurable_neg

theorem joint_mean (k : Tilt) :
    1.07630*(moment k+2*u.V) - 1.89*sumFour u k ≤
      ∫ s, ∫ z, (delta u (joint u)).val (z+s) ∂u.law ∂k.K := by
  let f := delta u (joint u)
  have i := (sums_good u.law f).integrable k.K
  rw [sub_eq_add_neg,← neg_mul,← quart_sum d]
  refine integral_mono_ae (quart_outer d _ _ _) i ?_
  filter_upwards [k.band] with s hs
  refine integral_mono_ae (law_int d (by unfold quart; fun_prop))
    (((Borel.good f).comp (measurable_id.add measurable_const)).integrable _) ?_
  filter_upwards [d.support] with z hz
  have e : |z+s| ≤ 0.16 :=
    (abs_add_le ..).trans (by linarith only [(abs_lt.mpr hz : |z| < 1/20),
      (abs_le.mpr hs : |s| ≤ 0.11)])
  simpa only [f,quart,neg_mul,sub_eq_add_neg] using joint_quartic d e

end Reserve

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Reserve.k_quart
#check @Reserve.tilted_quart
#check @Reserve.quart_outer
#check @Reserve.quart_sum
#check @Reserve.pair_mean
#check @Reserve.joint_mean
#print axioms Reserve.k_quart
#print axioms Reserve.tilted_quart
#print axioms Reserve.quart_outer
#print axioms Reserve.quart_sum
#print axioms Reserve.pair_mean
#print axioms Reserve.joint_mean
