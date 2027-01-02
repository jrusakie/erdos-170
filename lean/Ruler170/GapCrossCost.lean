module

public import Ruler170.GapCrossKernel

/-! Paso al promedio del cruce y cota independiente de las dos leyes. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Gap

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem cross_cost (k : Tilt) {t a c : ℝ} (h : t ∈ Icc (0:ℝ) 0.05)
    (m : CrossCap t a c) :
    crossing u k t ≤ 0.15*moment k*(a+c*u.V) := by
  have i := mean_int u.law (mean k.K u.adjusted) t
  have j := mean_int u.law (u.low k) t
  have l := law_int (f := fun z ↦ z^2) d (by fun_prop)
  have f := (negSquare_int l).const_mul c
  have w : Integrable (fun z ↦ a + c*negSquare z) u.law := (integrable_const _).add f
  have e : (∫ z, u.A * ((mean k.K u.adjusted).val (t-z) + (u.low k).val (t-z)) ∂u.law) ≤
      ∫ z, (0.15*moment k)*(a+c*negSquare z) ∂u.law :=
    integral_mono_ae ((i.add j).const_mul _) (w.const_mul _)
      (d.support.mono fun _ hz ↦ cross_outer d h m k hz)
  rw [integral_const_mul,integral_add i j,integral_const_mul,integral_add (integrable_const _) f,
    integral_const,smul_eq_mul,d.mass,one_mul,integral_const_mul,half d.even l,d.moment,
    mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),mul_add] at e
  rw [crossing,mean_apply u.law,mean_apply u.law]
  exact e

theorem small_cost {k : Tilt} (p : Profiles k) (v : p.Even) (L : Light k)
    {t a c b e r q : ℝ} (h : t ∈ Icc (0:ℝ) 0.05)
    (m : CrossCap t a c) (C : Curvature u b e) (j : 0 ≤ e)
    (n : Smooth u t r) (y : Drop u t q) :
    q - b*u.V - e/2*√(2*u.V) - r/2*moment k - 0.029*t - 0.15*moment k*(a+c*u.V)
      ≤ u.gapValue k t := by
  have z := step_lower n y k
  change q-r/2*moment k ≤ _ at z
  have x : tailPay u k t ≤ 0.029*t := terminal d p v L h
  rw [formula_small d k h]
  linarith only [z,x,law_lower d C j k,cross_cost d k h m]

end Gap

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Gap.cross_cost
#check @Gap.small_cost
#print axioms Gap.cross_cost
#print axioms Gap.small_cost
