module

public import Ruler170.GapBothSides

/-! Las dos cotas cuadráticas pasan por K, y la primera pasa también por la ley del frente. -/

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

open Stationary Stationary.Solution Enclose

theorem combined (u : Front) (k : Tilt) (x : ℝ) :
    (mean k.K u.adjusted).val x + (u.low k).val x = (u.U k).val x + (u.loss k).val x := by
  rw [Front.adjusted,Means.sub,Means.smul,sub_val,scale_val,Front.loss,sub_val,
    scale_val,Front.U,Front.Z]
  ring

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)
  {t a c : ℝ} (ht : t ∈ Ioo (0.05:ℝ) u.b) (m : Provision (u.b-t) a c)

include d ht m

theorem price_pair (k : Tilt) {x z : ℝ} (q : x ≤ t) (hz : z ∈ Ioo (-(1/20:ℝ)) (1/20)) :
    (u.U k).val (t-z) + (u.loss k).val (x-z) +
      ((u.U k).val (t+z) + (u.loss k).val (x+z)) ≤ 2*(a+c*(z^2+moment k)) := by
  have i := charge_good u (x-z) (t-z)
  have j := charge_good u (x+z) (t+z)
  have l : Integrable (fun s : ℝ ↦ z^2+s^2) k.K := (integrable_const _).add (square_int k)
  have v : Integrable (fun s : ℝ ↦ a+c*(z^2+s^2)) k.K :=
    (integrable_const _).add (l.const_mul c)
  have g : Good fun s ↦ chargeAt u (x-z-s) (t-z-s) + chargeAt u (x+z-s) (t+z-s) := i.add j
  have E := upper_symmetric k.symm g (v.const_mul 2)
    (k.band.mono (fun _ hs ↦ four_charges d ht q m hz hs))
  rw [integral_add (i.integrable _) (j.integrable _),integral_const_mul,
    integral_add (integrable_const _) (l.const_mul _),integral_const_mul,
    integral_add (integrable_const _) (square_int k)] at E
  simp only [integral_const,probReal_univ,one_smul] at E
  exact (add_le_add (charge_mean u k (x-z) (t-z)) (charge_mean u k (x+z) (t+z))).trans E

theorem price_top (k : Tilt) : supPay u k t ≤ u.γ*(a+c*moment k) := by
  have e (x : ℝ) (q : x ≤ t) : (u.loss k).val x ≤ a+c*moment k - (u.U k).val t := by
    have j := price_pair d ht m k q (show (0:ℝ) ∈ Ioo (-(1/20:ℝ)) (1/20) by norm_num)
    simp only [sub_zero,add_zero,zero_pow (by decide : 2 ≠ 0),zero_add] at j
    linarith only [j]
  have z := e 0 (le_trans (by norm_num) ht.1.le)
  rw [loss_zero d k (by norm_num)] at z
  exact mul_le_mul_of_nonneg_left
    (le_sub_iff_add_le.mp (least z (fun _ hx ↦ e _ hx.2))) d.gap.1

theorem price_cross (k : Tilt) : crossing u k t ≤ u.A*(a+c*(2*u.V+moment k)) := by
  have i := mean_int u.law (mean k.K u.adjusted) t
  have j := mean_int u.law (u.low k) t
  have b := law_int (f := fun z ↦ z^2) d (by fun_prop)
  have l : Integrable (fun z : ℝ ↦ z^2+moment k) u.law := b.add (integrable_const _)
  have v : Integrable (fun z : ℝ ↦ a+c*(z^2+moment k)) u.law :=
    (integrable_const _).add (l.const_mul c)
  have g : Good fun z ↦ (mean k.K u.adjusted).val (t-z) + (u.low k).val (t-z) :=
    ((Borel.good (mean k.K u.adjusted)).comp (measurable_const.sub measurable_id)).add
      ((Borel.good (u.low k)).comp (measurable_const.sub measurable_id))
  have E : (∫ z, (mean k.K u.adjusted).val (t-z) + (u.low k).val (t-z) ∂u.law) ≤
      ∫ z, a+c*(z^2+moment k) ∂u.law := by
    apply upper_symmetric d.even g v
    filter_upwards [d.support] with z hz
    rw [combined,combined,sub_neg_eq_add]
    exact price_pair d ht m k le_rfl hz
  rw [integral_add i j,integral_add (integrable_const _) (l.const_mul _),
    integral_const_mul,integral_add b (integrable_const _),d.moment] at E
  simp only [integral_const,smul_eq_mul,d.mass,one_mul] at E
  rw [crossing,← mul_add,mean_apply u.law,mean_apply u.law]
  exact mul_le_mul_of_nonneg_left E (le_trans (by norm_num) d.A.1)

end Gap

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Gap.price_pair
#check @Gap.price_top
#check @Gap.price_cross
#print axioms Gap.price_pair
#print axioms Gap.price_top
#print axioms Gap.price_cross
