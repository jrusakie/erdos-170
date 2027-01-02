module

public import Ruler170.GapFixed

/-! Correlación recortada y contribución exacta del extremo derecho. -/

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

open Stationary.Solution

def innerX (u : Front) : Test := responseCut u.b 1 u.adjusted

structure Ends (u : Front) : Prop where
  start : 0.16 < u.b
  left : ∀ x, |x| < u.b → u.adjusted.val x = 0
  flat : ∀ x ∈ Ioc (1-u.b) 1, u.shape.val x = u.shape.val 1

variable {u : Front}

theorem Ends.product (p : Ends u) {t : ℝ} (ht : t ∈ Icc (-0.16:ℝ) 0.271) (x : ℝ) :
    u.shape.val (x+t) * u.adjusted.val x =
      (innerX u).val x * u.shape.val (x+t) +
      u.shape.val 1 * (Ioc 1 (1-t)).indicator u.adjusted.val x := by
  by_cases a : x ∈ Ioc 1 (1-t)
  · rw [indicator_of_mem a,innerX,responseCut_off _ (fun h ↦ a.1.not_ge h.2),
      zero_mul,zero_add,p.flat (x+t) ⟨by linarith only [a.1,p.start,ht.1],
        by linarith only [a.2]⟩]
  rw [indicator_of_notMem a,mul_zero,add_zero,innerX]
  by_cases h : x ∈ Icc u.b 1
  · rw [responseCut_at _ h,mul_comm]
  rw [responseCut_off _ h,zero_mul]
  by_cases k : x+t ∈ Icc u.b 1
  · have l : x ≤ 1 := by
      by_contra! h'
      exact a ⟨h',by linarith only [k.2]⟩
    rw [p.left _ (abs_lt.mpr ⟨by linarith only [k.1,p.start,ht.2],
      lt_of_not_ge (fun e ↦ h ⟨e,l⟩)⟩),mul_zero]
  rw [(ref_piece u).off _ k,zero_mul]

theorem Ends.split (p : Ends u) {t : ℝ} (ht : t ∈ Icc (-0.16:ℝ) 0.271) :
    (D u).val t = Stationary.corr (innerX u).val u.shape.val t +
      u.shape.val 1 * ∫ x in Ioc 1 (1-t), u.adjusted.val x := by
  have i := (responseCut_piece u.b u.adjusted).product (ref_piece u).integrable t
  have j : Integrable ((Ioc 1 (1-t)).indicator u.adjusted.val) :=
    (integrable_indicator_iff measurableSet_Ioc).mpr ((Borel.good _).integrable _)
  rw [D,corr_read,← integral_add_right_eq_self (fun y ↦ u.shape.val y * u.adjusted.val (y-t)) t,
    innerX,Stationary.corr,← integral_indicator measurableSet_Ioc,← integral_const_mul,
    ← integral_add i (j.const_mul _)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [add_sub_cancel_right]
  exact p.product ht x

theorem Ends.forward (p : Ends u) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 0.271) :
    (D u).val t = Stationary.corr (innerX u).val u.shape.val t := by
  rw [p.split ⟨by linarith only [ht.1],ht.2⟩,
    Ioc_eq_empty_of_le (by linarith only [ht.1] : 1-t ≤ 1),setIntegral_empty,mul_zero,add_zero]

theorem Ends.backward (p : Ends u) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 0.16) :
    (D u).val (-t) = Stationary.corr u.shape.val (innerX u).val t +
      u.shape.val 1 * ∫ x in Ioc 1 (1+t), u.adjusted.val x := by
  rw [p.split ⟨by linarith only [ht.2],by linarith only [ht.1]⟩,sub_neg_eq_add,innerX,
    (ref_piece u).corr_flip (responseCut_piece u.b u.adjusted) t]

theorem remove_step (u : Front) (t : ℝ) :
    (R u).val t = (D u).val t - u.adjusted.val u.b *
      ∫ y in Ici (u.b+t), u.shape.val y := by
  rw [R,_root_.map_sub,(Borel.slice u.ref).map_smul,sub_val,scale_val,
    corr_read u (step u.b),← integral_indicator measurableSet_Ici]
  congr 2
  apply integral_congr_ae
  filter_upwards with x
  change u.shape.val x * (Ici u.b).indicator (fun _ ↦ (1:ℝ)) (x-t) = _
  by_cases a : u.b+t ≤ x
  · rw [indicator_of_mem (show x-t ∈ Ici u.b from le_sub_iff_add_le.mpr a),mul_one,
      indicator_of_mem (show x ∈ Ici (u.b+t) from a)]
  rw [indicator_of_notMem (show x-t ∉ Ici u.b from fun e ↦ a (le_sub_iff_add_le.mp e)),
    mul_zero,indicator_of_notMem (show x ∉ Ici (u.b+t) from a)]

end Gap

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Gap.Ends.split
#check @Gap.Ends.forward
#check @Gap.Ends.backward
#check @Gap.remove_step
#print axioms Gap.Ends.split
#print axioms Gap.Ends.forward
#print axioms Gap.Ends.backward
#print axioms Gap.remove_step
