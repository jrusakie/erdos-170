module

public import Ruler170.NearRoot

/-! La mitad positiva de la distancia y los valores a cada lado del recorte. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace NearPrice
open Wide.Kink

open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Jets.Ranges

open Smooth
open Stationary

open Ruler170.Exact

open RawPrice


open Stationary.Solution

structure Levels (u : Front) (s : Setup) : Prop where
  start : 0.16019 ≤ u.b
  low : -0.004679 ≤ u.β
  mass : |1/u.m - (baseN:ℝ)/denom| ≤ 1e-10
  jump : |u.adjusted.val u.b - (levelN s.high:ℝ)/denom| ≤ 1e-10
  tip : |u.shape.val 1 - (tipN s.high:ℝ)/denom| ≤ 1e-10
  first : ∀ t ∈ Icc u.b 0.30, ∀ x ∈ Icc u.b 1.11,
    (u.third t).val x = 1/u.m - if u.b ≤ x-t then u.adjusted.val (x-t) else 0
  reflected : ∀ x ≤ (0.30:ℝ), |u.shape.val x| ≤ 0.503

theorem levels_of {β : ℝ} {s : Setup} (a : β = if s.high then 0.006212 else -0.004679) :
    Levels (basis β) s := by
  have E := verified_residuals.narrow.toTables
  obtain ⟨a₀,b,h,w,S⟩ := E.arc.solve
  obtain ⟨g,P⟩ := (E.variation S.1).exists
  have B := (basis_knot β).1
  rw [basis,basis_exists.choose_spec S P] at B ⊢
  change 0.16019 ≤ b at B
  have V : |β| ≤ 0.006212 := by rw [a]; split <;> norm_num
  have I := V.trans (by norm_num : (0.006212:ℝ) ≤ 1)
  refine ⟨B,?_,?_,?_,?_,?_,?_⟩
  · change -0.004679 ≤ β
    rw [a]
    split <;> norm_num
  · change |1/Stationary.mass a₀ h - _| ≤ _
    exact (abs_sub_le _ (1/centre) _).trans ((add_le_add_left S.mass_reciprocal _).trans
      (by norm_num [centre,baseN,denom]))
  · refine (abs_sub_le _ (Gap.beginX β) _).trans
      ((add_le_add_left (Law.adjusted_knot S P I) _).trans ?_)
    rw [a]
    cases s.high <;> norm_num [Gap.beginX,levelN,denom]
  · have H := Gap.tip_error S I
    rw [Gap.shape_last S P β ⟨by linarith only [B],le_rfl⟩]
    refine (abs_sub_le _ (Gap.tip β) _).trans ((add_le_add_left H _).trans ?_)
    rw [a]
    cases s.high <;> norm_num [Gap.tip,Gap.inverse,Gap.inverseSq,tipN,denom]
  · intro t ht x hx
    change t ∈ Icc b 0.30 at ht
    change x ∈ Icc b 1.11 at hx
    have H : t-x < b := by linarith only [ht.2,hx.1,B]
    have K : |t-x| ≤ 1 := abs_le.mpr ⟨by linarith only [ht.1,hx.2,B],
      by linarith only [ht.2,hx.1,B]⟩
    have Y : (S.answerY P).val (t-x) = 0 := (S.answerY_ok P).off _ (fun j ↦ H.not_ge j.1)
    rw [Front.third,add_val,sub_val,scale_val,add_val,mirrorAt_apply,mirrorAt_apply,fixed_val]
    change 1/(basisOf S P β).m - S.extension.val (t-x) +
      β * ((S.answerY P).val (x-t) + (S.answerY P).val (t-x)) = _
    rw [Y,add_zero,S.extension_agrees _ K,abs_sub_comm,
      ← S.extension_agrees _ ((abs_sub_comm ..).trans_le K)]
    change _ = _ - if b ≤ x-t then S.extension.val (x-t) - β*(S.answerY P).val (x-t) else 0
    split
    · ring
    next h =>
      have A : |x-t| < b := abs_lt.mpr ⟨by linarith only [H],lt_of_not_ge h⟩
      rw [S.extension_left _ A,(S.answerY_ok P).off _ (fun j ↦ h j.1)]
      ring
  intro x hx
  have L := mul_le_mul V (S.p_top P x) (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at L
  have Q := S.1.monotone (show x ∈ Iic 1 from hx.trans (by norm_num)) (by norm_num) hx
  change |h x + β*g x| ≤ _
  refine (abs_add_le ..).trans ?_
  rw [abs_of_nonneg (S.1.nonneg _)]
  linarith only [Q,L,S.h_five.2.2.2.2]

end NearPrice

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @NearPrice.levels_of
#print axioms NearPrice.levels_of
