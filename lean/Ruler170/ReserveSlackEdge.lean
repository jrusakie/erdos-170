module

public import Ruler170.ReserveKKCharge

/-! La holgura exacta desaparece desde b y crece a lo sumo linealmente a su izquierda. -/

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


open Gap Stationary.Solution

def crossing (u : Front) := Borel.slice u.S (frontCost u)

theorem crossing_at (u : Front) (x : ℝ) :
    (crossing u).val x = ∫ y, (sigma u).val y * (frontCost u).val (y-x) := by
  rw [crossing,← left_read,← sigma_eq,signed_read]
  rfl

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem sigma_right {x : ℝ} (h : u.b ≤ x) : (sigma u).val x = 0 := by
  obtain ⟨_,S⟩ := d.stationary
  have B := (begin_bound d).1
  rw [sigma,sub_val,add_val,scale_val,add_val,Shift.phi_eq]
  change u.a*(u.h x + u.h (-x)) + Stationary.corr u.h u.h x -
    (Icc (-1:ℝ) 1).indicator (fun _ ↦ (1:ℝ)) x = 0
  rw [u.primal.off (-x) (fun g ↦ by linarith only [B,h,g.1]),add_zero]
  rcases le_or_gt x 1 with q|q
  · rw [indicator_of_mem (show x ∈ Icc (-1:ℝ) 1 from ⟨by linarith only [h,B],q⟩)]
    exact sub_eq_zero.mpr (S.1.eqn _ ⟨h,q⟩)
  rw [indicator_of_notMem (show x ∉ Icc (-1:ℝ) 1 from fun z ↦ q.not_ge z.2),
    far_zero u.primal u.primal (by linarith only [B,q]),
    u.primal.off _ (fun g ↦ q.not_ge g.2),mul_zero,add_zero,sub_zero]

theorem sigma_before {x : ℝ} (l : 0 ≤ x) (q : x ≤ u.b) :
    (sigma u).val x ≤ 2.56*(u.b-x) := by
  obtain ⟨_,S⟩ := d.stationary
  have B := begin_bound d
  rcases q.eq_or_lt with e|e
  · rw [e,sigma_right d le_rfl,sub_self,mul_zero]
  have E : Stationary.corr u.h u.h x - Stationary.corr u.h u.h u.b ≤
      2.56*(u.b-x) := by
    unfold Stationary.corr
    rw [← integral_sub (S.1.piece.product S.1.integrable x)
      (S.1.piece.product S.1.integrable u.b)]
    apply (integral_mono ((S.1.piece.product S.1.integrable x).sub
      (S.1.piece.product S.1.integrable u.b)) (strip_int _ _ _) (Wide.drop S q)).trans_eq
    rw [strip_eval (sub_le_sub_left q 1)]
    ring
  have H : u.a * u.h u.b + Stationary.corr u.h u.h u.b = 1 :=
    S.1.eqn _ ⟨le_rfl,by linarith only [B.2]⟩
  rw [S.1.boundary,mul_zero,zero_add] at H
  rw [sigma,sub_val,add_val,scale_val,add_val,Shift.phi_eq]
  change u.a*(u.h x + u.h (-x)) + Stationary.corr u.h u.h x -
    (Icc (-1:ℝ) 1).indicator (fun _ ↦ (1:ℝ)) x ≤ _
  rw [indicator_of_mem (show x ∈ Icc (-1:ℝ) 1 from ⟨by linarith only [l],
    by linarith only [B.2,q]⟩),u.primal.off x (fun p ↦ e.not_ge p.1),
    u.primal.off (-x) (fun p ↦ by linarith only [p.1,l,B.1]),add_zero,mul_zero,zero_add,← H]
  exact E

theorem cross_zero {x : ℝ} (q : 0 ≤ x) : (crossing u).val x = 0 := by
  rw [crossing_at]
  refine integral_eq_zero_of_ae (ae_of_all _ fun y ↦ ?_)
  change (sigma u).val y * (frontCost u).val (y-x) = 0
  rcases le_or_gt u.b y with h|h
  · rw [sigma_right d h,zero_mul]
  rw [cost_below (by linarith only [h,q]),mul_zero]

end Reserve

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Reserve.crossing_at
#check @Reserve.sigma_right
#check @Reserve.sigma_before
#check @Reserve.cross_zero
#print axioms Reserve.crossing_at
#print axioms Reserve.sigma_right
#print axioms Reserve.sigma_before
#print axioms Reserve.cross_zero
