module

public import Ruler170.ReserveRampFine

/-! Coste unilateral del exceso dentro del producto con la respuesta. -/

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

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem sigma_fine_side {f : Test} (e : ∀ x, x < u.b → f.val x = 0)
    {c : ℝ} (p : 0 ≤ c) (E : ∀ x ∈ Icc u.b 0.3202, f.val x ≤ c) :
    ParityCap (Borel.slice u.S f) 0.16 (0.97*c) 0 (3.2e-12*c) := by
  intro t ht
  rw [sigma_slice_zero d _ e ht.1,zero_add,sigma_slice d e,quart,zero_mul,add_zero]
  have P := sub_le_self u.b ht.1
  have I : IntegrableOn (fun y ↦ (1.94*c)*(u.b-y)) (Icc (u.b-t) u.b) :=
    (by fun_prop : Continuous (fun y ↦ (1.94*c)*(u.b-y))).integrableOn_Icc
  have J : IntegrableOn (fun _ : ℝ ↦ 2e-11*c) (Icc (u.b-t) u.b) :=
    integrableOn_const measure_Icc_lt_top.ne
  have R : IntegrableOn (fun y ↦ (sigma u).val y * f.val (y+t)) (Icc (u.b-t) u.b) := by
    simpa only [sub_neg_eq_add] using
      (left_int (sigma_int u) f (-t)).integrableOn (s := Icc (u.b-t) u.b)
  refine (integral_mono_ae R.integrable (I.integrable.add J.integrable) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    have B := begin_bound d
    have S := sigma_fine d (x := y) (by linarith only [B.1,hy.1,ht.2]) hy.2
    have L := E (y+t) ⟨by linarith only [hy.1],by linarith only [hy.2,ht.2,B.2]⟩
    exact (mul_le_mul_of_nonneg_left L (sigma_nn d _)).trans
      ((mul_le_mul_of_nonneg_right S p).trans_eq (by simp only [Pi.add_apply]; ring))
  simp only [Pi.add_apply]
  rw [integral_add I.integrable J.integrable,triangle_flat P,setIntegral_const,smul_eq_mul,
    Real.volume_real_Icc_of_le P]
  linarith only [mul_le_mul_of_nonneg_right ht.2 p]

theorem edgeY_fine (k : Tilt) :
    -(0.97*6.001*(moment k + 2*u.V) + 3.2e-12*6.001)/2 ≤ edgeY u k ∧
    edgeY u k ≤ (0.97*3.501*(moment k + 2*u.V) + 3.2e-12*3.501)/2 := by
  have Y (x : ℝ) (q : x ∈ Icc u.b 0.3202) :
      -6.001 ≤ u.Y.val x ∧ u.Y.val x ≤ 3.501 := by
    rcases le_total x 0.27 with j|j
    · have a := (near_boxes d ⟨q.1,j⟩).2
      exact ⟨a.1,a.2.trans (by norm_num)⟩
    have b := abs_le.mp (middle_abs d ⟨j,q.2.trans (by norm_num)⟩)
    exact ⟨(by norm_num : (-6.001:ℝ) ≤ -3.501).trans b.1,b.2⟩
  have F (f : Test) {c : ℝ} (p : 0 ≤ c) (e : ∀ x, x < u.b → f.val x = 0)
      (g : ∀ x ∈ Icc u.b 0.3202, f.val x ≤ c) :
      read (mean k.K (mean u.law f)) u.S ≤ (0.97*c*(moment k+2*u.V)+3.2e-12*c)/2 := by
    rw [read_mean]
    simp_rw [slice_mean]
    simpa only [zero_mul,add_zero] using together_price d k (sigma_fine_side d e p g)
  rw [y_read,Front.Z,Means.exchange]
  refine ⟨?_,F u.Y (by norm_num) (y_bounds d).left (fun x q ↦ (Y x q).2)⟩
  have L := F ((-1:ℝ) • u.Y) (by norm_num : (0:ℝ) ≤ 6.001)
    (by intro x h; rw [scale_val,(y_bounds d).left x h,mul_zero])
    (by intro x q; rw [scale_val]; linarith only [(Y x q).1])
  rw [Means.smul,Means.smul,read_smul] at L
  linarith only [L]

end Reserve

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Reserve.sigma_fine_side
#check @Reserve.edgeY_fine
#print axioms Reserve.sigma_fine_side
#print axioms Reserve.edgeY_fine
