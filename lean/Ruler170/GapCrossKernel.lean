module

public import Ruler170.GapQuadrant

/-! Mayorantes de los dos sumandos que pueden cruzar el punto b. -/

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

theorem cross_heights {x : ℝ} (h : x ∈ Icc u.b 0.21) :
    u.adjusted.val x ≤ 0.444 ∧ (acting u.b u.shape).val x ≤ 0.0165 := by
  have a : 0 ≤ x := (le_trans (by norm_num) (begin_bound d).1).trans h.1
  have q : x ∈ Icc u.b 1 := ⟨h.1,h.2.trans (by norm_num)⟩
  have l := mul_le_mul (beta_cap d) ((y_bounds d).size x ⟨h.1,h.2.trans (by norm_num)⟩)
    (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at l
  constructor
  · rw [Front.adjusted,sub_val,scale_val]
    linarith only [(abs_le.mp l).1,(W_quarter d ⟨a,h.2.trans (by norm_num)⟩).2]
  change mask u.b x * u.shape.val x ≤ _
  rw [mask,indicator_of_mem q,Borel.weight]
  have z := (exp_le_exp.mpr (show 4*(x-u.b) ≤ 4*0.05 by
    linarith only [(begin_bound d).1,h.2])).trans Wide.br500.up.2
  have j : u.shape.val x ≤ 0.238 := by
    linarith only [h.2,(abs_le.mp (Wide.ramp d q)).2]
  exact (mul_le_mul_of_nonneg_left j (by positivity)).trans (by linarith only [z])

theorem cross_heights_zero {x : ℝ} (a : -0.16 ≤ x) (h : x < u.b) :
    u.adjusted.val x = 0 ∧ (acting u.b u.shape).val x = 0 := by
  constructor
  · rw [Front.adjusted,sub_val,scale_val,
      w_hole d (abs_lt.mpr ⟨by linarith only [(begin_bound d).1,a],h⟩),
      (y_bounds d).left x h,mul_zero,sub_zero]
  change mask u.b x * u.shape.val x = 0
  rw [mask,indicator_of_notMem (show x ∉ Icc u.b 1 from fun e ↦ h.not_ge e.1),zero_mul]

variable {t a c : ℝ} (h : t ∈ Icc (0:ℝ) 0.05) (m : CrossCap t a c)
include h m

theorem cross_kernel {z : ℝ} (hz : z ∈ Ioo (-(1/20:ℝ)) (1/20))
    {s : ℝ} (hs : s ∈ Icc (-0.11:ℝ) 0.11) :
    u.adjusted.val (t-z-s) ≤ (0.444*(a+c*negSquare z))*negSquare s ∧
    (acting u.b u.shape).val (t-z-s) ≤ (0.0165*(a+c*negSquare z))*negSquare s := by
  have q := add_nonneg m.left (mul_nonneg m.right (negSquare_nonneg z))
  have p := mul_nonneg q (negSquare_nonneg s)
  rcases lt_or_ge (t-z-s) u.b with l|l
  · obtain ⟨e,f⟩ := cross_heights_zero d (by linarith only [h.1,hz.2,hs.2]) l
    rw [e,f]
    constructor <;> linarith only [p]
  obtain ⟨e,f⟩ := cross_heights d ⟨l,by linarith only [h.2,hz.1,hs.1]⟩
  have b := m.cover s hs z hz ((begin_bound d).1.trans l)
  constructor <;> linarith only [e,f,b]

theorem cross_outer (k : Tilt) {z : ℝ} (hz : z ∈ Ioo (-(1/20:ℝ)) (1/20)) :
    u.A * ((mean k.K u.adjusted).val (t-z) + (u.low k).val (t-z)) ≤
      (0.15*moment k)*(a+c*negSquare z) := by
  have q := add_nonneg m.left (mul_nonneg m.right (negSquare_nonneg z))
  have r := pay_K (k := k) (f := u.adjusted) (x := t-z)
    (fun s hs ↦ (cross_kernel d h m hz hs).1)
  have e := pay_H (k := k) (f := acting u.b u.shape) (x := t-z)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 0.0165) q)
    (fun s hs ↦ (cross_kernel d h m hz hs).2)
  unfold Front.low
  refine (mul_le_mul_of_nonneg_left (add_le_add r e)
    (le_trans (by norm_num) d.A.1)).trans ?_
  have n := mul_nonneg q (moment_nonneg k)
  linarith only [n,mul_le_mul_of_nonneg_right d.A.2 n]

end Gap

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Gap.cross_heights
#check @Gap.cross_heights_zero
#check @Gap.cross_kernel
#check @Gap.cross_outer
#print axioms Gap.cross_heights
#print axioms Gap.cross_heights_zero
#print axioms Gap.cross_kernel
#print axioms Gap.cross_outer
