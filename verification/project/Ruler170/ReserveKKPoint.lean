module

public import Ruler170.ReserveMargin

/-! Un solo mayorante para las dos contribuciones de la ley doble, también sobre el salto. -/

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

def rise (x : ℝ) := 0.055*(1+5.61*x)*(4.1*x)

def frontCost (u : Front) := acting u.b u.hT

theorem fourth_price {x s t : ℝ} (p : 0 ≤ x) (g : 0.05019+x ≤ |t|+|s|-0.11)
    (h : |s| ≤ 0.11) (i : |t| ≤ 0.1) :
    (0.16193 + 2.01*x + 5.2*x^2)/2 + 1.3*rise x ≤ 9e7*s^4*t^4 := by
  have E : 0.11*(0.05019+x) ≤ |s*t| := by
    rw [abs_mul]
    linarith only [g,mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 0.11-|t| by linarith only [i])]
  have F := pow_le_pow_left₀ (by positivity) E 4
  rw [← abs_pow,abs_of_nonneg (by positivity),mul_pow s] at F
  unfold rise
  linarith only [F,p,sq_nonneg x,pow_nonneg p 3,pow_nonneg p 4]

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem cost_nonneg (t : ℝ) : 0 ≤ (frontCost u).val t := by
  obtain ⟨_,Q⟩ := d.stationary
  exact mul_nonneg (mask_pos _ _) (Q.1.nonneg _)

omit d in
theorem cost_below {x : ℝ} (l : x < u.b) : (frontCost u).val x = 0 := by
  change mask u.b x * u.h x = 0
  rw [mask,indicator_of_notMem (show x ∉ Icc u.b 1 from fun p ↦ l.not_ge p.1),zero_mul]

theorem cost_rise {x : ℝ} (l : u.b ≤ x) (r : x-u.b ≤ 0.16) :
    (frontCost u).val x ≤ rise (x-u.b) := by
  obtain ⟨w,Q⟩ := d.stationary
  have g : x ∈ Icc u.b 1 := ⟨l,by linarith only [(begin_bound d).2,r]⟩
  have U := Wide.increment Q le_rfl l g.2
  rw [Q.1.boundary,sub_zero] at U
  have n := sub_nonneg.mpr l
  have E : exp (4*(x-u.b)) ≤ 1+5.61*(x-u.b) :=
    exp_secant (by norm_num : (0:ℝ) < 0.16) ⟨n,r⟩ (Wide.br1600.up.2.trans (by norm_num))
  change mask u.b x * u.h x ≤ _
  rw [mask,indicator_of_mem g,Borel.weight,rise]
  exact mul_le_mul (mul_le_mul_of_nonneg_left E (by norm_num)) U (Q.1.nonneg _) (by positivity)

theorem double_point {s t : ℝ} (hs : |s| ≤ 0.11) (ht : |t| ≤ 0.1) :
    u.W.val (t-s)/2 + 1.3*(frontCost u).val (t-s) ≤ 9e7*s^4*t^4 := by
  have B := begin_bound d
  by_cases q : |t-s| < u.b
  · rw [w_hole d q,cost_below ((le_abs_self _).trans_lt q),zero_div,mul_zero,add_zero]
    positivity
  have l := le_of_not_gt q
  have H := abs_sub t s
  have e : u.W.val (t-s) = u.W.val |t-s| := by
    rcases le_total 0 (t-s) with m|m
    · rw [abs_of_nonneg m]
    rw [abs_of_nonpos m,(extended d).even]
  have C : (frontCost u).val (t-s) ≤ rise (|t-s|-u.b) := by
    rcases le_or_gt 0 (t-s) with m|m
    · rw [abs_of_nonneg m] at l ⊢
      exact cost_rise d l (by linarith only [hs,ht,B.1,(abs_le.mp ht).2,(abs_le.mp hs).1])
    rw [cost_below (by linarith only [m,B.1])]
    have z := sub_nonneg.mpr l
    unfold rise
    positivity
  rw [e]
  have R := w_major d (x := |t-s|) ⟨l,by linarith only [H,ht,hs]⟩
  linarith only [R,C,fourth_price (sub_nonneg.mpr l) (by linarith only [H,B.1]) hs ht]

end Reserve

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Reserve.fourth_price
#check @Reserve.cost_rise
#check @Reserve.double_point
#print axioms Reserve.fourth_price
#print axioms Reserve.cost_rise
#print axioms Reserve.double_point
