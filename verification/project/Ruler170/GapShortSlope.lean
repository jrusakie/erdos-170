module

public import Ruler170.GapEndRamp

/-! En un cruce de la meseta sólo participa la primera franja de h. -/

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

theorem short_corr {a b x : ℝ} {h w : ℝ → ℝ} (S : Solution a b h w)
    (hx : x ≤ 1-b) (d : 1-b-x ≤ 0.11) (l : 0 ≤ x) :
    Stationary.corr h h x ≤ 0.7216*(1-b-x) := by
  unfold Stationary.corr
  refine (integral_mono (S.1.piece.product S.1.integrable x)
    (strip_int b (1-x) 0.7216) ?_).trans_eq ?_
  · intro y
    change h y * h (y+x) ≤ _
    by_cases q : y ∈ Icc b (1-x)
    · rw [strip,indicator_of_mem q]
      have r := Wide.increment S le_rfl q.1 (by linarith only [q.2,l])
      rw [S.1.boundary,sub_zero] at r
      exact (mul_le_mul (show h y ≤ 0.451 by linarith only [d,r,q.2])
        (S.h_top _) (S.1.nonneg _) (by norm_num)).trans (by norm_num)
    rw [strip,indicator_of_notMem q]
    rcases lt_or_ge y b with e|e
    · rw [S.1.off _ (fun j ↦ e.not_ge j.1),zero_mul]
    have j : 1 < y+x := by
      by_contra! r
      exact q ⟨e,by linarith only [r]⟩
    rw [S.1.off _ (fun z ↦ j.not_ge z.2),mul_zero]
  · rw [strip_eval (by linarith only [hx])]
    ring

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem short_slope {x : ℝ} (hx : x ∈ Icc u.b (1-u.b)) (c : 1-u.b-x ≤ 0.11) :
    u.shape.val 1 - u.shape.val x ≤ 1.4*(1-u.b-x) := by
  obtain ⟨w,S⟩ := d.stationary
  have H (t : ℝ) : |u.h t| ≤ 1.6 := by
    rw [abs_of_nonneg (S.1.nonneg _)]
    exact S.h_top _
  have P := S.p_top d.variation
  have b := (begin_bound d).1
  have xh : x ∈ Icc u.b 1 := ⟨hx.1,by linarith only [hx.2,b]⟩
  have h₁ : (1:ℝ) ∈ Icc u.b 1 := ⟨by linarith only [b,hx.1,hx.2],le_rfl⟩
  have a := (atom_band d).1
  have q : u.h 1 - u.h x ≤ 1.16*(1-u.b-x) := by
    have j : u.a * u.h 1 + Stationary.corr u.h u.h 1 = 1 := S.1.eqn _ h₁
    have i : u.a * u.h x + Stationary.corr u.h u.h x = 1 := S.1.eqn _ xh
    rw [far_zero u.primal u.primal (by linarith only [b] : 1-u.b < 1),add_zero] at j
    apply le_of_mul_le_mul_left _ S.1.atom_pos
    linarith only [i,j,short_corr S hx.2 c (by linarith only [b,hx.1]),
      mul_le_mul_of_nonneg_right a (sub_nonneg.mpr hx.2),hx.2]
  have r : |u.p 1 - u.p x| ≤ 33.6*(1-u.b-x) := by
    have j := d.variation.eqn _ h₁
    have i := d.variation.eqn _ xh
    rw [Stationary.linear,far_zero u.primal u.slope (by linarith only [b] : 1-u.b < 1),
      far_zero u.slope u.primal (by linarith only [b] : 1-u.b < 1)] at j
    rw [Stationary.linear] at i
    have L := abs_le.mp (end_corr u.primal u.slope H P hx.2)
    have R := abs_le.mp (end_corr u.slope u.primal P H hx.2)
    have m := S.1.monotone (show x ∈ Iic (1:ℝ) from xh.2) (show (1:ℝ) ∈ Iic 1 from le_rfl) xh.2
    rw [abs_le]
    constructor <;> apply le_of_mul_le_mul_left _ S.1.atom_pos <;>
      linarith only [i,j,L,R,m,q,mul_le_mul_of_nonneg_right a (sub_nonneg.mpr hx.2),hx.2]
  have t := mul_le_mul (beta_cap d) r (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at t
  change u.h 1 + u.β*u.p 1 - (u.h x + u.β*u.p x) ≤ _
  linarith only [q,(abs_le.mp t).2,hx.2]

end Gap

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Gap.short_corr
#check @Gap.short_slope
#print axioms Gap.short_corr
#print axioms Gap.short_slope
