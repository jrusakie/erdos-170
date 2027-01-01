module

public import Ruler170.GapSampleValues

/-! La variación cerca de la meseta terminal se controla por la longitud del solapamiento. -/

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

theorem end_corr {b x L M : ℝ} {f g : ℝ → ℝ} (a : Stationary.Piece b f)
    (c : Stationary.Piece b g) (p : ∀ t, |f t| ≤ L) (q : ∀ t, |g t| ≤ M)
    (hx : x ≤ 1-b) : |Stationary.corr f g x| ≤ (1-b-x)*(L*M) := by
  have E : 0 ≤ L := (abs_nonneg _).trans (p b)
  rw [Stationary.corr,← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  refine (integral_mono (a.product c.integrable x).norm (strip_int b (1-x) (L*M)) ?_).trans_eq ?_
  · intro t
    change ‖f t * g (t+x)‖ ≤ _
    rw [Real.norm_eq_abs,abs_mul]
    by_cases h : t ∈ Icc b (1-x)
    · rw [strip,indicator_of_mem h]
      exact mul_le_mul (p t) (q _) (abs_nonneg _) E
    rw [strip,indicator_of_notMem h]
    rcases lt_or_ge t b with w|w
    · rw [a.off t (fun z ↦ w.not_ge z.1),abs_zero,zero_mul]
    have r : 1 < t+x := by
      by_contra! e
      exact h ⟨w,by linarith only [e]⟩
    rw [c.off (t+x) (fun z ↦ r.not_ge z.2),abs_zero,mul_zero]
  · rw [strip_eval (by linarith only [hx])]
    ring

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem end_slope {x : ℝ} (hx : x ∈ Icc u.b (1-u.b)) :
    u.shape.val 1 - u.shape.val x ≤ 4.31*(1-u.b-x) := by
  obtain ⟨w,S⟩ := d.stationary
  have H (t : ℝ) : |u.h t| ≤ 1.6 := by
    rw [abs_of_nonneg (S.1.nonneg _)]
    exact S.h_top _
  have P := S.p_top d.variation
  have b := (begin_bound d).1
  have xh : x ∈ Icc u.b 1 := ⟨hx.1,by linarith only [hx.2,b]⟩
  have h₁ : (1:ℝ) ∈ Icc u.b 1 := ⟨by linarith only [b,hx.1,hx.2],le_rfl⟩
  have a := (atom_band d).1
  have q : u.h 1 - u.h x ≤ 4.1*(1-u.b-x) := by
    have j : u.a * u.h 1 + Stationary.corr u.h u.h 1 = 1 := S.1.eqn _ h₁
    have i : u.a * u.h x + Stationary.corr u.h u.h x = 1 := S.1.eqn _ xh
    rw [far_zero u.primal u.primal (by linarith only [b] : 1-u.b < 1),add_zero] at j
    apply le_of_mul_le_mul_left _ S.1.atom_pos
    linarith only [i,j,(abs_le.mp (end_corr u.primal u.primal H H hx.2)).2,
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
#check @Gap.end_corr
#check @Gap.end_slope
#print axioms Gap.end_corr
#print axioms Gap.end_slope
