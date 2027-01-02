module

public import Ruler170.SpillAverage

/-! Las dos ecuaciones estacionarias en la franja alejada del primer salto. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

theorem match_band {f g : Test} (k : Tilt) {b t : ℝ} (l : b+0.11 ≤ t) (h : t ≤ 1)
    (e : ∀ x ∈ Icc b 1.2, f.val x = g.val x) :
    (mean k.K f).val t = (mean k.K g).val t := by
  rw [mean_apply,mean_apply]
  apply integral_congr_ae
  filter_upwards [k.band] with z hz
  exact e (t-z) ⟨by linarith only [l,hz.2],by linarith only [h,hz.1]⟩

variable {u : Front}

theorem r_zero (e : Extended u) (k : Tilt) {t : ℝ} (l : u.b+0.11 ≤ t) (h : t ≤ 1) :
    (u.r k).val t = 0 := by
  have E : (mean k.K (right u.F u.W)).val t = (mean k.K (fixed 1)).val t := by
    refine match_band k l h ?_
    intro x hx
    let H : Test := ⟨u.h,u.primal.meas,u.primal.bdd⟩
    rw [Front.F,Switch.plus,Switch.smul,Switch.zero,add_val,scale_val,Front.H,
      AtZero.low_eval (f := H) u.primal.integrable]
    exact e.adjoint x hx
  rw [← Switch.swap,Switch.const k.K (by simp)] at E
  rw [Front.r,Front.U,sub_val,E,sub_self]

theorem linear_eq (e : Extended u) (k : Tilt) {t : ℝ} (l : u.b+0.11 ≤ t) (h : t ≤ 1) :
    (right u.P (u.U k)).val t - (Borel.both u.H (u.Z k)).val t =
      u.a*(u.Z k).val t - (u.U k).val t := by
  have E := match_band (f := u.a • u.Y + Borel.both u.H u.Y) (g := u.W + right u.P u.W)
    k l h (fun x hx ↦ e.response x hx)
  rw [Means.add,Means.add,Means.smul,← Switch.commute _ k.symm,← Switch.swap,
    add_val,scale_val,add_val] at E
  unfold Front.U Front.Z
  linarith only [E]

theorem after_eq (e : Extended u) (k : Tilt) {t : ℝ} (l : u.b+0.11 ≤ t) (h : t ≤ 1) :
    u.after k t = (u.a+u.β)*(u.U k).val t - u.a*u.β*(u.Z k).val t +
      u.β^2 * (Borel.both u.P (u.Z k)).val t := by
  rw [Front.after,r_zero e k l h,linear_eq e k l h]
  ring

variable {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem Y_abs (t : ℝ) : |u.Y.val t| ≤ 9 := by
  have Y := y_bounds d
  by_cases e : t ∈ Icc u.b 1.2
  · rcases le_total t 1 with q|q
    · exact (Y.size t ⟨e.1,q⟩).trans (by norm_num)
    exact Y.tail t ⟨q,e.2⟩
  rw [(extended d).offY t e,abs_zero]
  norm_num

theorem Z_abs (k : Tilt) (t : ℝ) : |(u.Z k).val t| ≤ 9 := by
  rw [Front.Z,mean_apply,← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le (integrable_const (μ := k.K) (9:ℝ))
    (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs]; exact Y_abs d (t-z))).trans (by simp)

theorem Z_left (k : Tilt) {t : ℝ} (h : t ≤ 0) : (u.Z k).val t = 0 := by
  rw [Front.Z,mean_apply]
  apply integral_eq_zero_of_ae
  filter_upwards [k.band] with z hz
  exact (y_bounds d).left _ (by linarith only [(begin_bound d).1,h,hz.1])

theorem both_abs (k : Tilt) (t : ℝ) : |(Borel.both u.P (u.Z k)).val t| ≤ 23.58 := by
  let f := shift t (u.Z k) + mirrorAt t (u.Z k)
  have f9 (y : ℝ) : |f.val y| ≤ 9 := by
    unfold f
    rw [add_val,mirrorAt_apply]
    change |(u.Z k).val (y-t) + (u.Z k).val (t-y)| ≤ _
    rcases le_total y t with a|a
    · rw [Z_left d k (sub_nonpos.mpr a),zero_add]
      exact Z_abs d k _
    rw [Z_left d k (sub_nonpos.mpr a),add_zero]
    exact Z_abs d k _
  obtain ⟨w,S⟩ := d.stationary
  have Q := Enclose.verified_residuals.narrow.toTables.variation_size S.1 d.variation
  rw [Borel.both,add_val,← left_read,← right_read,← read_add,Front.P,signed_read,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (u.slope.integrable.abs.mul_const 9) ?_).trans ?_
  · filter_upwards with y
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (f9 y) (abs_nonneg _)
  rw [integral_mul_const]
  unfold Stationary.size at Q
  linarith only [Q]

theorem quadratic_loss (k : Tilt) (t : ℝ) :
    |u.β^2 * (Borel.both u.P (u.Z k)).val t| ≤ 0.00091 := by
  rw [abs_mul,abs_pow]
  exact (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (beta_cap d) 2)
    (both_abs d k t) (abs_nonneg _) (by norm_num)).trans (by norm_num)

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @after_eq
#check @Z_abs
#check @both_abs
#check @quadratic_loss
#print axioms after_eq
#print axioms Z_abs
#print axioms both_abs
#print axioms quadratic_loss
