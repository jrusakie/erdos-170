module

public import Ruler170.SpillPad

/-! Integración a ambos lados de la traslación t mediante el perfil de distancia. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Wide

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem left_of_center {a t : ℝ} (l : 0.05 ≤ a) (q : a ≤ t) (h : t ≤ 1) :
    (∫ x in a..t, ((u.third t).val x)^2 * exp (-4*x)) =
      exp (-4*t)*flux (wave u) 4 (t-a) := by
  have E := intervalIntegral.integral_comp_sub_left
    (fun z ↦ ((wave u).val z)^2 * exp (4*z)) (a := a) (b := t) t
  rw [sub_self] at E
  rw [flux,← E,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le q]
  intro x hx
  have F : 0 ≤ t-x := sub_nonneg.mpr hx.2
  have B : |t-x| ≤ 1 := by rw [abs_of_nonneg F]; linarith only [hx.1,h,l]
  dsimp only
  rw [third_eq d B,abs_of_nonneg F,show -4*x = -4*t+4*(t-x) by ring,exp_add]
  ring

theorem right_of_center {t : ℝ} (q : t ∈ Icc (0.30:ℝ) 1) :
    (∫ x in t..1.11, ((u.third t).val x)^2 * exp (-4*x)) =
      exp (-4*t)*flux (wave u) (-4) (1.11-t) := by
  have E := intervalIntegral.integral_comp_sub_right
    (fun z ↦ ((wave u).val z)^2 * exp (-4*z)) (a := t) (b := 1.11) t
  rw [sub_self] at E
  rw [flux,← E,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le (q.2.trans (by norm_num))]
  intro x hx
  have F : t-x ≤ 0 := sub_nonpos.mpr hx.1
  have B : |t-x| ≤ 1 := by rw [abs_of_nonpos F]; linarith only [hx.2,q.1]
  dsimp only
  rw [third_eq d B,abs_of_nonpos F,neg_sub,show -4*x = -4*t + -4*(x-t) by ring,exp_add]
  ring

theorem left_eq {a t : ℝ} (l : 0.05 ≤ a) (q : a ≤ t) (h : t ∈ Icc (0.30:ℝ) 1)
    (f : Test) (off : ∀ x ∈ Ico (0.05:ℝ) a, f.val x = 0)
    (on : ∀ x ∈ Icc a 1.11, f.val x = (u.third t).val x) :
    Spectral.weight (left u.b f) =
      exp (4*u.b)/0.055 * (exp (-4*t)*
        (flux (wave u) 4 (t-a) + flux (wave u) (-4) (1.11-t))) := by
  rw [left_exact u.b f _ l (by linarith only [q,h.2]) off on,
    ← intervalIntegral.integral_add_adjacent_intervals
      (flux_int (u.third t) (-4) a t) (flux_int (u.third t) (-4) t 1.11),
    left_of_center d l q h.2,right_of_center d h,mul_add (exp (-4*t))]

end Wide

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Wide.left_eq
#print axioms Wide.left_eq
